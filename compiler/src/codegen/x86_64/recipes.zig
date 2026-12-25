//! What the code of each function is made from, as a key that has none of the numbers and places that the module gave to
//! what the function names. So a program whose functions got other numbers finds their code by it.
//!
//! A function names a list of things: first itself, then what its instructions name, and then what the finished code of
//! the small functions names that took the place of their calls (see `ir/opt/finished.zig`). The key has the
//! instructions with places in that list instead of numbers. Then all that the code of the function names is in the list
//! as well, and a place in it means the same thing in every function with this key.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const general = @import("../../fast/general.zig").general;
const Team = @import("../../fast/team.zig").Team;
const Callees = @import("../common.zig").Callees;
const program = @import("program.zig");
const Ref = program.Ref;
const Circles = opt.finished.Circles;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Blake3 = std.crypto.hash.Blake3;
const mem = std.mem;

pub const Key = u128;
/// Of a function that has no code from here, or one whose code names something that is not in its list.
pub const unknown: Key = 0;

/// What the finished code of a function names, with the numbers and places of the module: its callees in the order of
/// `common.Callees`, and then the rest as `program.nameAll` has it.
pub const Named = struct { callees: u32 = 0, all: []const Ref = &.{} };

/// The same as places in the list of the function. For each one the place, and for constants and globals how far behind
/// the start of the piece it is.
pub const Places = struct {
    callees: u32 = 0,
    all: []const [2]u32 = &.{},
};

/// By function of a module.
pub const Recipes = struct {
    pub const of = make;

    keys: []Key,
    places: []Places,
    /// Of the functions that can be in a caller, and with an earlier program of all that have a key.
    named: []Named,
    /// All that the lists have.
    storage: []std.heap.ArenaAllocator,

    pub fn deinit(r: Recipes) void {
        for (r.storage) |*x| x.deinit();
    }
};

/// Someone who has the code of an earlier program by key.
pub const Earlier = struct {
    of: *anyopaque,
    /// Null if it has none. Threads ask at the same time.
    find: *const fn (of: *anyopaque, id: usize, key: Key) ?Places,
};

/// Where the constants and the globals of a module are, in order.
pub const Pieces = struct {
    lists: [2][]const Piece,

    pub fn of(a: A, m: *const ssa.Module) A.Error!Pieces {
        return .{ .lists = .{ try listed(a, m, false), try listed(a, m, true) } };
    }
};

/// `m`: as the front end wrote it. `finished`: the same functions as `opt.finished` leaves them, or without it, what
/// an earlier program knows. Then a function has a key only if that program has it. `a` is an arena.
fn make(
    a: A,
    team: Team,
    m: *const ssa.Module,
    pieces: *const Pieces,
    finished: ?[]const ssa.Function,
    earlier: ?Earlier,
) !Recipes {
    std.debug.assert((finished == null) != (earlier == null));
    const functions = m.functions.items;
    var temp: std.heap.ArenaAllocator = .init(general);
    defer temp.deinit();
    const scratch = temp.allocator();
    const lanes = try a.alloc(Lane, team.size());
    @memset(lanes, .{});
    defer for (lanes) |*lane| lane.deinit();
    const storage = try a.alloc(std.heap.ArenaAllocator, lanes.len);
    @memset(storage, .init(general));
    errdefer for (storage) |*x| x.deinit();
    var work: Work = .{
        .m = m,
        .finished = finished,
        .earlier = earlier,
        .circles = try .of(scratch, team, functions),
        .pieces = &pieces.lists,
        .seen = try scratch.alloc(u64, functions.len),
        .imports = try scratch.alloc(u64, m.extern_syms.items.len),
        .lanes = lanes,
        .out = .{
            .keys = try a.alloc(Key, functions.len),
            .places = try a.alloc(Places, functions.len),
            .named = try a.alloc(Named, functions.len),
            .storage = storage,
        },
    };
    @memset(work.out.keys, unknown);
    @memset(work.out.places, .{});
    @memset(work.out.named, .{});
    for (work.imports, m.extern_syms.items) |*to, name| to.* = std.hash.Wyhash.hash(0, name);
    team.each(functions.len, &work, Work.see);
    const circles = &work.circles;
    for (circles.ends, 0..) |end, i| {
        work.ids = circles.order[if (i == 0) 0 else circles.ends[i - 1]..end];
        const own: Team = if (work.ids.len < ssa.jobs.team_min) .{} else team;
        own.each(work.ids.len, &work, Work.one);
    }
    for (lanes) |*lane| if (lane.failed) return error.OutOfMemory;
    return work.out;
}

const Piece = struct { at: u32, len: u32 };

fn listed(a: A, m: *const ssa.Module, global: bool) ![]const Piece {
    var out: ArrayList(Piece) = .empty;
    for (m.pieces.items) |p| if (p.global == global) try out.append(a, .{ .at = p.at, .len = p.len });
    const less = struct {
        fn less(_: void, x: Piece, y: Piece) bool {
            return if (x.at != y.at) x.at < y.at else x.len < y.len;
        }
    }.less;
    // The front end mostly makes them in this order.
    if (!std.sort.isSorted(Piece, out.items, {}, less)) mem.sortUnstable(Piece, out.items, {}, less);
    return out.items;
}

const Lane = struct {
    list: List align(128) = .{},
    words: ArrayList(u32) = .empty,
    callees: Callees = .{},
    names: ArrayList(Ref) = .empty,
    failed: bool = false,

    fn deinit(lane: *Lane) void {
        lane.list.deinit();
        lane.words.deinit(general);
        lane.callees.deinit(general);
        lane.names.deinit(general);
    }
};

/// What a function names, each once.
const List = struct {
    things: ArrayList(Ref) = .empty,
    /// Where the list is too long to search.
    places: std.AutoHashMapUnmanaged(Ref, u32) = .empty,

    const searched = 16;

    fn deinit(l: *List) void {
        l.things.deinit(general);
        l.places.deinit(general);
    }

    fn clear(l: *List) void {
        l.things.clearRetainingCapacity();
        l.places.clearRetainingCapacity();
    }

    fn find(l: *const List, x: Ref) ?u32 {
        if (l.things.items.len > searched) return l.places.get(x);
        return if (mem.findScalar(u64, @ptrCast(l.things.items), @bitCast(x))) |i| @intCast(i) else null;
    }

    fn put(l: *List, x: Ref) A.Error!u32 {
        if (l.find(x)) |i| return i;
        const n: u32 = @intCast(l.things.items.len);
        try l.things.append(general, x);
        if (n == searched) for (l.things.items[0..n], 0..) |old, i| try l.places.put(general, old, @intCast(i));
        if (n >= searched) try l.places.put(general, x, n);
        return n;
    }
};

const Work = struct {
    m: *const ssa.Module,
    finished: ?[]const ssa.Function,
    earlier: ?Earlier,
    circles: Circles,
    /// The constants and the globals by place.
    pieces: *const [2][]const Piece,
    /// By function, all that its callers see of it.
    seen: []u64,
    /// By import, its name.
    imports: []u64,
    lanes: []Lane,
    ids: []const usize = &.{},
    out: Recipes,

    fn see(w: *const Work, _: usize, i: usize) void {
        const f = &w.m.functions.items[i];
        var h: std.hash.Wyhash = .init(0);
        ssa.digest.add(&h, f.machine != null);
        var outside = f.emptyBody();
        outside.machine = null;
        ssa.digest.placeless(&h, outside);
        w.seen[i] = h.final();
    }

    fn one(w: *const Work, lane: usize, k: usize) void {
        w.make(&w.lanes[lane], w.out.storage[lane].allocator(), w.ids[k]) catch {
            w.lanes[lane].failed = true;
        };
    }

    /// The piece that a constant or a global is in, and how far behind its start it is.
    fn split(w: *const Work, x: Ref) struct { Ref, u32 } {
        const list = w.pieces[
            switch (x.kind) {
                .constant => 0,
                .global => 1,
                else => return .{ x, 0 },
            }
        ];
        const after = std.sort.partitionPoint(Piece, list, x.value, struct {
            fn before(at: u32, p: Piece) bool {
                return p.at <= at;
            }
        }.before);
        if (after == 0) return .{ x, 0 };
        const p = list[after - 1];
        const by = x.value - p.at;
        return if (by == 0 or by < p.len) .{ .{ .kind = x.kind, .value = p.at }, by } else .{ x, 0 };
    }

    /// Whether the body of `id` could be in `caller`.
    fn enters(w: *const Work, caller: usize, id: u32) bool {
        const circle = w.circles.of_;
        return id < circle.len and circle[id] != program.none and circle[id] != circle[caller];
    }

    fn make(w: *const Work, lane: *Lane, own: A, i: usize) A.Error!void {
        const f = &w.m.functions.items[i];
        if (f.absent() or f.machine != null) return;
        const list = &lane.list;
        const words = &lane.words;
        list.clear();
        words.clearRetainingCapacity();
        var h: Blake3 = .init(.{});
        ssa.digest.placeless(&h, f.*);
        _ = try list.put(.{ .kind = .function, .value = @intCast(i) });
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.aux)) |op, lhs, aux| {
            const x: Ref = if (op == .call or op == .fn_ptr)
                .{ .kind = .function, .value = aux }
            else
                program.data(op, lhs) orelse continue;
            const piece, const by = w.split(x);
            try words.appendSlice(general, &.{ try list.put(piece), by });
        }
        // The small callees, each with what it brings.
        try lane.callees.read(general, f);
        for (lane.callees.list.items) |id| {
            const there = w.enters(i, id);
            try words.append(general, @intFromBool(there));
            if (!there) continue;
            const key = w.out.keys[id];
            if (key == unknown) return;
            try words.appendSlice(general, &@as([4]u32, @bitCast(key)));
            for (w.out.named[id].all) |x| {
                const piece, const by = w.split(x);
                try words.appendSlice(general, &.{ try list.put(piece), by });
            }
        }
        for (list.things.items) |x| {
            const what = switch (x.kind) {
                .function => if (x.value < w.seen.len) w.seen[x.value] else x.value,
                .import => if (x.value < w.imports.len) w.imports[x.value] else x.value,
                .constant, .global, .thread => 0,
                .call => unreachable,
            };
            try words.appendSlice(general, &.{ @backingInt(x.kind), @truncate(what), @truncate(what >> 32) });
        }
        h.update(mem.sliceAsBytes(words.items));
        var key: [16]u8 = undefined;
        h.final(&key);
        if (w.earlier) |e| {
            const places = e.find(e.of, i, @bitCast(key)) orelse return;
            const all = try own.alloc(Ref, places.all.len);
            for (all, places.all) |*to, x| {
                to.* = list.things.items[x[0]];
                to.value += x[1];
            }
            w.out.named[i] = .{ .callees = places.callees, .all = all };
            w.out.places[i] = places;
        } else {
            const made = &w.finished.?[i];
            try lane.callees.read(general, made);
            lane.names.clearRetainingCapacity();
            for (lane.callees.list.items) |id| try lane.names.append(general, .{ .kind = .function, .value = id });
            try program.nameAll(&lane.names, made, null);
            const all = try own.alloc([2]u32, lane.names.items.len);
            for (all, lane.names.items) |*to, x| {
                const piece, const by = w.split(x);
                to.* = .{ list.find(piece) orelse return, by };
            }
            const callees: u32 = @intCast(lane.callees.list.items.len);
            if (w.circles.of_[i] != program.none) {
                w.out.named[i] = .{ .callees = callees, .all = try own.dupe(Ref, lane.names.items) };
            }
            w.out.places[i] = .{ .callees = callees, .all = all };
        }
        w.out.keys[i] = @bitCast(key);
    }
};

//! What each part of a program asked for while it was made, in the order in which it asked.
//!
//! A function gets its number, and a piece of data its place, when something first asks for it. So what these notes say
//! about a program gives every number and every place in it, and `Replay` finds them again after some parts of it
//! changed, without making any part a second time.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const mem = std.mem;

pub const Kind = enum(u3) {
    function,
    /// An external symbol.
    symbol,
    /// Data, by its position in `ssa.Module.pieces`.
    piece,
    thread,
    /// A static, by the order in which they got an address. Its piece is another matter.
    static,
    /// The value of a constant, where finding it asked for something.
    value,
    /// The address of a function in data. Somebody asks for the function itself at the next `settle`.
    wanted,
    act,
};
pub const Act = enum(u29) {
    /// The part that these notes are about gets its number.
    self,
    /// The functions whose addresses are in new data are asked for, the last one first.
    settle,
    /// The functions that have a number and are not made yet are made, in order, until there is none.
    walk,
};
pub const Event = packed struct(u32) { at: u29, kind: Kind };
pub const Range = struct { start: u32 = 0, len: u32 = 0 };
/// Of a part that asked for others, or that did before it had its number.
pub const Made = struct { of: Event, range: Range };
pub const kinds = std.meta.fieldNames(Kind).len - 1;

/// The notes of one program. They have no memory of their own.
pub const Notes = struct {
    events: []const Event,
    /// By function, what making its code asked for.
    bodies: []const Range,
    /// What giving a number to a part asked for.
    made: []const Made,
    /// What the program itself asked for.
    root: Range,
    /// By static, its piece, or `none`.
    homes: []const u32,
    /// By piece.
    pieces: []const Piece,
    /// How many of each kind there are.
    counts: [kinds]u32,
    /// The bytes of the two segments that no piece has: what the program keeps for its sections.
    first: [2]u32,

    /// Of nothing.
    pub const none = std.math.maxInt(u32);
    /// `own`: it has its bytes to itself, and does not lie in those of the program's sections or of another piece.
    /// `shared`: whoever has equal bytes uses it. `alignment` is that of its value, as a power of two, and `empty` says
    /// that the value has no bytes, so that the piece has one.
    pub const Piece = packed struct(u8) {
        own: bool = true,
        shared: bool = false,
        empty: bool = false,
        alignment: u5 = 0,
    };

    pub fn count(n: *const Notes, kind: Kind) u32 {
        return n.counts[@backingInt(kind)];
    }

    /// How much each segment is aligned if it has these pieces beside `sections`.
    pub fn alignments(all: []const ssa.Module.Piece, sections: []const ssa.Section, threads: ssa.Threads) [2]u32 {
        var out: [2]u32 = @splat(1);
        for (sections) |s| out[@intFromBool(s.global)] = @max(out[@intFromBool(s.global)], s.alignment);
        for (all) |x| out[@intFromBool(x.global)] = @max(out[@intFromBool(x.global)], x.alignment);
        if (threads.offsets.len != 0) out[1] = @max(out[1], threads.alignment);
        return out;
    }
};

/// Takes the notes while a program is made.
pub const Log = struct {
    /// Null where nobody wants them.
    a: ?A = null,
    /// Of the parts that are being made, the outermost first.
    open_: ArrayList(Event) = .empty,
    events: ArrayList(Event) = .empty,
    bodies: ArrayList(Range) = .empty,
    made: ArrayList(Made) = .empty,
    homes: ArrayList(u32) = .empty,
    pieces: ArrayList(Notes.Piece) = .empty,
    wanted: u32 = 0,
    threads: u32 = 0,
    values: u32 = 0,
    /// By kind, one more than the last that somebody asked for.
    next: [kinds]u32 = @splat(0),
    /// What the segments had before the first piece.
    first: [2]u32 = @splat(0),
    /// Something was asked for that these notes cannot say.
    lost: bool = false,
    /// Notes that these go on from: how much of each kind they have, and how many events. What asked for more when it
    /// got one of those numbers is there.
    old: [kinds]u32 = @splat(0),
    before: u32 = 0,
    /// Functions of theirs that have other code now.
    again: ArrayList(Again) = .empty,

    pub const Again = struct { function: u32, range: Range };

    /// Goes on from `notes`.
    pub fn from(a: A, notes: *const Notes) Log {
        const n = notes.counts;
        return .{
            .a = a,
            .old = n,
            .before = @intCast(notes.events.len),
            .wanted = n[@backingInt(Kind.wanted)],
            .threads = n[@backingInt(Kind.thread)],
            .values = n[@backingInt(Kind.value)],
            .first = notes.first,
        };
    }

    pub fn on(l: *const Log) bool {
        return l.a != null;
    }

    pub fn deinit(l: *Log) void {
        const a = l.a orelse return;
        inline for (.{ &l.open_, &l.events, &l.bodies, &l.made, &l.homes, &l.pieces, &l.again }) |list| list.deinit(a);
        l.* = .{};
    }

    /// Somebody asked for something that is there, or for something whose number asked for nothing else.
    pub fn touch(l: *Log, kind: Kind, n: u32) A.Error!void {
        const a = l.a orelse return;
        const at = std.math.cast(u29, n) orelse {
            l.lost = true;
            return;
        };
        if (kind != .act) l.next[@backingInt(kind)] = @max(l.next[@backingInt(kind)], n + 1);
        try l.open_.append(a, .{ .kind = kind, .at = at });
    }

    pub fn act(l: *Log, x: Act) A.Error!void {
        return l.touch(.act, @backingInt(x));
    }

    /// What is noted from here on belongs to one part, which `close` or `made_` names.
    pub fn open(l: *const Log) usize {
        return l.open_.items.len;
    }

    /// The part has its number, and whoever is outside asked for it.
    pub fn close(l: *Log, mark: usize, kind: Kind, n: u32) A.Error!void {
        try l.end(mark, kind, n);
        return l.touch(kind, n);
    }

    /// The same where nobody asked for it.
    pub fn end(l: *Log, mark: usize, kind: Kind, n: u32) A.Error!void {
        const a = l.a orelse return;
        const own = l.open_.items[mark..];
        const alone = own.len == 1 and own[0] == Event{ .kind = .act, .at = @backingInt(Act.self) };
        const known = n < l.old[@backingInt(kind)];
        if (own.len != 0 and !alone and !known) {
            const range = try l.take(a, mark);
            if (std.math.cast(u29, n)) |at| {
                try l.made.append(a, .{ .of = .{ .kind = kind, .at = at }, .range = range });
            } else {
                l.lost = true;
            }
        }
        l.drop(mark);
    }

    /// A part without a number. Null where finding it asked for nothing.
    pub fn value(l: *Log, mark: usize) A.Error!?u32 {
        if (!l.on() or l.open_.items.len == mark) return null;
        l.values += 1;
        try l.close(mark, .value, l.values - 1);
        return l.values - 1;
    }

    /// It was nothing new.
    pub fn drop(l: *Log, mark: usize) void {
        if (l.on()) l.open_.shrinkRetainingCapacity(mark);
    }

    /// All of it was for the code of function `n`. The functions come in order.
    pub fn body(l: *Log, mark: usize, n: usize) A.Error!void {
        const a = l.a orelse return;
        const old = l.old[@backingInt(Kind.function)];
        const range = try l.take(a, mark);
        l.drop(mark);
        if (n < old) return l.again.append(a, .{ .function = @intCast(n), .range = range });
        if (l.bodies.items.len != n - old) l.lost = true;
        try l.bodies.append(a, range);
    }

    fn take(l: *Log, a: A, mark: usize) A.Error!Range {
        const own = l.open_.items[mark..];
        const range: Range = .{ .start = l.before + @as(u32, @intCast(l.events.items.len)), .len = @intCast(own.len) };
        try l.events.appendSlice(a, own);
        return range;
    }

    pub fn piece(l: *Log, x: Notes.Piece) A.Error!void {
        try l.pieces.append(l.a orelse return, x);
    }

    pub fn static(l: *Log) A.Error!u32 {
        try l.homes.append(l.a orelse return 0, Notes.none);
        return l.old[@backingInt(Kind.static)] + @as(u32, @intCast(l.homes.items.len - 1));
    }

    /// The static with number `n` has piece `at`.
    pub fn home(l: *Log, n: u32, at: u32) void {
        l.homes.items[n - l.old[@backingInt(Kind.static)]] = at;
    }

    /// The program itself asks for all that has a number and that nobody asked for yet, in order.
    pub fn rest(l: *Log, module: *const ssa.Module, functions: usize) A.Error!void {
        const a = l.a orelse return;
        while (l.pieces.items.len < module.pieces.items.len) try l.pieces.append(a, .{});
        for ([_]Kind{ .function, .symbol, .piece }, [_]usize{
            functions,
            module.extern_syms.items.len,
            module.pieces.items.len,
        }) |kind, count| {
            for (l.next[@backingInt(kind)]..count) |n| try l.touch(kind, @intCast(n));
        }
    }

    /// `notes` with what came since `from`, for a program that has `functions` functions and `symbols` symbols by now.
    pub fn after(l: *const Log, a: A, notes: *const Notes, functions: u32, symbols: u32) A.Error!Notes {
        const bodies = try a.alloc(Range, functions);
        @memset(bodies, .{});
        @memcpy(bodies[0..notes.bodies.len], notes.bodies);
        for (l.again.items) |x| bodies[x.function] = x.range;
        for (l.bodies.items, l.old[@backingInt(Kind.function)]..) |range, i| bodies[i] = range;
        const pieces = try mem.concat(a, Notes.Piece, &.{ notes.pieces, l.pieces.items });
        return .{
            .events = try mem.concat(a, Event, &.{ notes.events, l.events.items }),
            .bodies = bodies,
            .made = try mem.concat(a, Made, &.{ notes.made, l.made.items }),
            .root = notes.root,
            .homes = try mem.concat(a, u32, &.{ notes.homes, l.homes.items }),
            .pieces = pieces,
            .counts = .{
                functions,
                symbols,
                @intCast(pieces.len),
                l.threads,
                @intCast(notes.homes.len + l.homes.items.len),
                l.values,
                l.wanted,
            },
            .first = notes.first,
        };
    }

    /// The notes on `module`, which is done, or why they do not lead to its numbers.
    pub fn finish(l: *Log, a: A, module: *const ssa.Module) A.Error!Result {
        const own = l.a orelse return .{ .none = "nobody takes notes" };
        try l.rest(module, module.functions.items.len);
        if (l.lost) return .{ .none = "something depends on who asked first" };
        if (l.pieces.items.len != module.pieces.items.len) return .{ .none = "some data is not noted" };
        const root = try l.take(own, 0);
        const pieces = l.pieces.items;
        const notes: Notes = .{
            .events = l.events.items,
            .bodies = l.bodies.items,
            .made = l.made.items,
            .root = root,
            .homes = l.homes.items,
            .pieces = pieces,
            .counts = .{
                @intCast(module.functions.items.len), @intCast(module.extern_syms.items.len),
                @intCast(pieces.len),                 l.threads,
                @intCast(l.homes.items.len),          l.values,
                l.wanted,
            },
            .first = l.first,
        };
        return if (try differs(a, &notes, module, pieces)) |why| .{ .none = why } else .{ .notes = notes };
    }
};
pub const Result = union(enum) { notes: Notes, none: []const u8 };

/// Why the notes do not lead to the numbers of `module`, if they do not. Says in `pieces` which have bytes of their
/// own.
fn differs(a: A, notes: *const Notes, module: *const ssa.Module, pieces: []Notes.Piece) A.Error!?[]const u8 {
    var ends = notes.first;
    for (module.pieces.items, pieces) |x, *to| {
        const end = &ends[@intFromBool(x.global)];
        to.own = x.at == start(end.*, x);
        if (to.own) end.* = x.at + x.len else if (x.at + x.len > end.*) return "some bytes belong to no piece";
    }
    var r: Replay = try .init(a, notes, module.pieces.items);
    defer r.deinit();
    if (!try r.run()) return "a note makes no sense";
    for (r.numbers, std.meta.fieldNames(Kind)[0..kinds]) |numbers, name| {
        for (numbers, 0..) |n, i| if (n != i) return name;
    }
    for (r.places, module.pieces.items) |at, x| if (at != x.at) return "a piece lies somewhere else";
    const threads = module.threads;
    const globals = if (threads.offsets.len == 0) module.globals.items.len else threads.at;
    const end = if (threads.offsets.len == 0)
        r.ends[1]
    else
        mem.alignForward(u32, @max(ssa.Module.runtime_globals_size, r.ends[1]), threads.alignment);
    if (r.ends[0] != module.rodata.items.len or end != globals) return "something follows the last piece";
    if (!std.meta.eql(Notes.alignments(
        module.pieces.items,
        module.sections.items,
        threads,
    ), .{ module.rodata_alignment, module.globals_alignment })) {
        return "a segment is aligned for something else";
    }
    return null;
}

fn start(end: u32, x: ssa.Module.Piece) u32 {
    const from = if (x.global) @max(ssa.Module.runtime_globals_size, end) else end;
    return mem.alignForward(u32, from, x.alignment);
}

/// Gives the numbers and places that a program with these notes has.
pub const Replay = struct {
    a: A,
    notes: *const Notes,
    all: []const ssa.Module.Piece,
    /// By kind and old number, the new one, or `Notes.none` for a part that nobody asks for any more.
    numbers: [kinds][]u32,
    /// By kind, the old numbers in the new order.
    order: [kinds]ArrayList(u32) = @splat(.empty),
    /// By piece, where it lies now.
    places: []u32,
    /// How long the segments are, without what follows the last piece.
    ends: [2]u32,
    /// By kind and old number, what is in `Notes.made`, from one on.
    made: [kinds][]u32,
    /// By new number of a function, that of the one that asked first, or its own.
    askers: []u32,
    by: u32 = none,
    settling: ArrayList(u32) = .empty,
    walked: usize = 0,
    /// The notes make no sense.
    broken: bool = false,
    /// Statics whose value is being found, and those that wait for them to get a place.
    pending: u32 = 0,
    waiting: ArrayList(u32) = .empty,

    const none = Notes.none;

    pub fn init(a: A, notes: *const Notes, all: []const ssa.Module.Piece) A.Error!Replay {
        var r: Replay = .{
            .a = a,
            .notes = notes,
            .all = all,
            .numbers = undefined,
            .askers = try a.alloc(u32, notes.counts[@backingInt(Kind.function)]),
            .places = try a.alloc(u32, all.len),
            .ends = notes.first,
            .made = undefined,
        };
        for (&r.numbers, &r.made, &r.order, notes.counts) |*numbers, *made, *order, count| {
            numbers.* = try a.alloc(u32, count);
            @memset(numbers.*, none);
            made.* = try a.alloc(u32, count);
            @memset(made.*, 0);
            try order.ensureTotalCapacity(a, count);
        }
        @memset(r.places, none);
        for (notes.made, 1..) |x, i| r.made[@backingInt(x.of.kind)][x.of.at] = @intCast(i);
        return r;
    }

    pub fn deinit(r: *Replay) void {
        for (r.numbers, r.made, &r.order) |x, y, *z| {
            r.a.free(x);
            r.a.free(y);
            z.deinit(r.a);
        }
        r.a.free(r.places);
        r.a.free(r.askers);
        r.settling.deinit(r.a);
        r.waiting.deinit(r.a);
    }

    /// False where the notes make no sense.
    pub fn run(r: *Replay) A.Error!bool {
        try r.follow(r.notes.root, null);
        return !r.broken and r.pending == 0 and r.settling.items.len == 0;
    }

    fn follow(r: *Replay, range: Range, of: ?Event) A.Error!void {
        for (r.notes.events[range.start..][0..range.len]) |e| switch (e.kind) {
            .act => switch (@as(Act, @fromBackingInt(e.at))) {
                .self => {
                    const part = of orelse {
                        r.broken = true;
                        return;
                    };
                    try r.number(part);
                    if (part.kind == .static) try r.begin(part);
                },
                .settle => while (r.settling.pop()) |n| try r.follow(r.scriptOf(.wanted, n), null),
                .walk => while (r.walked < r.order[@backingInt(Kind.function)].items.len) {
                    const n = r.order[@backingInt(Kind.function)].items[r.walked];
                    r.by = @intCast(r.walked);
                    r.walked += 1;
                    if (n < r.notes.bodies.len) try r.follow(r.notes.bodies[n], null);
                    r.by = none;
                },
            },
            else => try r.touch(e),
        };
    }

    fn touch(r: *Replay, e: Event) A.Error!void {
        if (r.numbers[@backingInt(e.kind)][e.at] != none) return;
        const script = r.made[@backingInt(e.kind)][e.at];
        switch (e.kind) {
            .act => unreachable,
            .wanted => {
                try r.number(e);
                return r.settling.append(r.a, e.at);
            },
            .value => {
                try r.number(e);
                return r.follow(r.scriptOf(.value, e.at), null);
            },
            .static => return r.static(e),
            .function, .symbol, .piece, .thread => {
                if (script == 0) return r.number(e);
                try r.follow(r.notes.made[script - 1].range, e);
                if (r.numbers[@backingInt(e.kind)][e.at] == none) r.broken = true;
            },
        }
    }

    fn scriptOf(r: *const Replay, kind: Kind, n: u32) Range {
        const script = r.made[@backingInt(kind)][n];
        return if (script == 0) .{} else r.notes.made[script - 1].range;
    }

    /// As `constants.Pool.begin` and `end` do: a static has its place once no value that it was asked for in is open.
    fn static(r: *Replay, e: Event) A.Error!void {
        if (r.made[@backingInt(e.kind)][e.at] == 0) {
            try r.number(e);
            try r.begin(e);
        } else try r.follow(r.scriptOf(.static, e.at), e);
        if (r.pending == 0) {
            r.broken = true;
            return;
        }
        r.pending -= 1;
        if (r.pending != 0) return;
        defer r.waiting.clearRetainingCapacity();
        for (0..r.waiting.items.len) |i| {
            const home = r.notes.homes[r.waiting.items[i]];
            if (home != none) try r.touch(.{ .kind = .piece, .at = @intCast(home) });
        }
    }

    fn begin(r: *Replay, e: Event) A.Error!void {
        try r.waiting.append(r.a, e.at);
        r.pending += 1;
    }

    fn number(r: *Replay, e: Event) A.Error!void {
        const n = &r.numbers[@backingInt(e.kind)][e.at];
        // What it asked for asked for it.
        if (n.* != none) return;
        const order = &r.order[@backingInt(e.kind)];
        n.* = @intCast(order.items.len);
        if (e.kind == .function) r.askers[n.*] = @min(r.by, n.*);
        try order.append(r.a, e.at);
        if (e.kind != .piece) return;
        const x = r.all[e.at];
        if (!r.notes.pieces[e.at].own) {
            r.places[e.at] = if (x.at < r.notes.first[@intFromBool(x.global)]) x.at else r.within(e.at);
            return;
        }
        const end = &r.ends[@intFromBool(x.global)];
        r.places[e.at] = start(end.*, x);
        end.* = r.places[e.at] + x.len;
    }

    /// Of a piece that lies in another one, which has its place.
    fn within(r: *const Replay, n: u32) u32 {
        const x = r.all[n];
        var i = n;
        while (i != 0) {
            i -= 1;
            const y = r.all[i];
            if (r.notes.pieces[i].own and y.global == x.global and y.at <= x.at) {
                return if (r.places[i] == none) none else r.places[i] + (x.at - y.at);
            }
        }
        return none;
    }
};

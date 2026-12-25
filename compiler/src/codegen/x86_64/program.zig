//! The code of a program in flat lists: what the linker places, and what the next build of the same program starts from.
//! Functions with the same body share their code, and each has its own list of callees. All references are the numbers
//! and places of the module that the front end gave, so nothing here depends on where the linker puts anything.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const common = @import("../common.zig");
const general = @import("../../fast/general.zig").general;
const opt = @import("../../ir/opt.zig");
const Team = @import("../../fast/team.zig").Team;
const Frame = @import("../unwind_tables.zig").Frame;
const Landing = common.Landing;
const Callees = common.Callees;
const Bodies = @import("../bodies.zig").Bodies;
const module = @import("module.zig");
const FunctionCode = module.FunctionCode;
const A = std.mem.Allocator;

pub const none = std.math.maxInt(u32);

pub const Ref = packed struct(u64) {
    /// Of the first byte that the linker fills, in the code. Zero among `Group.names`.
    at: u29 = 0,
    kind: Kind,
    /// Of a call, the place among the callees of the function. Else a place or a number in the module.
    value: u32,

    pub const Kind = enum(u3) { call, function, constant, global, thread, import };
};

pub const Range = extern struct { from: u32 = 0, to: u32 = 0 };
/// Functions with the same code.
pub const Group = extern struct {
    code: Range = .{},
    refs: Range = .{},
    /// What the instructions name besides callees. The code can need less.
    names: Range = .{},
    landings: Range = .{},
    frame: u32 = 0,
    /// Among the frames, or `none`.
    unwinding: u32 = none,
};

/// A list that starts with one of a file. No range has a part of both.
pub fn Table(comptime T: type) type {
    return struct {
        const Self = @This();
        base: []const T = &.{},
        own: std.ArrayList(T) = .empty,

        pub fn len(t: *const Self) usize {
            return t.base.len + t.own.items.len;
        }
        pub fn from(t: *const Self, i: u32) []const T {
            return if (i < t.base.len) t.base[i..] else t.own.items[i - t.base.len ..];
        }
        pub fn of(t: *const Self, r: Range) []const T {
            return if (r.from == r.to) &.{} else t.from(r.from)[0 .. r.to - r.from];
        }
        pub fn add(t: *Self, a: A, items: []const T) Error!Range {
            const start = try number(t.len());
            const end = try number(t.len() + items.len);
            try t.own.appendSlice(a, items);
            return .{ .from = start, .to = end };
        }
    };
}
pub const Error = error{ OutOfMemory, BranchOutOfRange };
fn number(n: usize) Error!u32 {
    return if (n < none) @intCast(n) else error.BranchOutOfRange;
}

/// What says that a function is the one that an earlier build had, and what its callers have from it.
pub const Known = extern struct {
    /// Of `pack.Bodies`.
    row: u32 = none,
    /// They are set after the instructions are made, so the row does not have them.
    attrs: [2]u32 = @splat(0),
    heap: u16 = 0,
    /// See `opt.offers`.
    offers: bool = false,
    _: u8 = 0,

    pub fn of(f: *const ssa.Function, row: u32) Known {
        return .{ .row = row, .attrs = attributes(f), .heap = heapOf(f), .offers = opt.offers(f) };
    }

    /// Whether `f` is still the same, with all that a build reads of it.
    pub fn same(old: Known, f: *const ssa.Function, row: u32) bool {
        return row != none and old.row == row and std.meta.eql(old.attrs, attributes(f)) and old.heap == heapOf(f);
    }

    fn attributes(f: *const ssa.Function) [2]u32 {
        return @bitCast(@as(u64, @bitCast(f.attrs)));
    }
    fn heapOf(f: *const ssa.Function) u16 {
        return switch (f.system_heap) {
            .unknown => 0,
            .allocate => 1,
            .release => 2,
        };
    }
};

pub const Program = struct {
    /// By function, its group, or `none` if it has no code here.
    group: []u32,
    /// By function, where `called` has how many functions its body took in, those, how many it calls, and those. `none`
    /// if it has no code here.
    calls: []u32,
    called: Table(u32) = .{},
    groups: Table(Group) = .{},
    code: Table(u8) = .{},
    refs: Table(Ref) = .{},
    names: Table(Ref) = .{},
    landings: Table(Landing) = .{},
    frames: Table(Frame) = .{},

    pub const Lists = struct {
        /// Whose bodies were read to replace a call, but for those that it calls too.
        inlined: []const u32,
        /// In the order of `common.Callees`.
        callees: []const u32,
    };

    pub fn lists(p: *const Program, i: usize) ?Lists {
        if (p.calls[i] == none) return null;
        const all = p.called.from(p.calls[i]);
        return .{ .inlined = all[1..][0..all[0]], .callees = all[all[0] + 2 ..][0..all[all[0] + 1]] };
    }

    pub fn groupOf(p: *const Program, i: usize) ?*const Group {
        return if (p.group[i] == none) null else &p.groups.from(p.group[i])[0];
    }

    /// The code of a build that made all. `m` has the functions as they were compiled, but not compiled C.
    /// `original` is only there if the program is to be kept.
    pub fn of(a: A, team: Team, m: *const ssa.Module, original: ?Original, bodies: Bodies, results: []const FunctionCode) Error!Program {
        const count = m.functions.items.len;
        var p: Program = .{ .group = try a.alloc(u32, count), .calls = try a.alloc(u32, count) };
        const groups = try p.groups.own.addManyAsSlice(a, results.len);
        try p.lay(a, m, bodies, results, groups);
        const copy: Copy = .{ .groups = groups, .results = results, .code = p.code.own.items, .refs = p.refs.own.items, .landings = p.landings.own.items };
        team.each(groups.len, &copy, Copy.group);

        const work: Work = .{ .p = &p, .groups = groups, .m = m, .original = original, .bodies = bodies };
        if (original != null) {
            var names: Gather(Ref) = try .init(a, team, groups.len);
            defer names.deinit();
            try names.run(&work, Work.names);
            try names.join(a, &p.names.own);
            for (groups, 0..) |*g, i| g.names = .{ .from = try number(names.start(i) + g.names.from), .to = try number(names.start(i) + g.names.to) };
        }
        var called: Gather(u32) = try .init(a, team, count);
        defer called.deinit();
        try called.run(&work, Work.called);
        try called.join(a, &p.called.own);
        for (p.calls, 0..) |*at, i| if (at.* != none) {
            at.* = try number(called.start(i) + at.*);
        };
        return p;
    }

    /// Where each group lies in the lists, and what is no list in it. Those of compiled C stay empty.
    fn lay(p: *Program, a: A, m: *const ssa.Module, bodies: Bodies, results: []const FunctionCode, groups: []Group) Error!void {
        // Few functions have a frame that no other has.
        var frames: std.AutoHashMapUnmanaged(u64, u32) = .empty;
        defer frames.deinit(a);
        var code: usize = 0;
        var refs: usize = 0;
        var landings: usize = 0;
        for (groups, results, bodies.first) |*g, *r, first| {
            g.* = .{};
            if (m.functions.items[first].machine != null) continue;
            if (r.bytes.items.len > std.math.maxInt(@FieldType(Ref, "at"))) return error.BranchOutOfRange;
            g.frame = r.frame catch unreachable;
            g.code.from = try number(code);
            g.refs.from = try number(refs);
            g.landings.from = try number(landings);
            code += r.bytes.items.len;
            refs += r.refs.items.len;
            landings += r.landings.items.len;
            g.code.to = try number(code);
            g.refs.to = try number(refs);
            g.landings.to = try number(landings);
            const f = &(r.unwinding orelse continue);
            var h: std.hash.Wyhash = .init(0);
            ssa.digest.add(&h, .{ f.base, f.size, f.saved[0..f.len] });
            const slot = try frames.getOrPut(a, h.final());
            g.unwinding = if (slot.found_existing) slot.value_ptr.* else none;
            if (g.unwinding != none and alike(f, &p.frames.own.items[g.unwinding])) continue;
            g.unwinding = @intCast(p.frames.own.items.len);
            slot.value_ptr.* = g.unwinding;
            try p.frames.own.append(a, f.*);
        }
        try p.code.own.resize(a, code);
        try p.refs.own.resize(a, refs);
        try p.landings.own.resize(a, landings);
    }

    fn alike(f: *const Frame, g: *const Frame) bool {
        if (f.base != g.base or f.size != g.size or f.len != g.len) return false;
        for (f.saved[0..f.len], g.saved[0..g.len]) |x, y| if (!std.meta.eql(x, y)) return false;
        return true;
    }

    /// Says what function `i` calls and names. Its code follows with `put`.
    pub fn tell(p: *Program, a: A, i: u32, f: *const ssa.Function, original: Original) Error!void {
        var lane: Lane = .{};
        defer lane.deinit();
        var called: std.ArrayList(u32) = .empty;
        defer called.deinit(general);
        try lane.lists(&called, f, original, i);
        p.calls[i] = (try p.called.add(a, called.items)).from;
        var names: std.ArrayList(Ref) = .empty;
        defer names.deinit(general);
        try nameAll(&names, f);
        p.group[i] = (try p.groups.add(a, &.{.{ .names = try p.names.add(a, names.items) }})).from;
    }

    /// Gives function `i` code of its own.
    pub fn put(p: *Program, a: A, i: usize, machine: bool, r: *const FunctionCode) Error!void {
        if (r.bytes.items.len > std.math.maxInt(@FieldType(Ref, "at"))) return error.BranchOutOfRange;
        if (p.group[i] == none) p.group[i] = (try p.groups.add(a, &.{.{}})).from;
        const g = &p.groups.own.items[p.group[i] - p.groups.base.len];
        const refs = try a.alloc(Ref, r.refs.items.len);
        defer a.free(refs);
        for (refs, r.refs.items) |*to, from| to.* = reference(from, machine);
        g.code = try p.code.add(a, r.bytes.items);
        g.refs = try p.refs.add(a, refs);
        g.landings = try p.landings.add(a, r.landings.items);
        g.frame = r.frame catch unreachable;
        g.unwinding = if (r.unwinding) |f| (try p.frames.add(a, &.{f})).from else none;
    }

    /// Function `i` is not in the program any more.
    pub fn drop(p: *Program, i: usize) void {
        p.group[i] = none;
        p.calls[i] = none;
    }
};

/// The functions as they were before calls were replaced by bodies, and what is known of each.
pub const Original = struct { m: *const ssa.Module, known: []const Known };

fn reference(from: module.Relocation, machine: bool) Ref {
    const at: u29, const kind: Ref.Kind, const value: u32 = switch (from) {
        // Compiled C names its callees by their numbers.
        .call => |p| .{ @intCast(p.word_idx), if (machine) .function else .call, if (machine) p.callee else p.place },
        .function => |p| .{ @intCast(p.word_idx), .function, p.target_fn },
        .data => |p| .{ @intCast(p.word_idx), .constant, p.rodata_offset },
        .global => |p| switch (p.target) {
            .global => |at| .{ @intCast(p.word_idx), .global, at },
            .thread => |n| .{ @intCast(p.word_idx), .thread, n },
        },
        .external => |p| .{ @intCast(p.word_idx), .import, p.sym_id },
    };
    return .{ .at = at, .kind = kind, .value = value };
}

/// Adds all that the instructions name besides callees, most of it once.
fn nameAll(out: *std.ArrayList(Ref), f: *const ssa.Function) A.Error!void {
    const from = out.items.len;
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.aux)) |op, lhs, aux| {
        const new: Ref = if (op == .fn_ptr) .{ .kind = .function, .value = aux } else if (opt.reached.named(op)) |what| .{ .value = lhs, .kind = switch (what) {
            .constant => .constant,
            .global => .global,
            .import => .import,
            .thread => .thread,
        } } else continue;
        const old = out.items[from..];
        if (std.mem.findScalar(u64, @ptrCast(old[old.len -| 16..]), @bitCast(new)) == null) try out.append(general, new);
    }
}

/// Fills the lists of the groups.
const Copy = struct {
    groups: []const Group,
    results: []const FunctionCode,
    code: []u8,
    refs: []Ref,
    landings: []Landing,

    fn group(c: *const Copy, _: usize, i: usize) void {
        const g = c.groups[i];
        const r = &c.results[i];
        // Those of compiled C are empty.
        @memcpy(c.code[g.code.from..g.code.to], r.bytes.items[0 .. g.code.to - g.code.from]);
        @memcpy(c.landings[g.landings.from..g.landings.to], r.landings.items[0 .. g.landings.to - g.landings.from]);
        for (c.refs[g.refs.from..g.refs.to], r.refs.items[0 .. g.refs.to - g.refs.from]) |*to, from| to.* = reference(from, false);
    }
};

const Work = struct {
    p: *const Program,
    groups: []Group,
    m: *const ssa.Module,
    original: ?Original,
    bodies: Bodies,

    fn names(w: *const Work, _: *Lane, out: *std.ArrayList(Ref), i: usize) A.Error!void {
        const from = out.items.len;
        try nameAll(out, &w.m.functions.items[w.bodies.first[i]]);
        w.groups[i].names = .{ .from = @intCast(from), .to = @intCast(out.items.len) };
    }

    fn called(w: *const Work, lane: *Lane, out: *std.ArrayList(u32), i: usize) A.Error!void {
        const f = &w.m.functions.items[i];
        const group = w.bodies.group[i];
        const has = group != Bodies.none and f.machine == null;
        w.p.group[i] = if (has) group else none;
        w.p.calls[i] = if (has) @intCast(out.items.len) else none;
        if (has) try lane.lists(out, f, w.original, @intCast(i));
    }
};

pub const Lane = struct {
    callees: Callees align(128) = .{},
    read: Callees = .{},

    fn deinit(lane: *Lane) void {
        lane.callees.deinit(general);
        lane.read.deinit(general);
    }

    /// Appends the lists of `Program.called` for function `i`.
    fn lists(lane: *Lane, out: *std.ArrayList(u32), f: *const ssa.Function, original: ?Original, i: u32) A.Error!void {
        try lane.callees.read(general, f);
        const start = out.items.len;
        try out.append(general, 0);
        if (original) |o| {
            const functions = o.m.functions.items;
            try lane.read.read(general, &functions[i]);
            // A body that replaces a call was itself read with those that it calls.
            var k: usize = 0;
            while (k < lane.read.list.items.len) : (k += 1) {
                const id = lane.read.list.items[k];
                if (id >= functions.len) continue;
                if (o.known[id].offers) try lane.read.more(general, &functions[id]);
                if (lane.callees.place(id) == null) try out.append(general, id);
            }
        }
        out.items[start] = @intCast(out.items.len - start - 1);
        try out.append(general, @intCast(lane.callees.list.items.len));
        try out.appendSlice(general, lane.callees.list.items);
    }
};

/// A list that workers write in parts, each for some neighbours, so that it does not say how they were timed.
pub fn Gather(comptime T: type) type {
    return struct {
        const Self = @This();
        const together = 1024;
        const List = std.ArrayList(T);
        a: A,
        team: Team,
        count: usize,
        parts: []List,
        /// By part, where it starts in the whole.
        starts: []usize,
        lanes: []Lane,

        pub fn init(a: A, team: Team, count: usize) A.Error!Self {
            const n = std.math.divCeil(usize, count, together) catch unreachable;
            const g: Self = .{ .a = a, .team = team, .count = count, .parts = try a.alloc(List, n), .starts = try a.alloc(usize, n), .lanes = try a.alloc(Lane, team.size()) };
            @memset(g.parts, .empty);
            @memset(g.starts, 0);
            @memset(g.lanes, .{});
            return g;
        }
        pub fn deinit(g: *Self) void {
            for (g.parts) |*part| part.deinit(general);
            for (g.lanes) |*lane| lane.deinit();
            g.a.free(g.parts);
            g.a.free(g.starts);
            g.a.free(g.lanes);
        }

        pub fn run(g: *Self, ctx: anytype, comptime one: fn (@TypeOf(ctx), *Lane, *List, usize) A.Error!void) A.Error!void {
            const Job = struct {
                g: *Self,
                ctx: @TypeOf(ctx),
                failed: std.atomic.Value(bool) = .init(false),

                fn part(job: *@This(), lane: usize, at: usize) void {
                    const start_ = at * together;
                    for (start_..@min(start_ + together, job.g.count)) |i|
                        one(job.ctx, &job.g.lanes[lane], &job.g.parts[at], i) catch return job.failed.store(true, .monotonic);
                }
            };
            var job: Job = .{ .g = g, .ctx = ctx };
            g.team.few(g.parts.len, &job, Job.part);
            if (job.failed.load(.monotonic)) return error.OutOfMemory;
            var end: usize = 0;
            for (g.parts, g.starts) |part, *start_| {
                start_.* = end;
                end += part.items.len;
            }
        }

        /// Where the part of `i` starts.
        fn start(g: *const Self, i: usize) usize {
            return g.starts[i / together];
        }

        fn join(g: *Self, a: A, to: *List) A.Error!void {
            if (g.parts.len == 0) return;
            const Job = struct {
                g: *const Self,
                all: []T,
                fn copy(job: *const @This(), _: usize, at: usize) void {
                    const part = job.g.parts[at].items;
                    @memcpy(job.all[job.g.starts[at]..][0..part.len], part);
                }
            };
            const last = g.parts.len - 1;
            const job: Job = .{ .g = g, .all = try to.addManyAsSlice(a, g.starts[last] + g.parts[last].items.len) };
            g.team.few(g.parts.len, &job, Job.copy);
        }
    };
}

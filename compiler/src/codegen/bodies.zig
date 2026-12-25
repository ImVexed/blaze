//! Which functions of a module have the same body but for the functions that they call. Generic code gives many: the
//! same source for two types is often the same instructions. A backend makes the code of such a group once, and each
//! function gives that code its own callees. The numbers of the callees do not reach the code: see `common.Callees`.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const general = @import("../fast/general.zig").general;
const Callees = @import("common.zig").Callees;
const Team = @import("../fast/team.zig").Team;
const A = std.mem.Allocator;

/// What two functions of a group have in common, and what the native store asks about one.
pub fn feed(h: anytype, f: ssa.Function, callees: Callees) void {
    ssa.digest.nativeBody(h, f);
    for (f.insts.items(.op), f.insts.items(.aux)) |op, id| if (op == .call) ssa.digest.add(h, callees.place(id).?);
}

pub const Bodies = struct {
    pub const none = std.math.maxInt(u32);

    /// By function, its group, or `none` if it has no code.
    group: []u32,
    /// By group, its first function.
    first: []u32,
    /// By group, how many functions are in it.
    uses: []u32,

    pub fn deinit(b: Bodies, a: A) void {
        a.free(b.group);
        a.free(b.first);
        a.free(b.uses);
    }

    pub fn of(a: A, team: Team, m: *const ssa.Module) A.Error!Bodies {
        return by(std.hash.Wyhash, a, team, m);
    }

    /// `Hash` only says which functions to compare.
    fn by(comptime Hash: type, a: A, team: Team, m: *const ssa.Module) A.Error!Bodies {
        const functions = m.functions.items;
        const group = try a.alloc(u32, functions.len);
        errdefer a.free(group);
        const prints = try a.alloc(u64, functions.len);
        defer a.free(prints);
        const lanes = try a.alloc(Lane, team.size());
        defer a.free(lanes);
        @memset(lanes, .{});
        defer for (lanes) |*lane| lane.deinit();
        var first: std.ArrayList(u32) = .empty;
        defer first.deinit(a);

        const Work = struct {
            m: *const ssa.Module,
            lanes: []Lane,
            prints: []u64,
            group: []u32,
            first: []const u32 = &.{},

            fn print(w: *const @This(), lane: usize, i: usize) void {
                w.prints[i] = w.lanes[lane].print(Hash, &w.m.functions.items[i]) catch return w.lanes[lane].fail();
            }

            fn compare(w: *const @This(), lane: usize, i: usize) void {
                if (w.group[i] == none or w.first[w.group[i]] == i) return;
                const all = w.m.functions.items;
                const same = w.lanes[lane].same(&all[w.first[w.group[i]]], &all[i]) catch return w.lanes[lane].fail();
                if (!same) w.group[i] = stray;
            }
        };
        var work: Work = .{ .m = m, .lanes = lanes, .prints = prints, .group = group };
        team.each(functions.len, &work, Work.print);
        for (lanes) |lane| if (lane.failed) return error.OutOfMemory;

        var groups: std.HashMapUnmanaged(u64, u32, Printed, 80) = .empty;
        defer groups.deinit(a);
        for (functions, prints, group, 0..) |*f, key, *g, i| {
            if (f.absent()) {
                g.* = none;
                continue;
            }
            const slot = if (alone(m, i)) null else try groups.getOrPut(a, key);
            if (slot) |s| {
                if (s.found_existing) {
                    g.* = s.value_ptr.*;
                    continue;
                }
            }
            g.* = @intCast(first.items.len);
            if (slot) |s| s.value_ptr.* = g.*;
            try first.append(a, @intCast(i));
        }
        work.first = first.items;
        team.each(functions.len, &work, Work.compare);
        for (lanes) |lane| if (lane.failed) return error.OutOfMemory;
        for (group, 0..) |*g, i| {
            if (g.* == stray) {
                g.* = @intCast(first.items.len);
                try first.append(a, @intCast(i));
            }
        }

        const uses = try a.alloc(u32, first.items.len);
        errdefer a.free(uses);
        @memset(uses, 0);
        for (group) |g| {
            if (g != none) {
                uses[g] += 1;
            }
        }
        return .{ .group = group, .first = try first.toOwnedSlice(a), .uses = uses };
    }

    /// Puts functions of one group whose callees at some place have different `masks` into groups of their own. The
    /// groups that were there keep their first functions and numbers.
    pub fn part(b: *Bodies, a: A, team: Team, m: *const ssa.Module, masks: []const u32) A.Error!void {
        const prints = try a.alloc(u64, b.group.len);
        defer a.free(prints);
        const lanes = try a.alloc(Lane, team.size());
        defer a.free(lanes);
        @memset(lanes, .{});
        defer for (lanes) |*lane| lane.deinit();
        const Work = struct {
            m: *const ssa.Module,
            lanes: []Lane,
            prints: []u64,
            b: *Bodies,
            masks: []const u32,

            fn read(w: *const @This(), lane: *Lane, i: usize) A.Error![]const u8 {
                const from = lane.masks.items.len;
                try lane.callees.read(general, &w.m.functions.items[i]);
                for (lane.callees.list.items) |id| {
                    try lane.masks.append(general, if (id < w.masks.len) w.masks[id] else none);
                }
                return std.mem.sliceAsBytes(lane.masks.items[from..]);
            }

            fn print(w: *const @This(), at: usize, i: usize) void {
                if (w.b.group[i] == none or w.b.uses[w.b.group[i]] < 2) return;
                const lane = &w.lanes[at];
                lane.masks.clearRetainingCapacity();
                w.prints[i] = std.hash.Wyhash.hash(w.b.group[i], w.read(lane, i) catch return lane.fail());
            }

            fn compare(w: *const @This(), at: usize, i: usize) void {
                if (w.b.group[i] == none or w.b.uses[w.b.group[i]] < 2) return;
                const lane = &w.lanes[at];
                lane.masks.clearRetainingCapacity();
                const n = (w.read(lane, w.b.first[w.b.group[i]]) catch return lane.fail()).len;
                _ = w.read(lane, i) catch return lane.fail();
                const both = std.mem.sliceAsBytes(lane.masks.items);
                if (!std.mem.eql(u8, both[0..n], both[n..])) w.b.group[i] = stray;
            }
        };
        const work: Work = .{ .m = m, .lanes = lanes, .prints = prints, .b = b, .masks = masks };
        team.each(b.group.len, &work, Work.print);
        for (lanes) |lane| if (lane.failed) return error.OutOfMemory;
        var first: std.ArrayList(u32) = .fromOwnedSlice(b.first);
        defer b.first = first.toOwnedSlice(a) catch first.items;
        const before = first.items.len;
        var groups: std.HashMapUnmanaged(u64, u32, Printed, 80) = .empty;
        defer groups.deinit(a);
        for (0..before) |g| if (b.uses[g] > 1) try groups.put(a, prints[first.items[g]], @intCast(g));
        for (b.group, prints, 0..) |*g, key, i| {
            if (g.* == none or b.uses[g.*] < 2) continue;
            const slot = try groups.getOrPut(a, key);
            if (!slot.found_existing) {
                slot.value_ptr.* = @intCast(first.items.len);
                try first.append(a, @intCast(i));
            }
            g.* = slot.value_ptr.*;
        }
        b.first = first.items;
        const old = b.uses;
        b.uses = try a.alloc(u32, first.items.len);
        @memset(b.uses, 2);
        a.free(old);
        team.each(b.group.len, &work, Work.compare);
        for (lanes) |lane| if (lane.failed) return error.OutOfMemory;
        for (b.group, 0..) |*g, i| {
            if (g.* == stray) {
                g.* = @intCast(first.items.len);
                try first.append(a, @intCast(i));
            }
        }
        b.uses = try a.realloc(b.uses, first.items.len);
        @memset(b.uses, 0);
        for (b.group) |g| {
            if (g != none) {
                b.uses[g] += 1;
            }
        }
    }

    /// While the groups are made: like another function by its print alone.
    const stray = none - 1;

    /// Code that came compiled is no SSA, and a trace says what became of one function.
    fn alone(m: *const ssa.Module, i: usize) bool {
        return m.functions.items[i].machine != null or @import("../ir/explain.zig").Trace.get(m, i) != null;
    }
};

const Printed = struct {
    pub fn hash(_: Printed, key: u64) u64 {
        return key;
    }

    pub fn eql(_: Printed, x: u64, y: u64) bool {
        return x == y;
    }
};

const Lane = struct {
    callees: Callees align(128) = .{},
    bytes: std.ArrayList(u8) = .empty,
    masks: std.ArrayList(u32) = .empty,
    failed: bool = false,

    fn deinit(lane: *Lane) void {
        lane.masks.deinit(general);
        lane.callees.deinit(general);
        lane.bytes.deinit(general);
    }

    fn fail(lane: *Lane) void {
        lane.failed = true;
    }

    fn print(lane: *Lane, comptime Hash: type, f: *const ssa.Function) A.Error!u64 {
        if (f.absent() or f.machine != null) return 0;
        try lane.callees.read(general, f);
        var h: Hash = .init(0);
        feed(&h, f.*, lane.callees);
        return h.final();
    }

    fn same(lane: *Lane, f: *const ssa.Function, g: *const ssa.Function) A.Error!bool {
        lane.bytes.clearRetainingCapacity();
        try lane.callees.read(general, f);
        var tape: Tape = .{ .bytes = &lane.bytes };
        feed(&tape, f.*, lane.callees);
        if (tape.failed) return error.OutOfMemory;
        try lane.callees.read(general, g);
        var check: Check = .{ .left = lane.bytes.items };
        feed(&check, g.*, lane.callees);
        return check.same and check.left.len == 0;
    }
};

/// Two hashers that keep all they are given: one writes it down, the other compares it.
const Tape = struct {
    bytes: *std.ArrayList(u8),
    failed: bool = false,

    pub fn update(t: *Tape, part: []const u8) void {
        t.bytes.appendSlice(general, part) catch {
            t.failed = true;
        };
    }
};
const Check = struct {
    left: []const u8,
    same: bool = true,

    pub fn update(c: *Check, part: []const u8) void {
        c.same = c.same and std.mem.startsWith(u8, c.left, part);
        if (c.same) c.left = c.left[part.len..];
    }
};

test "functions are of one group only if their bodies are the same, also when their prints are" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    // What each adds to its argument, and which two it calls.
    const made = [_]struct { u64, u32, u32 }{
        .{ 1, 0, 1 },
        .{ 2, 0, 1 },
        .{ 1, 3, 2 },
        .{ 1, 2, 2 },
        .{ 2, 5, 0 },
        .{ 1, 4, 4 },
    };
    for (made) |x| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const sum = try b.add(try b.param(0), try b.constU64(x[0]));
        try b.ret(try b.call(x[2], .u64, &.{try b.call(x[1], .u64, &.{sum})}));
        _ = try m.addFunction(a, try b.finish());
    }
    _ = try m.addFunction(a, .{ .name = "" });
    const Same = struct {
        fn init(_: u64) @This() {
            return .{};
        }

        pub fn update(_: *@This(), _: []const u8) void {}

        fn final(_: @This()) u64 {
            return 0;
        }
    };
    const pool = try @import("../fast/work_pool.zig").WorkPool.init(t.allocator, t.io, 2);
    defer pool.deinit();
    for ([_]Team{ .{}, .{ .pool = pool } }) |team| {
        const b = try Bodies.of(t.allocator, team, &m);
        defer b.deinit(t.allocator);
        try t.expectEqualSlices(u32, &.{ 0, 1, 0, 2, 1, 2, Bodies.none }, b.group);
        try t.expectEqualSlices(u32, &.{ 0, 1, 3 }, b.first);
        try t.expectEqualSlices(u32, &.{ 2, 2, 2 }, b.uses);
        // One that says nothing puts all but the first and its like into groups of their own.
        const weak = try Bodies.by(Same, t.allocator, team, &m);
        defer weak.deinit(t.allocator);
        try t.expectEqualSlices(u32, &.{ 0, 1, 0, 2, 3, 4, Bodies.none }, weak.group);
    }
}

test "each function with the same body calls its own callees" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const leaves = 4;
    const callers = 200;
    var random = std.Random.DefaultPrng.init(3);
    const r = random.random();
    var calls: [callers][2]u32 = undefined;
    // What each gives for one argument.
    var gives: [leaves + callers]u64 = undefined;
    const x = 11;
    for (0..leaves + callers) |i| {
        var b = try ssa.SsaBuilder.init(a, "", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        if (i < leaves) {
            try b.ret(try b.mul(try b.param(0), try b.constU64(i + 2)));
            gives[i] = x * (i + 2);
        } else {
            // Of any before it, at times the same twice.
            const own = &calls[i - leaves];
            for (own) |*id| id.* = r.uintLessThan(u32, if (i % 2 == 0) leaves else @intCast(i));
            const one = try b.call(own[0], .u64, &.{try b.param(0)});
            const two = try b.call(own[1], .u64, &.{try b.param(0)});
            try b.ret(try b.add(try b.bitXor(one, try b.constU64(i % 3)), try b.shl(two, try b.constU64(1))));
            gives[i] = (gives[own[0]] ^ (i % 3)) +% (gives[own[1]] << 1);
        }
        _ = try m.addFunction(a, try b.finish());
    }
    const bodies = try Bodies.of(a, .{}, &m);
    // Three constants, each with one callee and with two.
    try t.expect(bodies.first.len <= leaves + 6);
    var code = try @import("tests/calling.zig").publish(t.allocator, &m);
    defer code.deinit();
    for (gives, 0..) |want, i| {
        errdefer std.debug.print("function {d}\n", .{i});
        try t.expectEqual(want, (try code.getFn(*const fn (u64) callconv(.c) u64, @intCast(i)))(x));
    }
}

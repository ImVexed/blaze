//! Persistent inlining summaries. Only cleanup can expose new callees after
//! a rewrite, so refresh the edges of those bodies before scheduling callers.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Bitset = @import("../../fast/bitset.zig").Bitset;
const A = std.mem.Allocator;

pub const max_calls = 16;

/// Why a call stays a call.
pub const Refusal = enum {
    /// Its body is not here.
    external,
    /// The source says so.
    never,
    /// It can reach itself.
    recursion,
    /// A tail call, which gives its own frame to the callee.
    tail,
    /// More than any call may bring in.
    size,
    /// It calls too many different functions.
    calls,
    /// It gives out the address of a local that would live on in the caller.
    stack,
    /// It does not come back.
    diverges,
    /// It cannot panic, so the landing pad of this call goes first.
    unwinds,
    /// It asks the kernel, or reads its arguments by address.
    system,
    /// The call does not pass what the body takes.
    signature,
    cold,
    /// Samples say that it hardly runs.
    rare,
    /// Too long for what is saved.
    cost,
    /// The caller, or the program, has grown enough.
    budget,
};

/// What the inliner knows of a body with branches or calls.
pub const Graph = struct {
    /// Nothing else is set then, except the calls of a recursive one.
    refused: ?Refusal = null,
    calls: [max_calls]u32 = @splat(ssa.NONE),
    call_count: u8 = 0,
    pair_words: u8 = 0,
    returns: u8 = 0,

    pub fn hasCall(self: Graph, id: u32) bool {
        for (self.calls[0..self.call_count]) |c| if (c == id) return true;
        return false;
    }

    pub fn addCall(self: *Graph, id: u32) bool {
        if (self.hasCall(id)) return true;
        if (self.call_count == max_calls) return false;
        self.calls[self.call_count] = id;
        self.call_count += 1;
        return true;
    }
};
const choices = @import("choices.zig");
const State = enum { fresh, visiting, done };

/// Callees before their callers. A place in it does not depend on the number of a function.
pub const Order = struct {
    ids: []const u32,
    /// By function, the calls of it and the places that take its address.
    uses: []u32,
    /// All instructions of the program.
    size: usize,

    fn hotter(funcs: []const ssa.Function, lhs: u32, rhs: u32) bool {
        const l = funcs[lhs].profile_count;
        const r = funcs[rhs].profile_count;
        return if (l == r) lhs < rhs else l > r;
    }

    pub fn init(a: A, scratch: A, funcs: []const ssa.Function, measured: usize) !Order {
        const roots = try scratch.alloc(u32, funcs.len);
        const ids = try a.alloc(u32, funcs.len);
        const uses = try a.alloc(u32, funcs.len);
        @memset(uses, 0);
        var size: usize = 0;
        for (roots, funcs, 0..) |*root, *f, i| {
            root.* = @intCast(i);
            size += f.insts.len;
        }
        if (measured != 0) std.mem.sortUnstable(u32, roots, funcs, hotter);

        // Postorder without recursion. An address use also rules out sole use.
        const Edges = ssa.remap.Edges;
        const Frame = struct { id: u32, edges: Edges };
        const stack = try scratch.alloc(Frame, funcs.len);
        const seen = try Bitset.init(scratch, funcs.len);
        var n: usize = 0;
        for (roots) |root| {
            if (seen.get(root)) continue;
            seen.set(root);
            stack[0] = .{ .id = root, .edges = .{ .ops = funcs[root].insts.items(.op) } };
            var depth: usize = 1;
            while (depth != 0) {
                const top = &stack[depth - 1];
                if (top.edges.next(true)) |site| {
                    const f = &funcs[top.id];
                    const id = f.insts.items(.aux)[site];
                    if (id >= funcs.len) continue;
                    uses[id] +|= 1;
                    if (seen.get(id) or f.insts.items(.op)[site] != .call) continue;
                    seen.set(id);
                    stack[depth] = .{ .id = id, .edges = .{ .ops = funcs[id].insts.items(.op) } };
                    depth += 1;
                } else {
                    ids[n] = top.id;
                    n += 1;
                    depth -= 1;
                }
            }
        }
        std.debug.assert(n == funcs.len);
        return .{ .ids = ids, .uses = uses, .size = size };
    }

    pub fn at(order: Order, rank: usize) usize {
        return order.ids[rank];
    }
};

pub const Work = struct {
    /// Has all that is kept between rounds, and is the round driver's.
    arena: A,
    active: []bool,
    remaining: []u16,
    program_remaining: ?usize = null,
    leaves: Bitset,
    graphs: []Graph,
    /// By function, those that it calls, and with `address` those of which it only takes the address.
    targets: []std.ArrayList(u32),
    /// Those of the last round that walked over the whole program. Null for a round that has to.
    order: ?Order = null,
    silent: ?Bitset = null,

    const address = 1 << 31;

    pub fn init(a: A, capacity: usize) !Work {
        const active = try a.alloc(bool, capacity);
        @memset(active, true);
        const remaining = try a.alloc(u16, capacity);
        // Preserve the old aggregate import ceiling even if cleanup repeatedly shrinks a caller.
        @memset(remaining, 3 * choices.limits.caller);
        const targets = try a.alloc(std.ArrayList(u32), capacity);
        @memset(targets, .empty);
        return .{
            .arena = a,
            .active = active,
            .remaining = remaining,
            .leaves = try Bitset.init(a, capacity),
            .graphs = try a.alloc(Graph, capacity),
            .targets = targets,
        };
    }

    /// Whether so few functions changed that what is known of the others is worth more than another walk over them.
    /// Inlining changes no order of the calls that stay, and a proof about a function stays true however it is rewritten.
    pub fn few(changed: []const bool) bool {
        return std.mem.countScalar(bool, changed, true) < changed.len / 64;
    }

    /// Before a round. `first`: before the second one, which is the first to have code that the passes cleaned up.
    pub fn refresh(w: *Work, funcs: []const ssa.Function, changed: []const bool, first: bool) !void {
        if (first or !few(changed)) {
            w.order = null;
            w.silent = null;
        }
        for (funcs, changed, 0..) |*f, dirty, i| {
            if (first or dirty) try w.name(i, f, funcs.len);
            w.active[i] = dirty;
            if (dirty) continue;
            for (w.targets[i].items) |id| {
                if (id & address != 0 or !changed[id]) continue;
                w.active[i] = true;
                break;
            }
        }
    }

    /// Says anew which functions `f` names.
    pub fn name(w: *Work, i: usize, f: *const ssa.Function, functions: usize) !void {
        const targets = &w.targets[i];
        w.count(targets.items, -1);
        targets.clearRetainingCapacity();
        var edges = ssa.remap.Edges{ .ops = f.insts.items(.op) };
        while (edges.next(true)) |site| {
            const id = f.insts.items(.aux)[site];
            const only: u32 = if (f.insts.items(.op)[site] == .call) 0 else address;
            if (id < functions) try targets.append(w.arena, id | only);
        }
        w.count(targets.items, 1);
    }

    fn count(w: *Work, targets: []const u32, by: i2) void {
        const order = w.order orelse return;
        for (targets) |id| {
            const uses = &order.uses[id & ~@as(u32, address)];
            uses.* = @intCast(@as(i64, uses.*) + by);
        }
    }
};

/// An eligible non-leaf can carry up to `max_calls` direct edges. Any edge
/// reaching a visiting ancestor closes a cycle; keep every body on that cycle
/// callable without expanding it on each sweep, while acyclic prefixes still inline.
pub fn stopCycles(a: A, graphs: []Graph) !void {
    const state = try a.alloc(State, graphs.len);
    defer a.free(state);
    @memset(state, .fresh);
    const Frame = struct { id: usize, next: u8 = 0 };
    const stack = try a.alloc(Frame, graphs.len);
    defer a.free(stack);
    for (0..graphs.len) |start| {
        if (state[start] != .fresh or graphs[start].refused != null) continue;
        state[start] = .visiting;
        stack[0] = .{ .id = start };
        var depth: usize = 1;
        while (depth != 0) {
            const top = &stack[depth - 1];
            const g = graphs[top.id];
            if (g.refused != null or top.next >= g.call_count) {
                state[top.id] = .done;
                depth -= 1;
                continue;
            }
            const next = g.calls[top.next];
            top.next += 1;
            if (next >= graphs.len or graphs[next].refused != null) continue;
            switch (state[next]) {
                .done => {},
                .fresh => {
                    state[next] = .visiting;
                    stack[depth] = .{ .id = next };
                    depth += 1;
                },
                .visiting => {
                    // Unwind every active frame in the cycle back through `next`.
                    while (depth != 0) {
                        depth -= 1;
                        const member = stack[depth].id;
                        graphs[member].refused = .recursion;
                        state[member] = .done;
                        if (member == next) break;
                    }
                },
            }
        }
    }
}

test "stopCycles breaks multi-edge cycles while preserving acyclic prefixes and diamonds" {
    const t = std.testing;
    // 0 -> {1, 2}, 1 -> {3}, 2 -> {3} (diamond), 3 -> {4}, 4 -> {3} (cycle)
    var g0 = Graph{};
    try t.expect(g0.addCall(1) and g0.addCall(2));
    var g1 = Graph{};
    try t.expect(g1.addCall(3));
    var g2 = Graph{};
    try t.expect(g2.addCall(3));
    var g3 = Graph{};
    try t.expect(g3.addCall(4));
    var g4 = Graph{};
    try t.expect(g4.addCall(3));
    var graphs = [_]Graph{ g0, g1, g2, g3, g4 };
    try stopCycles(t.allocator, &graphs);
    try t.expectEqual(null, graphs[0].refused);
    try t.expectEqual(null, graphs[1].refused);
    try t.expectEqual(null, graphs[2].refused);
    try t.expectEqual(.recursion, graphs[3].refused);
    try t.expectEqual(.recursion, graphs[4].refused);
}

test "the uses that rounds count one by one are those of a walk over the program" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const count = 256;
    var random: std.Random.DefaultPrng = .init(1);
    var funcs: [count]ssa.Function = undefined;
    // Each names two functions, in a call or by address.
    const name = struct {
        fn name(b: A, r: std.Random) !ssa.Function {
            var f: ssa.Function = .{ .name = "" };
            for (0..2) |_| try f.insts.append(b, .{
                .op = if (r.boolean()) .call else .fn_ptr,
                .ty = .u64,
                .aux = r.uintLessThan(u32, count + 1),
            });
            return f;
        }
    }.name;
    for (&funcs) |*f| f.* = try name(a, random.random());
    var changed: [count]bool = @splat(true);
    var work: Work = try .init(a, count);
    try work.refresh(&funcs, &changed, true);
    work.order = try .init(a, a, &funcs, 0);
    const ids = work.order.?.ids;
    for (0..20) |round| {
        changed = @splat(false);
        for (0..count / 64 - 1) |_| {
            const i = random.random().uintLessThan(usize, count);
            funcs[i] = try name(a, random.random());
            changed[i] = true;
        }
        try work.refresh(&funcs, &changed, false);
        // The inliner changes one more before it asks for the order.
        funcs[round] = try name(a, random.random());
        try work.name(round, &funcs[round], count);
        const walked: Order = try .init(a, a, &funcs, 0);
        try t.expectEqualSlices(u32, walked.uses, work.order.?.uses);
        try t.expectEqual(ids.ptr, work.order.?.ids.ptr);
        for (funcs, work.active, changed, 0..) |f, active, dirty, i| {
            const calls = for (f.insts.items(.op), f.insts.items(.aux)) |op, id| {
                if (op == .call and id < count and changed[id]) break true;
            } else false;
            // The last one was not there yet when the round began.
            if (i != round) try t.expectEqual(dirty or calls, active);
        }
    }
    changed = @splat(true);
    try work.refresh(&funcs, &changed, false);
    try t.expectEqual(null, work.order);
}

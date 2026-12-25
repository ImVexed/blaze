//! What a build without a goal makes of a function: small functions take the place of their calls, and then the function
//! is cleaned up. Callees are finished before their callers, so each function is worked on once. What it becomes depends
//! only on itself and on the small functions that it reaches through small ones, so an edit makes no other function
//! again.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const inliner = @import("inliner.zig");
const pipeline = @import("pipeline.zig");
const landing = @import("landing.zig");
const transfers = @import("transfers.zig");
const Trace = @import("../explain.zig").Trace;
const runs = @import("../passes.zig").runs;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Team = @import("../../fast/team.zig").Team;
const Graph = @import("call_graph.zig").Graph;
const F = ssa.Function;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const heap = std.heap;
const none = ssa.NONE;

/// The most instructions that such a function has as the front end wrote it. Most of them are gone when it is finished.
fn most(f: *const F) usize {
    return switch (f.attrs.inlining) {
        .always => 1024,
        .hint => 256,
        .auto => 96,
        .never => 0,
    };
}
/// The most that a call may bring in of a finished one, before what `inliner.decide` adds to it.
const limit = 48;

/// Whether the body can end up in a caller. That depends on nothing but the function, so one that says no before and
/// after it changes leaves its callers as they are.
pub fn offers(f: *const F) bool {
    return inliner.offers(f) or small(f);
}

fn small(f: *const F) bool {
    const blocks = f.blocks.items.len;
    if (f.machine != null or blocks == 0 or blocks > 64 or f.insts.len > most(f)) return false;
    return !f.attrs.cold and !f.attrs.noreturn_ and !inliner.tails(f);
}

/// `a` is an arena. The columns of `module` are borrowed. `vectors`: the code generator takes them as values.
pub fn run(a: A, team: Team, module: *ssa.Module, vectors: bool) !void {
    const count = module.functions.items.len;
    var arena: heap.ArenaAllocator = .init(heap.smp_allocator);
    defer arena.deinit();
    const scratch = arena.allocator();
    const circles: Circles = try .of(scratch, team, module.functions.items);
    const own = try scratch.alloc(heap.ArenaAllocator, ssa.jobs.lanes(team.pool));
    for (own) |*x| x.* = .init(heap.smp_allocator);
    defer for (own) |*x| x.deinit();
    var work: Work = .{
        .own = own,
        .vectors = vectors,
        .module = module,
        .output = .{ .child = a },
        .circles = circles,
        .leaves = try .init(scratch, count),
        .silent = try .init(scratch, count),
        .graphs = try scratch.alloc(Graph, count),
        .kinds = try scratch.alloc(Kind, count),
        .failures = try .init(scratch, team.pool),
    };
    @memset(work.graphs, .{ .refused = .never });
    @memset(work.kinds, .{});
    for (0..circles.ends.len) |i| {
        const ids = circles.order[if (i == 0) 0 else circles.ends[i - 1]..circles.ends[i]];
        try ssa.jobs.each(if (ids.len < ssa.jobs.team_min) null else team.pool, module, ids, &work, Work.one);
        try work.failures.check();
        for (ids) |id| {
            if (work.kinds[id].leaf) work.leaves.set(id);
            if (work.kinds[id].silent) work.silent.?.set(id);
        }
    }
}

const Kind = packed struct { leaf: bool = false, silent: bool = false };

const Work = struct {
    module: *ssa.Module,
    output: ssa.jobs.Output,
    circles: Circles,
    /// Of what is finished and small: which are one line, which cannot unwind, and what is known of the others.
    leaves: Bitset,
    silent: ?Bitset,
    graphs: []Graph,
    kinds: []Kind,
    failures: ssa.jobs.First(anyerror),
    /// By lane, where the function is while it is worked on.
    own: []heap.ArenaAllocator,
    vectors: bool,

    fn one(w: *Work, i: usize, lane: usize, scratch: *ssa.jobs.Scratch) void {
        if (w.failures.skips(i)) return;
        defer _ = w.own[lane].reset(.{ .retain_with_limit = 1 << 24 });
        w.finish(i, w.own[lane].allocator(), scratch) catch |err| w.failures.put(lane, i, err);
    }

    fn finish(w: *Work, i: usize, own: A, scratch: *ssa.jobs.Scratch) !void {
        const f = &w.module.functions.items[i];
        if (f.machine != null or f.blocks.items.len == 0) return;
        const trace = Trace.at(w.module.traces, i);
        f.* = try f.clone(own);
        if (f.insts.len <= 8192) try w.takeIn(i, own, scratch.allocator());
        // Of the length that it knows now, which the call of the library reads each time.
        if (runs(.transfers)) _ = try transfers.run(own, w.module, i);
        _ = try pipeline.optimize(.release, own, f, scratch, &.{}, .{ .vectors = w.vectors }, trace);
        f.* = try f.clone(w.output.allocator());
        if (w.circles.of_[i] == none) return;
        const all = w.module.functions.items;
        if (inliner.straight(f, most(f))) {
            w.kinds[i].leaf = true;
        } else w.graphs[i] = inliner.classify(f, i, all);
        w.kinds[i].silent = inliner.silentBody(w.module, f);
    }

    /// Whether a call of `id` in `caller` could go. Nothing else about `id` may be read before: it could be in work.
    fn ready(w: *const Work, caller: usize, id: u32) bool {
        return id < w.circles.of_.len and w.circles.of_[id] != none and w.circles.of_[id] != w.circles.of_[caller];
    }

    fn takeIn(w: *Work, id: usize, own: A, scratch: A) !void {
        const module = w.module;
        const all = module.functions.items;
        const f = &all[id];
        _ = try inliner.dropPads(own, scratch, module, id, &w.silent);
        if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .call) == null) return;
        const targets = f.insts.items(.aux);
        var sites: std.AutoHashMapUnmanaged(u32, u16) = .empty;
        var edges: ssa.remap.Edges = .{ .ops = f.insts.items(.op) };
        const from_start = edges;
        while (edges.next(false)) |site| {
            if (!w.ready(id, targets[site])) continue;
            const slot = try sites.getOrPutValue(scratch, targets[site], 0);
            slot.value_ptr.* += 1;
        }
        edges = from_start;
        var selected: ArrayList(u16) = .empty;
        var added: usize = 0;
        var available: usize = 4096;
        while (edges.next(false)) |site| {
            const target = targets[site];
            if (!w.ready(id, target) or inliner.refusal(id, all, site, w.leaves, w.graphs) != null) continue;
            const callee = &all[target];
            // The code generator refuses such a call, and has to see it for that.
            if (!fits(f, site, callee)) continue;
            var raw = callee.insts.len;
            if (w.leaves.get(target)) raw -= 2 else {
                raw += @as(usize, w.graphs[target].returns) * w.graphs[target].pair_words * 2;
            }
            if (f.unwinds(site)) raw += landing.growth(callee);
            const decision = inliner.why_inlined(.{
                .caller = f,
                .callee = callee,
                .site = site,
                // How many call it elsewhere is not for this function to know.
                .uses = 2,
                .sites = sites.get(target).?,
                .limit = limit,
                .available = available,
                .program = std.math.maxInt(usize),
                .raw = raw,
                .room = 8192 - f.insts.len -| added,
            });
            if (decision.refused != null) continue;
            available -= @max(1, decision.cost);
            added += raw;
            try selected.append(scratch, @intCast(site));
        }
        if (selected.items.len == 0) return;
        try inliner.rewrite(own, scratch, module, id, added, w.leaves, w.graphs, selected.items, .owned);
    }
};

fn fits(f: *const F, site: usize, callee: *const F) bool {
    const types = f.insts.items(.ty);
    const args = f.physicalArgs(site);
    if (args.len != callee.param_count) return false;
    for (args, callee.param_types[0..args.len]) |arg, ty| if (!types[arg].sameRegister(ty)) return false;
    return types[site] == .void or types[site].sameRegister(callee.ret_type);
}

/// The small functions, and which of them call each other in a circle. Such calls stay.
pub const Circles = struct {
    /// By function, its circle, which is `none` for one that is not small. Most have one member.
    of_: []const u32,
    /// All functions, callees before their callers except in a circle, and those that no caller takes in last. Up to
    /// each end, none but those of one circle call each other.
    order: []const usize,
    ends: []const usize,

    const Read = struct {
        a: A,
        all: []const F,
        /// By function, the small ones that it calls. Null if it is not small.
        calls: []?[]const u32,
        failed: std.atomic.Value(bool) = .init(false),

        fn one(r: *Read, _: usize, i: usize) void {
            r.calls[i] = r.read(&r.all[i]) catch return r.failed.store(true, .monotonic);
        }

        fn read(r: *const Read, f: *const F) A.Error!?[]const u32 {
            if (!offers(f)) return null;
            var out: ArrayList(u32) = .empty;
            var edges: ssa.remap.Edges = .{ .ops = f.insts.items(.op) };
            while (edges.next(false)) |site| {
                const id = f.insts.items(.aux)[site];
                if (id < r.all.len and std.mem.findScalar(u32, out.items, id) == null and offers(&r.all[id])) {
                    try out.append(r.a, id);
                }
            }
            return out.items;
        }
    };

    const Frame = struct { id: u32, next: u32 = 0 };

    /// `a` is an arena for all threads.
    pub fn of(a: A, team: Team, all: []const F) !Circles {
        var read: Read = .{ .a = a, .all = all, .calls = try a.alloc(?[]const u32, all.len) };
        team.each(all.len, &read, Read.one);
        if (read.failed.load(.monotonic)) return error.OutOfMemory;
        const calls = read.calls;
        // Tarjan's algorithm, which finds a circle after all that it calls.
        const circle = try a.alloc(u32, all.len);
        const seen = try a.alloc(u32, all.len);
        const low = try a.alloc(u32, all.len);
        const height = try a.alloc(u32, all.len);
        for ([_][]u32{ circle, seen }) |list| @memset(list, none);
        var frames: ArrayList(Frame) = .empty;
        var open: ArrayList(u32) = .empty;
        var visited: u32 = 0;
        var circles: u32 = 0;
        var top: u32 = 0;
        for (calls, 0..) |is_small, root| {
            if (is_small == null or seen[root] != none) continue;
            try frames.append(a, .{ .id = @intCast(root) });
            while (frames.items.len != 0) {
                const frame = &frames.items[frames.items.len - 1];
                const id = frame.id;
                if (seen[id] == none) {
                    seen[id] = visited;
                    low[id] = visited;
                    visited += 1;
                    try open.append(a, id);
                }
                const list = calls[id].?;
                if (frame.next < list.len) {
                    const to = list[frame.next];
                    frame.next += 1;
                    if (seen[to] == none) {
                        try frames.append(a, .{ .id = to });
                    } else if (circle[to] == none) low[id] = @min(low[id], seen[to]);
                    continue;
                }
                _ = frames.pop();
                if (frames.items.len != 0) {
                    const caller = frames.items[frames.items.len - 1].id;
                    low[caller] = @min(low[caller], low[id]);
                }
                if (low[id] != seen[id]) continue;
                const start = std.mem.findScalarLast(u32, open.items, id).?;
                var above: u32 = 0;
                for (open.items[start..]) |member| circle[member] = circles;
                for (open.items[start..]) |member| {
                    for (calls[member].?) |to| {
                        if (circle[to] != circles) above = @max(above, height[to] + 1);
                    }
                }
                for (open.items[start..]) |member| height[member] = above;
                open.shrinkRetainingCapacity(start);
                circles += 1;
                top = @max(top, above + 1);
            }
        }
        const ends = try a.alloc(usize, top + 1);
        @memset(ends, 0);
        for (calls, height) |is_small, *h| {
            if (is_small == null) h.* = top;
            ends[h.*] += 1;
        }
        var sum: usize = 0;
        for (ends) |*end| {
            sum += end.*;
            end.* = sum;
        }
        const order = try a.alloc(usize, all.len);
        var i = all.len;
        while (i != 0) {
            i -= 1;
            ends[height[i]] -= 1;
            order[ends[height[i]]] = i;
        }
        // Now each has its start.
        for (ends[0..top], ends[1..]) |*end, next| end.* = next;
        ends[top] = all.len;
        return .{ .of_ = circle, .order = order, .ends = ends };
    }
};

test "a copy whose length a caller knows is no call of the library" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    const memcpy = try m.internExternSym(a, "memcpy");
    var b = try ssa.SsaBuilder.init(a, "copy", &.{ .ptr, .ptr, .u64 }, .void);
    b.switchToBlock(try b.createBlock());
    _ = try b.callIndirect(
        try b.externAddr(memcpy),
        .ptr,
        &.{ try b.param(0), try b.param(1), try b.param(2) },
    );
    try b.ret(null);
    const copy = try m.addFunction(a, try b.finish());
    b = try ssa.SsaBuilder.init(a, "caller", &.{ .ptr, .ptr }, .void);
    b.switchToBlock(try b.createBlock());
    _ = try b.call(copy, .void, &.{ try b.param(0), try b.param(1), try b.constU64(16) });
    try b.ret(null);
    const caller = try m.addFunction(a, try b.finish());
    try run(a, .{}, &m, true);
    try ssa.validateModule(a, &m);
    for ([_]u32{ copy, caller }, [_]usize{ 1, 0 }) |id, calls| {
        const ops = m.functions.items[id].insts.items(.op);
        try t.expectEqual(calls, std.mem.countScalar(ssa.Op, ops, .call_indirect));
        try t.expectEqual(0, std.mem.countScalar(ssa.Op, ops, .call));
    }
}

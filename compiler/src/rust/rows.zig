//! Writes the instances of a file of `kept.zig` on all threads. The bytes are those that one thread would write: each
//! thread first finds what its instances name, then all of it gets numbers in the order of the instances, and with
//! these the threads write.
const std = @import("std");
const portable = @import("types/portable.zig");
const record = @import("mono/record.zig");
const kept = @import("kept.zig");
const codes = @import("codes.zig");
const no_row = @import("last.zig").no_row;
const Kept = kept.Kept;
const Used = Kept.Used;
const Wanted = kept.Wanted;
const Written = kept.Written;
const A = std.mem.Allocator;
const Sink = @import("../fast/sink.zig").Sink;
const Arena = std.heap.ArenaAllocator;
const Bytes = portable.Writer.Bytes;
const Error = portable.Writer.Error;

/// How many instances a thread takes at once.
pub const at_once = 2048;

pub const Rows = struct {
    k: *Kept,
    list: []const *const Used,
    /// By instance. The first pass clears those that no file can have.
    keep: []bool,
    /// By instance, where it goes: its number among the rows, or `no_row`.
    places: []const u32 = &.{},
    /// Has a number for all that the instances name.
    all: portable.Writer,
    /// By instance, where its code is. The walk has put some there, and the others come behind these.
    extents: []codes.Extent,
    /// Room for the code of all.
    code: u64,
    parts: []Part,
    /// The parts that are written now start with this one.
    now: usize = 0,
    to: Sink = undefined,
    /// Where the code and the bodies start in the file.
    bases: [2]u64 = @splat(0),
    failed: std.atomic.Value(u16) = .init(0),

    const Part = struct {
        /// First of what its instances name, then of what is written.
        arena: Arena,
        w: portable.Writer = undefined,
        rows: []const portable.Row = &.{},
        bodies: []const u8 = &.{},
        /// What it writes of the code, and where that goes.
        code: codes.Bytes = &.{},
        code_at: u64 = 0,
        /// Of its rows, among all, and of its bodies.
        first: usize = 0,
        at: u64 = 0,
    };

    /// `a` can be used by many threads.
    pub fn init(k: *Kept, a: A, list: []const *const Used, keep: []bool) !Rows {
        const parts = try a.alloc(Part, std.math.divCeil(usize, list.len, k.at_once) catch unreachable);
        for (parts) |*p| p.* = .{ .arena = .init(k.backing) };
        var r: Rows = .{
            .k = k,
            .list = list,
            .keep = keep,
            .all = k.writer(a),
            .parts = parts,
            .extents = try a.alloc(codes.Extent, list.len),
            .code = k.wrote,
        };
        defer for (parts) |*p| {
            _ = p.arena.reset(.free_all);
        };
        k.team.few(parts.len, &r, find);
        try r.sound();
        for (parts) |*p| try r.all.take(&p.w);
        r.code = codes.place(r.extents, k.wrote);
        return r;
    }

    /// Writes the code of those that `places` names from `code` on, and their bodies from `base` on. Their rows are in
    /// `all`. Only the parts that threads work on are in memory.
    pub fn write(r: *Rows, places: []const u32, to: Sink, code: u64, base: u64) !void {
        r.places, r.to, r.bases = .{ places, to, .{ code, base } };
        // The graph can lack some that had room.
        for (r.extents, places) |*x, row| {
            if (row == no_row) x.len = 0;
        }
        _ = codes.place(r.extents, r.k.wrote);
        for (r.extents, r.list) |*x, from| {
            if (from.place) |at| x.* = at;
        }
        defer for (r.parts) |*p| p.arena.deinit();
        while (r.now < r.parts.len) {
            const some = r.parts[r.now..][0..@min(2 * r.k.team.size(), r.parts.len - r.now)];
            r.k.team.few(some.len, r, put);
            try r.sound();
            for (some) |*p| {
                p.first, p.at = .{ r.all.rows.items.len, r.all.apart };
                try r.all.join(p.rows, p.bodies.len);
            }
            r.k.team.few(some.len, r, settle);
            r.now += some.len;
        }
    }

    fn sound(r: *const Rows) Error!void {
        const n = r.failed.load(.monotonic);
        if (n != 0) return @errorCast(@errorFromInt(n));
    }

    fn part(r: *const Rows, i: usize) struct { usize, usize } {
        const at = i * r.k.at_once;
        return .{ at, @min(r.list.len, at + r.k.at_once) };
    }

    fn find(r: *Rows, _: usize, i: usize) void {
        r.findPart(i) catch |err| r.failed.store(@intFromError(err), .monotonic);
    }

    fn findPart(r: *Rows, i: usize) Error!void {
        const p = &r.parts[i];
        p.w = r.k.writer(p.arena.allocator());
        var scratch: Arena = .init(r.k.backing);
        defer scratch.deinit();
        var nodes: Kept.Nodes = .{ .arena = .init(r.k.backing) };
        defer nodes.arena.deinit();
        const first, const end = r.part(i);
        for (r.list[first..end], r.keep[first..end], r.extents[first..end]) |x, *yes, *extent| {
            _ = scratch.reset(.retain_capacity);
            const row = try rowOf(r.k, &nodes, scratch.allocator(), x);
            if (row) |*it| {
                var b = p.w.bytes(scratch.allocator());
                try it.put(&b);
            }
            yes.* = row != null and p.w.failed == null;
            const here = yes.* and x.place == null;
            extent.* = .{ .at = 0, .len = if (here) try codes.length(&x.record.result.code.?.function) else 0 };
            // It names an item that the compiler made up for this run.
            if (p.w.failed) |err| if (err == error.OutOfMemory) return err;
            p.w.failed = null;
        }
    }

    fn put(r: *Rows, _: usize, i: usize) void {
        r.putPart(r.now + i) catch |err| r.failed.store(@intFromError(err), .monotonic);
    }

    fn putPart(r: *Rows, i: usize) Error!void {
        const p = &r.parts[i];
        var w = r.k.writer(p.arena.allocator());
        w.given = &r.all;
        var scratch: Arena = .init(r.k.backing);
        defer scratch.deinit();
        var nodes: Kept.Nodes = .{ .arena = .init(r.k.backing) };
        defer nodes.arena.deinit();
        const first, const end = r.part(i);
        var from: ?u64 = null;
        var after: u64 = 0;
        for (r.list[first..end], r.extents[first..end]) |x, at| {
            if (x.place != null or at.len == 0) continue;
            if (from == null) from = at.at;
            after = at.end();
        }
        p.code_at = from orelse 0;
        p.code = try p.arena.allocator().alignedAlloc(u8, codes.aligned, @intCast(after - p.code_at));
        for (r.list[first..end], r.places[first..end], r.extents[first..end]) |x, to, *at| {
            if (to != no_row) {
                _ = scratch.reset(.retain_capacity);
                var b = w.bytes(scratch.allocator());
                try (try rowOf(r.k, &nodes, scratch.allocator(), x)).?.put(&b);
                try w.row(to, .instance, &.{ "", b.bytes.items });
                if (x.place == null) codes.put(p.code, p.code_at, x, at);
            }
        }
        p.rows, p.bodies = .{ w.rows.items, w.bodies.items };
    }

    fn settle(r: *Rows, _: usize, i: usize) void {
        const p = &r.parts[r.now + i];
        portable.Writer.settle(r.all.rows.items[p.first..][0..p.rows.len], p.bodies);
        r.to.write(r.bases[0] + p.code_at, p.code);
        r.to.write(r.bases[1] + p.at, p.bodies);
        p.rows, p.bodies, p.code = .{ &.{}, &.{}, &.{} };
        _ = p.arena.reset(.free_all);
    }
};

/// Null where no file can have it.
fn rowOf(k: *const Kept, nodes: *Kept.Nodes, a: A, x: *const Used) A.Error!?Written {
    const code = &x.record.result.code.?;
    const f = &code.function;
    if (f.machine != null) return null;
    const needs = try a.alloc(Wanted, x.record.needs.len);
    for (x.record.needs, needs) |from, *to| to.* = switch (from) {
        .site => |s| if (s.site.crate < k.reuse.facts.crates)
            .{ .site = .{ .site = s.site, .called = s.called } }
        else blk: {
            const item = k.reuse.facts.home(k.db.types.get(x.key).fn_def.def);
            break :blk .{ .own_site = .{
                .item = item,
                .node = try k.nodeOf(nodes, item, s.site) orelse return null,
                .called = s.called,
            } };
        },
        else => try Kept.wanted(from) orelse return null,
    };
    return .{
        .key = x.key,
        .of = .{
            .name = f.name,
            .summary = k.summaries.get(x.key).?,
            .needs = needs,
            .deepest = x.record.deepest,
            .sites = code.sites,
            .data = code.data,
            .calls = code.calls,
            .pure = code.pure,
            .passes = code.passes,
            .ways = code.ways,
            .effects = code.effects,
            .made = code.made,
        },
    };
}

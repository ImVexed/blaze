//! Two orders for the parts of a program. A build from nothing numbers functions, imports and thread-locals and lays
//! out constants and globals in the order in which it meets them, so one new call can move all that follows. What is
//! kept between builds has lasting numbers and places instead: the first build gives them, and what is new later comes
//! at the end.
const std = @import("std");
const A = std.mem.Allocator;

/// By lasting number or place, that in the module of this build, or `gone`.
pub const Numbers = struct {
    functions: []const u32,
    /// Of `extern_syms`.
    symbols: []const u32,
    threads: []const u32,
    rodata: Area,
    globals: Area,

    pub const gone = std.math.maxInt(u32);
};

/// Where the bytes of a segment are now. What moved together is one run.
pub const Area = struct {
    /// By `from`. The first one begins at zero.
    runs: []const Run = &.{},

    /// `end` is that of its last piece, which bytes that no piece has can follow.
    pub const Run = struct { from: u32, end: u32, to: u32 };

    /// Where the piece that begins at `at`, or that has it, lies now. Null if it is gone.
    pub fn within(x: Area, at: u32) ?u32 {
        return x.in(x.find(at) orelse return null, at);
    }

    /// The same for an address that can also be the end of a piece. Null too where the two do not lie together any
    /// more.
    pub fn any(x: Area, at: u32) ?u32 {
        const i = x.find(at) orelse return null;
        const to = x.in(i, at);
        if (i == 0 or x.runs[i].from != at or x.runs[i - 1].end != at) return to;
        return if (x.in(i - 1, at) == to) to else null;
    }

    pub fn find(x: Area, at: u32) ?usize {
        const n = std.sort.partitionPoint(Run, x.runs, at, struct {
            fn before(to: u32, r: Run) bool {
                return r.from <= to;
            }
        }.before);
        return if (n == 0) null else n - 1;
    }

    fn in(x: Area, i: usize, at: u32) ?u32 {
        const r = x.runs[i];
        return if (r.to == Numbers.gone) null else r.to + (at - r.from);
    }

    /// From where the bytes are now to where they were.
    fn back(x: Area, a: A) A.Error!Area {
        var runs: std.ArrayList(Run) = try .initCapacity(a, x.runs.len);
        for (x.runs) |r| {
            if (r.to != Numbers.gone and r.end != r.from) {
                runs.appendAssumeCapacity(.{ .from = r.to, .end = r.to + (r.end - r.from), .to = r.from });
            }
        }
        std.mem.sortUnstable(Run, runs.items, {}, struct {
            fn less(_: void, r: Run, s: Run) bool {
                return r.from < s.from;
            }
        }.less);
        return .{ .runs = runs.items };
    }
};

/// Both ways for one module.
pub const Both = struct {
    now: *const Numbers,
    /// By number or place in the module, the lasting one. `gone` or null for one that has none.
    lasting: Numbers,

    pub fn init(a: A, now: *const Numbers, functions: usize, symbols: usize, threads: usize) A.Error!Both {
        return .{ .now = now, .lasting = .{
            .functions = try reverse(a, now.functions, functions),
            .symbols = try reverse(a, now.symbols, symbols),
            .threads = try reverse(a, now.threads, threads),
            .rodata = try now.rodata.back(a),
            .globals = try now.globals.back(a),
        } };
    }

    fn reverse(a: A, numbers: []const u32, count: usize) A.Error![]const u32 {
        const out = try a.alloc(u32, count);
        @memset(out, Numbers.gone);
        for (numbers, 0..) |to, i| {
            if (to != Numbers.gone) {
                out[to] = @intCast(i);
            }
        }
        return out;
    }
};

test "ssa places have a way back where a piece is" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const gone = Numbers.gone;
    const now: Numbers = .{
        .functions = &.{ 2, gone, 0, 1 },
        .symbols = &.{},
        .threads = &.{ 1, 0 },
        .rodata = .{ .runs = &.{
            .{ .from = 0, .end = 8, .to = 0 },      .{ .from = 8, .end = 20, .to = 40 },
            .{ .from = 24, .end = 32, .to = gone }, .{ .from = 32, .end = 40, .to = 8 },
        } },
        .globals = .{},
    };
    const both: Both = try .init(arena.allocator(), &now, 4, 0, 2);
    try t.expectEqualSlices(u32, &.{ 2, 3, 0, gone }, both.lasting.functions);
    try t.expectEqualSlices(u32, &.{ 1, 0 }, both.lasting.threads);
    for ([_]u32{ 0, 7, 8, 19, 32, 39 }) |at| {
        try t.expectEqual(at, both.lasting.rodata.within(now.rodata.within(at).?).?);
    }
    try t.expectEqual(null, now.rodata.within(25));
    // The end of a piece is that of the next one only if both still lie together.
    try t.expectEqual(null, now.rodata.any(8));
    try t.expectEqual(48, now.rodata.any(16).?);
    try t.expectEqual(null, now.globals.within(0));
}

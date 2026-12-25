//! A file that many threads write at once, each at its own place, so that nobody needs all of it in memory.
const std = @import("std");
const Team = @import("team.zig").Team;

pub const Sink = struct {
    of: *anyopaque,
    /// Its owner knows whether it failed, and asks once at the end. Where nobody writes there are zeros.
    put: *const fn (*anyopaque, at: u64, bytes: []const u8) void,

    const piece = 4 << 20;

    pub fn write(s: Sink, at: u64, bytes: []const u8) void {
        if (bytes.len != 0) s.put(s.of, at, bytes);
    }

    /// The same on all threads.
    pub fn spread(s: Sink, team: Team, at: u64, bytes: []const u8) void {
        const Work = struct {
            sink: Sink,
            at: u64,
            bytes: []const u8,

            fn one(w: *const @This(), _: usize, i: usize) void {
                const rest = w.bytes[i * piece ..];
                w.sink.write(w.at + i * piece, rest[0..@min(piece, rest.len)]);
            }
        };
        const work: Work = .{ .sink = s, .at = at, .bytes = bytes };
        team.few(std.math.divCeil(usize, bytes.len, piece) catch unreachable, &work, Work.one);
    }
};

/// One in memory.
pub const Memory = struct {
    a: std.mem.Allocator,
    lock: @import("sync.zig").Lock = .{},
    bytes: std.ArrayList(u8) = .empty,
    failed: bool = false,

    pub fn sink(m: *Memory) Sink {
        return .{ .of = m, .put = put };
    }

    fn put(context: *anyopaque, at: u64, bytes: []const u8) void {
        const m: *Memory = @ptrCast(@alignCast(context));
        m.lock.lock();
        defer m.lock.unlock();
        const end: usize = @intCast(at + bytes.len);
        if (end > m.bytes.items.len) m.bytes.appendNTimes(m.a, 0, end - m.bytes.items.len) catch {
            m.failed = true;
            return;
        };
        @memcpy(m.bytes.items[@intCast(at)..end], bytes);
    }
};

test "fast.sink pieces that many threads write lie where they belong" {
    const t = std.testing;
    const pool = try @import("work_pool.zig").WorkPool.init(t.allocator, t.io, 4);
    defer pool.deinit();
    const bytes = try t.allocator.alloc(u8, 2 * Sink.piece + 5);
    defer t.allocator.free(bytes);
    for (bytes, 0..) |*x, i| x.* = @truncate(i *% 31 +% i / 256);
    for ([_]usize{ 0, 1, Sink.piece, bytes.len }) |n| {
        var m: Memory = .{ .a = t.allocator };
        defer m.bytes.deinit(t.allocator);
        m.sink().spread(.{ .pool = pool }, 3, bytes[0..n]);
        try t.expect(!m.failed);
        try t.expectEqual(if (n == 0) 0 else 3 + n, m.bytes.items.len);
        if (n == 0) continue;
        try t.expectEqualSlices(u8, &.{ 0, 0, 0 }, m.bytes.items[0..3]);
        try t.expectEqualSlices(u8, bytes[0..n], m.bytes.items[3..]);
    }
}

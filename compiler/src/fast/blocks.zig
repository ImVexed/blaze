//! A sum that says whether a file is whole. Many threads can take it at once, for it is that of the sums of blocks.
const std = @import("std");
const Team = @import("team.zig").Team;
/// XxHash3 of the standard library takes twenty times as long.
const Hash = std.hash.Wyhash;

const most = 1024;
const least = 1 << 20;

pub fn sum(team: Team, bytes: []const u8) u64 {
    const Work = struct {
        bytes: []const u8,
        size: usize,
        sums: [most]u64 = undefined,

        fn one(w: *@This(), _: usize, i: usize) void {
            const rest = w.bytes[i * w.size ..];
            w.sums[i] = Hash.hash(i, rest[0..@min(w.size, rest.len)]);
        }
    };
    var work: Work = .{
        .bytes = bytes,
        .size = @max(least, std.math.divCeil(usize, bytes.len, most) catch unreachable),
    };
    const n = std.math.divCeil(usize, bytes.len, work.size) catch unreachable;
    if (n <= 1) work.one(0, 0) else team.few(n, &work, Work.one);
    return Hash.hash(bytes.len, std.mem.sliceAsBytes(work.sums[0..@max(1, n)]));
}

test "fast.blocks the sum is the same for one thread and for many, and says where a byte differs" {
    const t = std.testing;
    const pool = try @import("work_pool.zig").WorkPool.init(t.allocator, t.io, 4);
    defer pool.deinit();
    const bytes = try t.allocator.alloc(u8, 3 * least + 5);
    defer t.allocator.free(bytes);
    for (bytes, 0..) |*x, i| x.* = @truncate(i *% 31);
    for ([_]usize{ 0, 1, least, least + 1, bytes.len }) |n| {
        try t.expectEqual(sum(.{}, bytes[0..n]), sum(.{ .pool = pool }, bytes[0..n]));
    }
    const before = sum(.{}, bytes);
    for ([_]usize{ 0, least, bytes.len - 1 }) |at| {
        bytes[at] ^= 1;
        try t.expect(sum(.{ .pool = pool }, bytes) != before);
        bytes[at] ^= 1;
    }
    try t.expect(sum(.{}, bytes[0 .. bytes.len - 1]) != before);
}

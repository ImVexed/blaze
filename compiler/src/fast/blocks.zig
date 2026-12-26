//! A sum that says whether a file is whole. Many threads can take it at once, for it is that of the sums of blocks.
const std = @import("std");
const Team = @import("team.zig").Team;
/// XxHash3 of the standard library takes twenty times as long.
const Hash = std.hash.Wyhash;
const math = std.math;
const mem = std.mem;

const most = 1024;
const least = 1 << 20;

const Sink = @import("sink.zig").Sink;
const Strong = std.crypto.hash.sha2.Sha256;
const Hashes = struct { sum: u64, digest: [32]u8 };

pub fn sum(team: Team, bytes: []const u8) u64 {
    return process(true, false, team, bytes, null, 0).sum;
}

/// The same for whoever must not be fooled: the SHA-256 of those of the blocks.
pub fn digest(team: Team, bytes: []const u8) [32]u8 {
    return process(false, true, team, bytes, null, 0).digest;
}

/// Hash and write each block on the same thread while its bytes are hot.
pub fn write(team: Team, bytes: []const u8, to: Sink, at: u64) Hashes {
    return process(true, true, team, bytes, to, at);
}

fn process(comptime quick: bool, comptime strong: bool, team: Team, bytes: []const u8, to: ?Sink, at: u64) Hashes {
    const Work = struct {
        bytes: []const u8,
        size: usize,
        sink: ?Sink,
        start: u64,
        sums: if (quick) [most]u64 else void = undefined,
        digests: if (strong) [most][32]u8 else void = undefined,

        fn one(w: *@This(), _: usize, i: usize) void {
            const offset = i * w.size;
            const rest = w.bytes[offset..];
            const block = rest[0..@min(w.size, rest.len)];
            if (quick) w.sums[i] = Hash.hash(i, block);
            if (strong) Strong.hash(block, &w.digests[i], .{});
            if (quick and strong) w.sink.?.write(w.start + offset, block);
        }
    };
    var work: Work = .{
        .bytes = bytes,
        .size = @max(least, math.divCeil(usize, bytes.len, most) catch unreachable),
        .sink = to,
        .start = at,
    };
    const n = @max(1, math.divCeil(usize, bytes.len, work.size) catch unreachable);
    if (n == 1) work.one(0, 0) else team.few(n, &work, Work.one);
    var out: Hashes = undefined;
    if (quick) out.sum = Hash.hash(bytes.len, mem.sliceAsBytes(work.sums[0..n]));
    if (strong) {
        var h = Strong.init(.{});
        h.update(mem.asBytes(&@as(u64, bytes.len)));
        h.update(mem.sliceAsBytes(work.digests[0..n]));
        out.digest = h.finalResult();
    }
    return out;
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
        try t.expectEqual(digest(.{}, bytes[0..n]), digest(.{ .pool = pool }, bytes[0..n]));
    }
    const before = sum(.{}, bytes);
    const strong = digest(.{}, bytes);
    for ([_]usize{ 0, least, bytes.len - 1 }) |at| {
        bytes[at] ^= 1;
        try t.expect(sum(.{ .pool = pool }, bytes) != before);
        try t.expect(!mem.eql(u8, &strong, &digest(.{ .pool = pool }, bytes)));
        bytes[at] ^= 1;
    }
    try t.expect(sum(.{}, bytes[0 .. bytes.len - 1]) != before);
}

//! What the tests of a program reach (`mono/footprint/walk.zig`), in a file beside it, `NAME.reach`. A build describes
//! the tests that its filter selects. Another filter for the same program asks this file, so nobody builds the program
//! again. Losing the file costs that build.
const std = @import("std");
const footprint = @import("../rust/mono/footprint.zig");
const dense = @import("../store/dense.zig");
const publication = @import("../store/publication.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Graph = footprint.Graph;
const Blake3 = std.crypto.hash.Blake3;
const mem = std.mem;
const Digest = [32]u8;

const lists = std.meta.fieldNames(Graph);
const alignment = 16;
const Head = extern struct {
    /// Of all that follows.
    sum: Digest,
    /// Of the program, and of the compiler that made both.
    key: Digest,
    /// How many each list of `Graph` has. They follow in its order, each aligned.
    counts: [lists.len]u64,
};
const start = mem.alignForward(usize, @sizeOf(Head), alignment);
const zeros: [alignment]u8 = @splat(0);

fn path(a: A, program: S) !S {
    return mem.concat(a, u8, &.{ program, ".reach" });
}

fn keyOf(io: Io, stamp: anytype) !Digest {
    var h: Blake3 = .init(.{});
    h.update("test graph 1");
    h.update(&try @import("../store/artifact_cache.zig").compilerId(io));
    h.update(dense.one(&stamp));
    var key: Digest = undefined;
    h.final(&key);
    return key;
}

/// `stamp` names the file `program` as it is now.
pub fn save(a: A, io: Io, program: S, stamp: anytype, g: *const Graph) !void {
    var head: Head = .{ .sum = undefined, .key = try keyOf(io, stamp), .counts = undefined };
    var parts: [1 + 2 * lists.len]S = undefined;
    inline for (lists, 0..) |name, i| {
        const list = @field(g, name);
        head.counts[i] = list.len;
        parts[1 + 2 * i] = dense.bytes(list);
        parts[2 + 2 * i] = zeros[0 .. mem.alignForward(usize, parts[1 + 2 * i].len, alignment) - parts[1 + 2 * i].len];
    }
    var front: [start]u8 = @splat(0);
    front[0..@sizeOf(Head)].* = mem.toBytes(head);
    parts[0] = &front;
    var h: Blake3 = .init(.{});
    h.update(front[@sizeOf(Digest)..]);
    for (parts[1..]) |part| h.update(part);
    h.final(front[0..@sizeOf(Digest)]);
    const file = try path(a, program);
    if (try has(io, file, &front)) return;
    try publication.write(io, Io.Dir.cwd(), file, &parts, .{ .kind = .data });
}

/// Whether the file says the same already.
fn has(io: Io, file: S, front: *const [start]u8) !bool {
    var old: [start]u8 = undefined;
    const f = Io.Dir.cwd().openFile(io, file, .{}) catch |err| return if (err == error.Canceled) err else false;
    defer f.close(io);
    const n = f.readPositionalAll(io, &old, 0) catch |err| return if (err == error.Canceled) err else false;
    return n == old.len and mem.eql(u8, &old, front);
}

/// The graph of `program`, or null where nobody left one that fits it.
pub fn load(a: A, io: Io, program: S, stamp: anytype) !?Graph {
    const bytes = try publication.read(io, Io.Dir.cwd(), try path(a, program), a, .@"16") orelse return null;
    if (bytes.len < start) return null;
    const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
    if (!mem.eql(u8, &head.key, &try keyOf(io, stamp))) return null;
    var sum: Digest = undefined;
    Blake3.hash(bytes[@sizeOf(Digest)..], &sum, .{});
    if (!mem.eql(u8, &head.sum, &sum)) return null;
    var g: Graph = undefined;
    var at: usize = start;
    inline for (lists, head.counts) |name, count| {
        const T = std.meta.Elem(@FieldType(Graph, name));
        const len = std.math.mul(
            usize,
            std.math.cast(usize, count) orelse return error.CorruptTestGraph,
            @sizeOf(T),
        ) catch return error.CorruptTestGraph;
        if (len > bytes.len - at) return error.CorruptTestGraph;
        @field(g, name) = @alignCast(mem.bytesAsSlice(T, bytes[at..][0..len]));
        at += mem.alignForward(usize, len, alignment);
        if (at > bytes.len) return error.CorruptTestGraph;
    }
    if (at != bytes.len) return error.CorruptTestGraph;
    return g;
}

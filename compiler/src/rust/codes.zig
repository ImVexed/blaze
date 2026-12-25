//! The code of the instances in a file of `kept.zig`: one body after the other, by `columns`, and where each is.
//!
//! A build that makes nearly all of them would hold the code of the whole program in memory until its file is written.
//! It puts the code of each wave of its walk into that file instead, and uses it there.
const std = @import("std");
const columns = @import("../ir/ssa/mod.zig").columns;
const ssa = @import("../ir/ssa/mod.zig");
const record = @import("mono/record.zig");
const portable = @import("types/portable.zig");
const Kept = @import("kept.zig").Kept;
const Sink = @import("../fast/sink.zig").Sink;
const Used = Kept.Used;
const A = std.mem.Allocator;
const mem = std.mem;

pub const Bytes = []align(columns.alignment) u8;
pub const aligned: mem.Alignment = .fromByteUnits(columns.alignment);

/// Where one body is. The code before the first one starts at a multiple of 16.
pub const Extent = extern struct {
    at: u64,
    sum: u64 = 0,
    len: u32,
    pad: u32 = 0,

    pub fn end(x: Extent) u64 {
        return mem.alignForward(u64, x.at + x.len, columns.alignment);
    }
};

/// What a file has, by row.
pub const Codes = struct {
    bytes: []align(16) u8 = &.{},
    list: []const Extent = &.{},

    /// Without its name. Null where the file has none or a damaged one. The bytes are the function's: each row has one
    /// reader that writes.
    pub fn function(c: *const Codes, row: usize) ?ssa.Function {
        if (row >= c.list.len) return null;
        const x = c.list[row];
        if (x.at > c.bytes.len or x.len > c.bytes.len - x.at or !mem.isAligned(@intCast(x.at), columns.alignment)) {
            return null;
        }
        const bytes: Bytes = @alignCast(c.bytes[@intCast(x.at)..][0..x.len]);
        if (portable.Sum.hash(x.at, bytes) != x.sum) return null;
        return columns.over(bytes);
    }
};

/// Room for `f`.
pub fn length(f: *const ssa.Function) error{GapBodySize}!u32 {
    return std.math.cast(u32, columns.size(f)) orelse error.GapBodySize;
}

/// Gives those of `list` with a length places behind each other from `at` on. What follows them.
pub fn place(list: []Extent, at: u64) u64 {
    var next = at;
    for (list) |*x| {
        if (x.len == 0) continue;
        x.at = next;
        next = x.end();
    }
    return next;
}

/// The code of `x` with its numbers in the program. `out` starts at `from` in the file's code.
pub fn put(out: Bytes, from: u64, x: *const Used, to: *Extent) void {
    const bytes: Bytes = @alignCast(out[@intCast(to.at - from)..][0..to.len]);
    const code = &x.record.result.code.?;
    columns.put(bytes, &code.function);
    if (x.numbers.len != 0) {
        var own = columns.over(bytes).?;
        _ = record.number(&own, code.sites, x.numbers);
    }
    @memset(out[@intCast(to.at + to.len - from)..@intCast(to.end() - from)], 0);
    to.sum = portable.Sum.hash(to.at, bytes);
}

/// The bytes from the first of `list` with a length to the end of the last.
pub fn span(list: []const Extent) struct { u64, usize } {
    const first = for (list) |x| {
        if (x.len != 0) break x.at;
    } else return .{ 0, 0 };
    var end = first;
    for (list) |x| {
        if (x.len != 0) end = x.end();
    }
    return .{ first, @intCast(end - first) };
}

/// The file that `Kept.save` writes, before it does.
pub const Early = struct {
    of: *anyopaque,
    /// Null where there can be none.
    open: *const fn (*anyopaque) ?Sink,
    /// What the file has at `at` as memory of this process. Null if something could not be written.
    map: *const fn (*anyopaque, at: u64, len: usize) ?Bytes,
};

/// What the walk did since the last wave.
pub const Wave = struct {
    k: *Kept,
    list: []Used,
    extents: []Extent,
    sink: Sink,
    /// Where the code starts in the file.
    base: u64,
    mapped: Bytes = &.{},
    first: u64 = 0,
    failed: std.atomic.Value(u16) = .init(0),

    const Error = A.Error || error{GapBodySize};

    /// Puts the code of `list` behind the first `at` bytes of code, and gives what follows it. Null where it stays in
    /// memory.
    pub fn write(k: *Kept, scratch: A, list: []Used, early: *const Early, base: u64, at: u64) Error!?u64 {
        const sink = early.open(early.of) orelse return null;
        const extents = try scratch.alloc(Extent, list.len);
        var w: Wave = .{ .k = k, .list = list, .extents = extents, .sink = sink, .base = base };
        const parts = std.math.divCeil(usize, list.len, k.at_once) catch unreachable;
        k.team.few(parts, &w, measure);
        try w.sound();
        const end = place(extents, at);
        k.team.few(parts, &w, putPart);
        try w.sound();
        w.first, const len = span(extents);
        if (len == 0) return end;
        w.mapped = early.map(early.of, base + w.first, len) orelse return null;
        k.team.few(parts, &w, take);
        return end;
    }

    fn sound(w: *const Wave) Error!void {
        const n = w.failed.load(.monotonic);
        if (n != 0) return @errorCast(@errorFromInt(n));
    }

    fn part(w: *const Wave, i: usize) struct { []Used, []Extent } {
        const at = i * w.k.at_once;
        const end = @min(w.list.len, at + w.k.at_once);
        return .{ w.list[at..end], w.extents[at..end] };
    }

    fn measure(w: *Wave, _: usize, i: usize) void {
        const list, const extents = w.part(i);
        for (list, extents) |*x, *to| {
            const len = if (w.k.owns(x)) length(&x.record.result.code.?.function) else 0;
            to.* = .{ .at = 0, .len = len catch |err| return w.failed.store(@intFromError(err), .monotonic) };
        }
    }

    fn putPart(w: *Wave, _: usize, i: usize) void {
        const list, const extents = w.part(i);
        const from, const len = span(extents);
        const a = w.k.backing;
        const out = a.alignedAlloc(u8, aligned, len) catch |err|
            return w.failed.store(@intFromError(err), .monotonic);
        defer a.free(out);
        for (list, extents) |*x, *to| if (to.len != 0) put(out, from, x, to);
        w.sink.write(w.base + from, out);
    }

    fn take(w: *Wave, _: usize, i: usize) void {
        const list, const extents = w.part(i);
        for (list, extents) |*x, at| {
            if (at.len == 0) continue;
            x.place = at;
            // The record is of this build, and nobody reads it while the queue waits.
            const f = &@constCast(x.record).result.code.?.function;
            const name = f.name;
            f.* = columns.over(@alignCast(w.mapped[@intCast(at.at - w.first)..][0..at.len])).?;
            f.name = name;
        }
    }
};

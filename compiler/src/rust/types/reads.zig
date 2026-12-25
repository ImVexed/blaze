//! What each answer about a program's own crates was made from, while one lane makes it. `reuse.zig` keeps this for the
//! next check, which then does again only what reads something that changed.
//!
//! An answer that a cache gives is a read of all that it was made from, by a reference to it. A question that finds
//! nothing is a read too: of the bucket or the scope that has nothing. What the crates below say is never recorded,
//! because a check on others starts from nothing.
const std = @import("std");
const A = std.mem.Allocator;
const Def = @import("../ids.zig").Def;
const IdMap = @import("../map.zig").Map;
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;

pub const Kind = enum(u2) {
    /// Of this lane: what one answer in a cache was made from.
    node,
    /// An answer of `cache.zig`, by its place in the table.
    step,
    /// One `Part` of a definition's source, by `Reads.fact`.
    fact,
    /// Of this lane: a key of the impl index.
    bucket,
};
pub const Ref = packed struct(u32) {
    index: u30,
    kind: Kind,

    pub const none: Ref = .{ .index = std.math.maxInt(u30), .kind = .node };
    /// Something was refused on the way, so whoever read it is asked again each time.
    pub const faulty: Ref = .{ .index = 0, .kind = .fact };
};
/// What can change in a definition without the rest: its declaration, what follows `=` or stands in its braces, which
/// definitions lie in it, and the traits that are in scope in a module.
pub const Part = enum(u2) { shell, body, children, scope };

/// Every use of a database crate names its dependency. Zig fields are public, so even the
/// backing slice names the only context where arbitrary reads are free (setup, replay and tests).
pub fn Crates(comptime Names: type) type {
    return struct {
        const Self = @This();
        const defs = @import("../names/defs.zig");
        pub const Crate = Names;
        unkept: []const *const Names,

        pub inline fn fact(c: Self, q: anytype, d: Def, part: Part) *const Names {
            q.read(d, part);
            return c.unkept[d.crate];
        }

        /// Reuse.world covers `options`, loaded crates, root attributes, name faults and language items. A body-only
        /// splice cannot change these. What only the expansion of a crate reads is in no key.
        pub inline fn inReuseKey(c: Self) []const *const Names {
            return c.unkept;
        }

        pub inline fn forReport(c: Self, i: usize) *const Names {
            return c.unkept[i];
        }

        /// Facts names a definition by its parent, kind and name. Never expose other columns here.
        pub inline fn identity(
            c: Self,
            d: Def,
            comptime field: enum { parent, kind, name },
        ) @FieldType(defs.Row, @tagName(field)) {
            return c.unkept[d.crate].column(d, @field(std.meta.FieldEnum(defs.Row), @tagName(field)));
        }

        /// What lies in `d`, to count those of one kind and name before another. That is part of what `Facts` calls it,
        /// but for an impl: who counts impls has read `.children`.
        pub inline fn numbered(c: Self, d: Def) []const Def {
            return c.unkept[d.crate].children(d);
        }

        /// The caller has asked for a bucket containing both impls, in source order.
        pub inline fn bucketOrder(c: Self, d: Def, other: Def) bool {
            return c.unkept[d.crate].follows(d, other);
        }

        pub inline fn traitsInScope(c: Self, q: anytype, p: defs.Place) []const Def {
            const home = c.unkept[@backingInt(q.current)];
            if (comptime @hasDecl(Names, "scopeAt")) {
                const module = home.scopeAt(p) orelse return &.{};
                q.read(module, .scope);
            }
            return home.traitsInScope(p);
        }
    };
}

/// Owner, kind, payload and name, as the impl index spells its keys.
pub const Bucket = [4]u32;
/// What `check.zig` asks about one definition.
pub const Ask = enum(u2) { answer, rule, body };
/// A question that found nothing wrong.
pub const Unit = struct { position: u32, ask: Ask, from: Ref };
pub const Step = struct { slot: u32, from: Ref };
/// Some of `edges`. Where a node reads what one other thing says, `start` is that instead: see `Reads.close`.
pub const Range = struct {
    start: u32 = 0,
    len: u32 = 0,

    const same = std.math.maxInt(u32);

    fn as(r: Range) ?Ref {
        return if (r.len == same) @bitCast(r.start) else null;
    }
};

pub const Reads = struct {
    a: A,
    /// Where the definitions of each crate start, and how many lie below the program's own.
    offsets: []const usize,
    below: usize,
    /// Topics of a definition: those of `cache.zig`, then the type that a use gives a constant argument.
    width: usize,

    nodes: ArrayList(Range) = .empty,
    edges: ArrayList(Ref) = .empty,
    steps: ArrayList(Step) = .empty,
    units: ArrayList(Unit) = .empty,
    buckets: std.array_hash_map.Auto(Bucket, void) = .empty,
    /// What was read for a node after its frame was closed.
    late: IdMap(Late, void) = .empty,
    /// The closed nodes, by what they read. A question that is asked again reads the same, and gets the same node.
    known: std.HashMapUnmanaged(u32, void, Known, std.hash_map.default_max_load_percentage) = .empty,

    open_frames: ArrayList(Frame) = .empty,
    /// Those inside the innermost of `open_frames` that found no memory. Then `broken` is set.
    lost_frames: u32 = 0,
    pending: ArrayList(Ref) = .empty,
    serial: u32 = 0,
    recent: [1 << recent_bits]u64 = @splat(0),
    /// Memory ran out or there is too much, so nothing of it may be kept.
    broken: bool = false,

    const recent_bits = 10;
    /// `grows`: its node gets more when it is closed, so nobody else may have it.
    const Frame = struct { start: u32, serial: u32, id: ?u30 = null, grows: bool = false };
    const Late = struct { node: u32, ref: Ref };
    const Known = struct {
        r: *const Reads,

        pub fn hash(c: Known, id: u32) u64 {
            return Listed.hash(.{ .r = c.r }, c.r.of(@intCast(id)));
        }

        pub fn eql(_: Known, x: u32, y: u32) bool {
            return x == y;
        }
    };
    const Listed = struct {
        r: *const Reads,

        pub fn hash(_: Listed, list: []const Ref) u64 {
            return std.hash.Wyhash.hash(0, mem.sliceAsBytes(list));
        }

        pub fn eql(c: Listed, list: []const Ref, id: u32) bool {
            return mem.eql(u32, @ptrCast(list), @ptrCast(c.r.of(@intCast(id))));
        }
    };

    fn own(r: *const Reads, d: Def) ?usize {
        const at = r.offsets[d.crate] + d.index;
        return if (at < r.below) null else at - r.below;
    }

    /// What says the same, where that is known.
    pub fn plain(r: *const Reads, given: Ref) Ref {
        var ref = given;
        // A frame that read only what an outer one will have read is the same as that one, which can be the same as
        // another once it is closed.
        while (ref.kind == .node and ref != Ref.none) ref = r.nodes.items[ref.index].as() orelse break;
        return ref;
    }

    pub fn touch(r: *Reads, given: Ref) void {
        if (r.open_frames.items.len == 0) return;
        const ref = r.plain(given);
        if (ref == Ref.none) return;
        const frame = &r.open_frames.items[r.open_frames.items.len - 1];
        // An answer that this frame made and takes again.
        if (ref.kind == .node and frame.id == ref.index) return;
        const serial = frame.serial;
        const key = @as(u64, serial) << 32 | @as(u32, @bitCast(ref));
        const slot = &r.recent[(key *% 0x9e3779b97f4a7c15) >> (64 - recent_bits)];
        if (slot.* == key) return;
        slot.* = key;
        r.pending.append(r.a, ref) catch {
            r.broken = true;
        };
    }

    pub fn fact(r: *Reads, d: Def, part: Part) void {
        const at = r.own(d) orelse return;
        r.touch(.{ .kind = .fact, .index = @intCast(factAt(at, part)) });
    }

    /// Zero is `faulty`.
    pub fn factAt(position: usize, part: Part) usize {
        return 1 + position * std.enums.values(Part).len + @backingInt(part);
    }

    pub fn step(r: *Reads, d: Def, topic: usize) void {
        const at = r.own(d) orelse return;
        r.touch(.{ .kind = .step, .index = @intCast(at * r.width + topic) });
    }

    /// What the innermost open frame reads makes this answer of `d`, which is no question of its own.
    pub fn give(r: *Reads, d: Def, topic: usize) void {
        const at = r.own(d) orelse return;
        r.steps.append(r.a, .{ .slot = @intCast(at * r.width + topic), .from = r.here() }) catch {
            r.broken = true;
        };
    }

    pub fn bucket(r: *Reads, key: Bucket) void {
        const slot = r.buckets.getOrPut(r.a, key) catch {
            r.broken = true;
            return;
        };
        r.touch(.{ .kind = .bucket, .index = @intCast(slot.index) });
    }

    pub fn open(r: *Reads) void {
        r.serial +%= 1;
        // A number that comes again would hide reads.
        if (r.serial == 0) r.broken = true;
        // Each `close` takes the frame of its `open`.
        if (r.lost_frames == 0) {
            if (r.open_frames.append(r.a, .{ .start = @intCast(r.pending.items.len), .serial = r.serial })) {
                return;
            } else |_| {}
        }
        r.broken = true;
        r.lost_frames += 1;
    }

    /// What was read since `open`. The caller tells the frame around it, if that depends on it.
    pub fn close(r: *Reads) Ref {
        if (r.endLost()) return .faulty;
        const f = r.open_frames.pop().?;
        const list = r.pending.items[f.start..];
        defer r.pending.shrinkRetainingCapacity(f.start);
        if (!f.grows) {
            if (switch (list.len) {
                0 => Ref.none,
                1 => list[0],
                else => if (r.known.getKeyAdapted(list, Listed{ .r = r })) |id|
                    Ref{ .kind = .node, .index = @intCast(id) }
                else
                    null,
            }) |ref| {
                if (f.id) |id| r.nodes.items[id] = .{ .start = @bitCast(ref), .len = Range.same };
                return ref;
            }
        }
        const id = f.id orelse r.node() orelse return .faulty;
        r.nodes.items[id] = .{ .start = @intCast(r.edges.items.len), .len = @intCast(list.len) };
        const out: Ref = .{ .kind = .node, .index = id };
        r.edges.appendSlice(r.a, list) catch {
            r.nodes.items[id] = .{};
            r.broken = true;
            return out;
        };
        if (!f.grows) r.known.putContext(r.a, id, {}, .{ .r = r }) catch {
            r.broken = true;
        };
        return out;
    }

    /// The same for a frame whose reads count for nobody, because somebody else has them.
    pub fn drop(r: *Reads) void {
        if (r.lost_frames != 0 or r.open_frames.getLast().id != null) {
            _ = r.close();
        } else {
            r.pending.shrinkRetainingCapacity(r.open_frames.pop().?.start);
        }
    }

    pub const Depth = struct { open: usize, lost: u32 };

    pub fn depth(r: *const Reads) Depth {
        return .{ .open = r.open_frames.items.len, .lost = r.lost_frames };
    }

    /// Closes the frames that were opened since `was`, whose questions get no answer. What `here` gave of one is as
    /// good as refused.
    pub fn abandon(r: *Reads, was: Depth) void {
        r.lost_frames = was.lost;
        while (r.open_frames.items.len > was.open) {
            r.touch(.faulty);
            _ = r.close();
        }
    }

    fn endLost(r: *Reads) bool {
        if (r.lost_frames == 0) return false;
        r.lost_frames -= 1;
        return true;
    }

    fn node(r: *Reads) ?u30 {
        const id = std.math.cast(u30, r.nodes.items.len) orelse {
            r.broken = true;
            return null;
        };
        r.nodes.append(r.a, .{}) catch {
            r.broken = true;
            return null;
        };
        return id;
    }

    /// What the innermost open frame will have read when it closes, for an answer that is stored before that.
    pub fn here(r: *Reads) Ref {
        if (r.open_frames.items.len == 0 or r.lost_frames != 0) return .faulty;
        const f = &r.open_frames.items[r.open_frames.items.len - 1];
        if (f.id == null) f.id = r.node() orelse return .faulty;
        return .{ .kind = .node, .index = f.id.? };
    }

    /// The same where `also` adds to it.
    pub fn hereAndLater(r: *Reads) Ref {
        const out = r.here();
        if (out.kind == .node) r.open_frames.items[r.open_frames.items.len - 1].grows = true;
        return out;
    }

    /// Whoever read `node`, which `hereAndLater` gave, has read `ref` too, also if its frame is closed.
    pub fn also(r: *Reads, of_: Ref, ref: Ref) void {
        if (of_.kind != .node or ref == Ref.none or ref == of_) return;
        if (r.nodes.items[of_.index].as() != null) {
            std.debug.assert(!std.debug.runtime_safety);
            r.broken = true;
        }
        r.late.put(r.a, .{ .node = of_.index, .ref = ref }, {}) catch {
            r.broken = true;
        };
    }

    /// A question about `d` that found nothing wrong. One about a crate below is kept with that crate.
    pub fn unit(r: *Reads, d: Def, ask: Ask, from_: Ref) void {
        const at = r.own(d) orelse return;
        r.units.append(r.a, .{ .position = @intCast(at), .ask = ask, .from = from_ }) catch {
            r.broken = true;
        };
    }

    /// After the last question of the lane.
    pub fn finish(r: *Reads) void {
        std.debug.assert(r.open_frames.items.len == 0 and r.lost_frames == 0);
        r.join() catch {
            r.broken = true;
        };
    }

    fn join(r: *Reads) A.Error!void {
        const list = try r.a.alloc(Late, r.late.count());
        var it = r.late.keyIterator();
        for (list) |*x| x.* = it.next().?.*;
        mem.sort(Late, list, {}, struct {
            fn before(_: void, x: Late, y: Late) bool {
                return if (x.node != y.node) x.node < y.node else @as(u32, @bitCast(x.ref)) < @as(u32, @bitCast(y.ref));
            }
        }.before);
        var at: usize = 0;
        while (at < list.len) {
            const id = list[at].node;
            // What its frame read becomes a node of its own.
            const first = r.node() orelse return;
            r.nodes.items[first] = r.nodes.items[id];
            const start = r.edges.items.len;
            try r.edges.append(r.a, .{ .kind = .node, .index = first });
            while (at < list.len and list[at].node == id) : (at += 1) try r.edges.append(r.a, list[at].ref);
            r.nodes.items[id] = .{ .start = @intCast(start), .len = @intCast(r.edges.items.len - start) };
        }
    }

    pub fn of(r: *const Reads, id: u30) []const Ref {
        const n = &r.nodes.items[id];
        return if (n.as() != null) @ptrCast((&n.start)[0..1]) else r.edges.items[n.start..][0..n.len];
    }
};

/// By key, what each answer of a table was made from. Without a recorder it does nothing.
pub fn Origins(comptime K: type) type {
    return struct {
        at: IdMap(K, Ref) = .empty,

        const Self = @This();

        /// The answer of `key` is taken.
        pub fn met(o: *const Self, r: ?*Reads, key: K) void {
            if (r) |x| x.touch(o.of(key));
        }

        pub fn of(o: *const Self, key: K) Ref {
            return o.at.get(key) orelse .faulty;
        }

        /// The answer of `key` is made from what the innermost frame reads.
        pub fn made(o: *Self, r: ?*Reads, key: K) void {
            if (r) |x| o.put(x, key, x.here());
        }

        /// The same where `also` adds to that.
        pub fn madeAndLater(o: *Self, r: ?*Reads, key: K) void {
            if (r) |x| o.put(x, key, x.hereAndLater());
        }

        /// The answer of `key` is that of the last program, whose file says what it was made from.
        pub fn kept(o: *Self, r: ?*Reads, key: K) void {
            if (r) |x| o.put(x, key, .none);
        }

        /// Closes the frame that was opened for the answer of `key`. Whoever asked depends on it, also when there is
        /// none.
        pub fn close(o: *Self, r: ?*Reads, key: K) void {
            const x = r orelse return;
            const from_ = x.close();
            x.touch(from_);
            o.put(x, key, from_);
        }

        fn put(o: *Self, r: *Reads, key: K, ref: Ref) void {
            o.at.put(r.a, key, ref) catch {
                r.broken = true;
            };
        }
    };
}

/// What the fields of a struct that outlives one question keep from it. An answer that is taken from one without a word
/// about what it was made from is a read that no later check knows of, so the struct names every field here or does not
/// compile.
pub const Keeps = struct {
    /// Answers. Taking one tells the recorder what it was made from.
    recorded: []const []const u8 = &.{},
    /// Answers that nobody takes while reads are recorded, or that only a program has whose graph is never kept: see
    /// `keeping` in `check.zig`.
    unkept: []const []const u8 = &.{},
    /// No answers: what the check was given, what the running question needs, memory, counts for tests.
    nothing: []const []const u8 = &.{},

    pub fn names(comptime k: Keeps, comptime T: type) void {
        @setEvalBranchQuota(20_000);
        const all = k.recorded ++ k.unkept ++ k.nothing;
        const fields = @typeInfo(T).@"struct".field_names;
        for (fields) |field| {
            var times: usize = 0;
            for (all) |x| times += @intFromBool(mem.eql(u8, x, field));
            if (times != 1) {
                @compileError("'" ++
                    field ++
                    "' of " ++
                    @typeName(T) ++
                    " outlives a question: name it once in `keeps`, and if it holds answers, record what each was made from");
            }
        }
        if (all.len != fields.len) {
            @compileError("`keeps` of " ++ @typeName(T) ++ " names a field that it does not have");
        }
    }
};

/// For an answer that is kept beside no cache: what `here` gives, and `none` without a recorder.
pub inline fn origin(q: anytype) Ref {
    return if (from(q)) |r| r.here() else .none;
}

/// An answer with this `origin` is taken.
pub inline fn met(q: anytype, ref: Ref) void {
    if (from(q)) |r| r.touch(ref);
}

/// The recorder of `q`, a worker or a stand-in of a small test. Null when nobody keeps what is read.
pub inline fn from(q: anytype) ?*Reads {
    return if (comptime @hasField(std.meta.Child(@TypeOf(q)), "reads")) q.reads else null;
}

test "rust.reads a frame holds each read once, and one that was named early is found whole" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var r: Reads = .{ .a = arena.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
    const below: Def = .{ .crate = 0, .index = 3 };
    const d: Def = .{ .crate = 1, .index = 2 };
    r.open();
    r.fact(below, .shell);
    r.step(below, 1);
    try t.expectEqual(Ref.none, r.close());
    r.open();
    r.fact(d, .shell);
    r.fact(d, .shell);
    const one = r.close();
    try t.expectEqual(Ref{ .kind = .fact, .index = 9 }, one);
    r.open();
    r.touch(one);
    r.open();
    const early = r.hereAndLater();
    // The same read in an inner frame counts there too.
    r.touch(one);
    r.step(d, 3);
    try t.expectEqual(early, r.here());
    try t.expectEqual(early, r.close());
    r.touch(early);
    r.touch(one);
    r.bucket(.{ 1, 2, 3, 0 });
    const all = r.close();
    try t.expectEqualSlices(Ref, &.{ one, .{ .kind = .step, .index = 11 } }, r.of(early.index));
    try t.expectEqualSlices(Ref, &.{ one, early, .{ .kind = .bucket, .index = 0 } }, r.of(all.index));
    try t.expectEqual(Ref.faulty, r.here());
    // Read for `early` after it closed, twice.
    const step: Ref = .{ .kind = .step, .index = 8 };
    for (0..2) |_| r.also(early, step);
    r.also(early, .none);
    var table: Origins(Def) = .{};
    r.open();
    table.met(&r, d);
    r.open();
    r.step(d, 0);
    table.close(&r, d);
    table.met(&r, d);
    const both = r.close();
    try t.expectEqual(step, table.of(d));
    r.finish();
    try t.expectEqualSlices(Ref, &.{ .faulty, step }, r.of(both.index));
    const now = r.of(early.index);
    try t.expectEqual(2, now.len);
    try t.expectEqual(step, now[1]);
    try t.expectEqualSlices(Ref, &.{ one, .{ .kind = .step, .index = 11 } }, r.of(now[0].index));
    try t.expect(!r.broken);
}

test "rust.reads questions that read the same have one node, also where it was named early" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var r: Reads = .{ .a = arena.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
    const d: Def = .{ .crate = 1, .index = 2 };
    const Asked = struct {
        fn of(x: *Reads, steps: []const usize, early: bool) [2]Ref {
            x.open();
            const named = if (early) x.here() else Ref.none;
            for (steps) |i| x.step(d, i);
            return .{ named, x.close() };
        }
    };
    const first = Asked.of(&r, &.{ 1, 2 }, false)[1];
    try t.expectEqual(first, Asked.of(&r, &.{ 1, 2 }, false)[1]);
    const other = Asked.of(&r, &.{ 1, 3 }, false)[1];
    try t.expect(first != other);
    const edges = r.edges.items.len;
    const named = Asked.of(&r, &.{ 1, 2 }, true);
    try t.expectEqual(first, named[1]);
    try t.expectEqual(edges, r.edges.items.len);
    // Whoever takes the answer by its early name reads that node.
    r.open();
    for ([_]Ref{ named[0], other, first }) |x| r.touch(x);
    const both = r.close();
    try t.expectEqualSlices(Ref, &.{ first, other }, r.of(both.index));
    // One read, and none.
    try t.expectEqual(Ref{ .kind = .step, .index = 9 }, r.plain(Asked.of(&r, &.{1}, true)[0]));
    try t.expectEqual(Ref.none, r.plain(Asked.of(&r, &.{}, true)[0]));
    // An inner frame that took the answer of an outer one before that was closed.
    r.open();
    const outer = r.here();
    r.open();
    const inner = r.here();
    r.touch(outer);
    try t.expectEqual(outer, r.close());
    r.touch(inner);
    r.step(d, 1);
    r.step(d, 2);
    try t.expectEqual(first, r.close());
    try t.expectEqual(first, r.plain(inner));
    // What another adds to is nobody else's.
    r.open();
    const later = r.hereAndLater();
    r.step(d, 1);
    r.step(d, 2);
    try t.expectEqual(later, r.close());
    r.also(later, .{ .kind = .step, .index = 11 });
    r.finish();
    try t.expectEqual(2, r.of(first.index).len);
    try t.expectEqual(2, r.of(later.index).len);
    try t.expect(!r.broken);
}

test "rust.reads what was named of a frame that is abandoned counts as refused" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var r: Reads = .{ .a = arena.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
    const d: Def = .{ .crate = 1, .index = 2 };
    r.open();
    r.fact(d, .shell);
    const was = r.depth();
    r.open();
    r.open();
    r.step(d, 3);
    const early = r.here();
    r.abandon(was);
    try t.expectEqual(1, r.open_frames.items.len);
    try t.expect(mem.findScalar(Ref, r.of(early.index), .faulty) != null);
    r.fact(d, .body);
    try t.expectEqual(2, r.of(r.close().index).len);
    r.finish();
}

test "rust.reads without memory every frame still closes and nothing may be kept" {
    const t = std.testing;
    const d: Def = .{ .crate = 1, .index = 2 };
    var failed: usize = 0;
    for (0..100) |n| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        var failing = std.testing.FailingAllocator.init(arena.allocator(), .{ .fail_index = n });
        var r: Reads = .{ .a = failing.allocator(), .offsets = &.{ 0, 10 }, .below = 10, .width = 4 };
        // Deep enough to grow the list of frames more than once.
        for (0..40) |i| {
            r.open();
            r.step(d, i);
            if (i % 3 == 0) _ = r.here();
        }
        for (0..40) |i| {
            // Others open and close inside it first.
            if (i % 3 != 0) {
                r.open();
                r.fact(d, .shell);
                r.open();
                r.step(d, i);
                _ = r.close();
                r.touch(r.close());
            }
            r.touch(r.close());
        }
        r.finish();
        try t.expectEqual(0, r.pending.items.len);
        try t.expectEqual(failing.has_induced_failure, r.broken);
        failed += @intFromBool(r.broken);
        if (!r.broken) break;
    } else return error.NeverWhole;
    try t.expect(failed > 5);
}

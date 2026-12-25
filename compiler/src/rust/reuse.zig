//! What a check keeps for the next one of the same program, so that this one asks again only what reads something that
//! changed: each question that found nothing wrong, with all that it read, down to the digests of `facts.zig`.
//!
//! A part of the source that changed makes suspect the answers that were made from it. Each is made again, and where
//! its digest is the old one, nothing above it is looked at: an edit in a body reaches those who need only the
//! signature no more than a comment does. What has no digest, such as a checked body, counts as changed.
const std = @import("std");
const ids = @import("ids.zig");
const cache = @import("types/cache.zig");
const constant = @import("types/solve/constant.zig");
const reads = @import("types/reads.zig");
const digest = @import("types/digest.zig");
const facts_mod = @import("facts.zig");
const Facts = facts_mod.Facts;
const Said = @import("said.zig").Said;
const Reads = reads.Reads;
const Database = @import("session.zig").Database;
const Team = @import("../fast/team.zig").Team;
const blocks = @import("../fast/blocks.zig");
const Sink = @import("../fast/sink.zig").Sink;
const Arena = @import("../fast/arena.zig");
const IdMap = @import("map.zig").Map;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const List = std.ArrayList;
const DynamicBitSetUnmanaged = std.DynamicBitSetUnmanaged;
const math = std.math;
const mem = std.mem;
const sort = std.sort;
const Io = std.Io;
const heap = std.heap;
const meta = std.meta;

/// Topics of a definition in a step: see `Reads.width`.
pub const width = cache.Table.width + 1;
const version = 8;

const Kind = enum(u3) { fact, bucket, node, step, unit, piece };
/// The same in the graph of a check and in its file.
const Vertex = packed struct(u32) {
    index: u29,
    kind: Kind,
    /// The first fact, which always counts as changed.
    const faulty: Vertex = .{ .kind = .fact, .index = 0 };
    const nothing: Vertex = .{ .kind = .fact, .index = math.maxInt(u29) };
};
/// `what` is a place in `names` times four plus a `reads.Part`.
const Fact = extern struct { digest: u128, what: u32, pad: [3]u32 = @splat(0) };
const Bucket = extern struct { name: u128, digest: u128 };
/// `what` is a place in `names` times `width` plus a topic. The digest is zero for what is never compared.
const Step = extern struct { digest: u128, what: u32, from: Vertex, pad: [2]u32 = @splat(0) };
/// `what` is a place in `names` times four plus a `reads.Ask`.
const Unit = extern struct { what: u32, from: Vertex };
const Node = extern struct { start: u32, len: u32 };
/// What `Also` made: a name of its own, and where it is in `bytes`.
const Piece = extern struct { name: u128, from: Vertex, start: u32, len: u32, pad: u32 = 0 };

const Head = extern struct {
    /// Of all that follows.
    sum: u64 = undefined,
    pad: u64 = 0,
    key: Key,
    counts: [12]u32,
    grown: u64,
    end: u64 = 0,
};
pub const Key = [32]u8;

/// The columns of a file, in its order: larger alignments first.
const Graph = struct {
    names: []const u128 = &.{},
    facts: []const Fact = &.{},
    buckets: []const Bucket = &.{},
    steps: []const Step = &.{},
    pieces: []const Piece = &.{},
    units: []const Unit = &.{},
    nodes: []const Node = &.{},
    edges: []const Vertex = &.{},
    /// By `Reuse.flat`, where the readers of each vertex start: see `Turned`. Empty where nobody stored them.
    offsets: []const u32 = &.{},
    readers: []const Vertex = &.{},
    /// By name, the position of its definition in the program that left the file, or `Finder.gone` for the name of an
    /// answer.
    positions: []const u32 = &.{},
    text: S = &.{},
    /// So many edges and names came on top since a graph was made that has nothing else than what its units read.
    grown: u64 = 0,

    const columns = blk: {
        const all = meta.fieldNames(Graph);
        break :blk all[0 .. all.len - 1].*;
    };

    const Parts = [columns.len]S;

    fn parts(g: *const Graph) Parts {
        var out: Parts = undefined;
        inline for (columns, &out) |name, *to| to.* = mem.sliceAsBytes(@field(g, name));
        return out;
    }

    fn header(g: *const Graph, key: Key, team: Team) Head {
        var head: Head = .{ .key = key, .counts = undefined, .grown = g.grown };
        inline for (columns, &head.counts) |name, *n| n.* = @intCast(@field(g, name).len);
        head.sum = g.sum(&head, team);
        return head;
    }

    /// Of all that follows the sum in a file.
    fn sum(g: *const Graph, head: *const Head, team: Team) u64 {
        var sums: [columns.len + 1]u64 = undefined;
        sums[0] = blocks.sum(.{}, mem.asBytes(head)[@offsetOf(Head, "key")..]);
        for (g.parts(), sums[1..]) |part, *to| to.* = blocks.sum(team, part);
        return blocks.sum(.{}, mem.sliceAsBytes(&sums));
    }

    fn bytes(g: *const Graph, a: A, key: Key, team: Team) A.Error![]align(16) u8 {
        const all = g.parts();
        const head = g.header(key, team);
        var size: usize = @sizeOf(Head);
        for (all) |part| size += part.len;
        const out = try a.alignedAlloc(u8, .@"16", size);
        @memcpy(out[0..@sizeOf(Head)], mem.asBytes(&head));
        var at: usize = @sizeOf(Head);
        for (all) |part| {
            @memcpy(out[at..][0..part.len], part);
            at += part.len;
        }
        return out;
    }

    /// Writes the same at `first` of `to`.
    fn put(g: *const Graph, key: Key, team: Team, to: Sink, first: u64) Saved {
        const head = g.header(key, team);
        to.write(first, mem.asBytes(&head));
        var strong = std.crypto.hash.sha2.Sha256.init(.{});
        strong.update(mem.asBytes(&head));
        var at = first + @sizeOf(Head);
        for (g.parts()) |part| {
            to.spread(team, at, part);
            strong.update(&blocks.digest(team, part));
            at += part.len;
        }
        return .{ .len = at - first, .id = strong.finalResult() };
    }

    /// Null for another key, and for a file that was not written to its end.
    fn read(from: []align(16) const u8, key: Key, team: Team) ?Graph {
        if (from.len < @sizeOf(Head)) return null;
        const head: *const Head = @ptrCast(from.ptr);
        if (!mem.eql(u8, &head.key, &key)) return null;
        var g: Graph = .{ .grown = head.grown };
        var at: usize = @sizeOf(Head);
        inline for (columns, head.counts) |name, n| {
            const T = meta.Elem(@FieldType(Graph, name));
            const len = @as(usize, n) * @sizeOf(T);
            if (from.len - at < len) return null;
            @field(g, name) = @as([*]const T, @ptrCast(@alignCast(from[at..].ptr)))[0..n];
            at += len;
        }
        return if (at == from.len and head.sum == g.sum(head, team)) g else null;
    }
};
/// How long a graph is in its file, and what tells it from others.
pub const Saved = struct { len: u64, id: Key };

/// What two runs can compare of a program's own crates.
pub const Known = struct {
    facts: Facts,
    /// By name, what each bucket of the impl index holds.
    buckets: IdMap(u128, u128),
    /// By position: see `said.zig`.
    said: []Said,

    /// The same after `edit`. `facts` has the digests of it, and the names that are gone as well. The memory of the
    /// base is used.
    fn after(a: A, facts: Facts, edit: *const Edit) A.Error!Known {
        var out: Known = .{ .facts = facts, .buckets = edit.base.buckets, .said = edit.base.said };
        // A bucket goes by the name of what it is about, which can be gone.
        try facts.refill(a, &out.buckets, edit.sought, edit.edited);
        facts.forget(edit.gone);
        const roots = try facts.roots(a, edit.crates);
        const inside = [_][]const Def{ edit.edited, edit.added, roots };
        try @import("said.zig").renew(a, &facts, out.said, &inside, edit.around, edit.gone);
        return out;
    }
};

/// What a check gets from who keeps the files, and leaves there.
pub const Past = struct {
    /// All that decides about a verdict and is not in the program's own crates.
    key: Key,
    /// What the last check left, of this program or of another one.
    bytes: []align(16) const u8 = &.{},
    /// What to leave for the next. Null when the old stays as it is.
    left: ?[]align(16) const u8 = null,
    counts: Counts = .{},
    /// The bodies that were checked.
    bodies: []const Def = &.{},
    /// Of the program that was checked, and the key of what is left. Null when nothing was compared or kept.
    known: ?Known = null,
    world: Key = undefined,
    also: ?Also = null,
    /// What the check's lanes read, for answers that a build makes from theirs.
    lanes: []const *const Reads = &.{},
};

/// Someone with questions of their own, once the check has asked its own.
pub const Also = struct {
    exact: ?*[]const Key = null,
    of: *anyopaque,
    run: *const fn (*anyopaque, *Database, ?Keeping) A.Error!void,
};
/// For `Also`: bytes that it makes are kept with what was read for them. `reads` is of a worker that nobody else has.
pub const Keeping = struct { reuse: *Reuse, reads: *Reads };

/// What a check without a fault says to every later one with the same definitions: its graph, with who reads what, and
/// its facts by position. A later one compares itself with this one, not with the last.
pub const Base = struct {
    names: []u128,
    digests: []u128,
    buckets: IdMap(u128, u128),
    said: []Said,
    graph: Graph,
    places: []const u32,
    /// By `Reuse.flat`, where its readers start.
    offsets: []const u32,
    readers: []const Vertex,
    /// By position times four plus `reads.Part`.
    fact_at: []const u32,
    /// Questions that nobody asked, by position times four plus `reads.Ask`: a verdict of the whole crate stood for
    /// them.
    rest: []const u32 = &.{},
    bodies: usize = 0,
    /// Of the crates from the images below, which count in the report as well.
    below: usize = 0,

    /// Null when the check left no graph.
    pub fn of(a: A, backing: A, past: *const Past, team: Team) A.Error!?Base {
        const known = past.known orelse return null;
        const facts = known.facts;
        const from = past.left orelse past.bytes;
        const g = Graph.read(from, past.world, .{}) orelse return null;
        if (g.units.len == 0) return null;
        const places = try Reuse.placesOf(a, backing, &facts, &g);
        const fact_at = try a.alloc(u32, facts.names.len * 4);
        @memset(fact_at, Reuse.gone);
        for (g.facts[1..], 1..) |f, i| {
            // Nothing that holds reads one of a definition that is gone.
            if (places[f.what / 4] != Reuse.gone) fact_at[places[f.what / 4] * 4 + f.what % 4] = @intCast(i);
        }
        const turned: Reuse.Turned = try .of(a, &g, team);
        return .{
            .names = @constCast(facts.names),
            .digests = @constCast(facts.digests),
            .buckets = known.buckets,
            .said = known.said,
            .graph = g,
            .places = places,
            .offsets = turned.offsets,
            .readers = turned.readers,
            .fact_at = fact_at,
        };
    }

    /// Marks the questions that the graph has, by position times four plus `reads.Ask`.
    pub fn asked(b: *const Base, out: *DynamicBitSetUnmanaged) void {
        for (b.graph.units) |u| {
            const at = b.places[u.what / 4];
            // A graph that says all that a new one would can have questions about a definition that an edit took away.
            if (at != Reuse.gone) out.set(at * 4 + u.what % 4);
        }
    }
};

test "rust.reuse a kept question about a definition that is gone counts for none" {
    const t = std.testing;
    const nothing: Vertex = .nothing;
    const base: Base = .{
        .names = &.{},
        .digests = &.{},
        .buckets = .empty,
        .said = &.{},
        .graph = .{ .units = &.{
            .{ .what = 0 * 4 + 2, .from = nothing }, .{ .what = 1 * 4 + 1, .from = nothing },
            .{ .what = 2 * 4, .from = nothing },
        } },
        .places = &.{ 1, Reuse.gone, 0 },
        .offsets = &.{},
        .readers = &.{},
        .fact_at = &.{},
    };
    var out: DynamicBitSetUnmanaged = try .initEmpty(t.allocator, 8);
    defer out.deinit(t.allocator);
    base.asked(&out);
    try t.expectEqual(2, out.count());
    try t.expect(out.isSet(1 * 4 + 2) and out.isSet(0));
}

/// A program that differs from `base` in these functions, some of them new in what is `around` them, in the `crates`
/// that were read again, and in nothing else. What is `added` had no definition, and those that are `gone` are in the
/// database no more. The index can say something else under the keys that are `sought`.
pub const Edit = struct {
    base: *const Base,
    edited: []const Def,
    added: []const Def,
    gone: []const Def,
    around: []const Def,
    crates: []const ids.Crate = &.{},
    sought: []const @import("items/index.zig").Key,
    /// What was read to find `sought`: the answers stay in the database.
    reads: *const Reads,
};
/// By `reads.Ask`, the questions that were asked, and the answers that were only compared.
pub const Counts = struct { asked: [3]usize = @splat(0), compared: usize = 0 };

/// Where a name is among the program's own definitions. Most are where they were.
pub const Finder = struct {
    a: A,
    names: []const u128,
    /// Of all. Empty until one is elsewhere.
    at: IdMap(u128, u32) = .empty,

    pub const gone = math.maxInt(u32);

    pub fn deinit(f: *Finder) void {
        f.at.deinit(f.a);
    }

    pub fn of(f: *Finder, name: u128, then: u32) A.Error!u32 {
        if (then < f.names.len and f.names[then] == name) return then;
        if (f.at.count() == 0) {
            try f.at.ensureTotalCapacity(f.a, @intCast(f.names.len));
            for (f.names, 0..) |x, i| f.at.putAssumeCapacity(x, @intCast(i));
        }
        return f.at.get(name) orelse gone;
    }
};

pub const Reuse = struct {
    a: A,
    backing: A,
    db: *Database,
    facts: Facts,
    /// Of this run, by name.
    buckets: IdMap(u128, u128),
    key: Key,
    old: Graph = .{},
    /// By a place in `old.names`.
    places: []const u32 = &.{},
    /// By `flat`: what changed, or reads something that did.
    red: DynamicBitSetUnmanaged = .{},
    /// By position times four plus `reads.Ask`: what holds as before.
    holds: DynamicBitSetUnmanaged,
    compared: usize = 0,
    /// By name, a place in `old.pieces`.
    piece_at: IdMap(u128, u32) = .empty,
    /// The old ones that this run took. Null while nobody asked, and then all that hold stay.
    taken: ?DynamicBitSetUnmanaged = null,
    made: List(struct { name: u128, from: reads.Ref, text: S }) = .empty,

    /// After the index is built and before any question about a unit.
    pub fn start(a: A, backing: A, db: *Database, past: *const Past, team: Team) !Reuse {
        const facts: Facts = try .read(a, backing, db, team);
        var r: Reuse = .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = try facts.buckets(a),
            .key = undefined,
            .holds = try .initEmpty(a, facts.names.len * 4),
        };
        r.key = try r.world(past.key);
        r.old = Graph.read(past.bytes, r.key, team) orelse .{};
        try r.piece_at.ensureTotalCapacity(a, @intCast(r.old.pieces.len));
        for (r.old.pieces, 0..) |p, i| r.piece_at.putAssumeCapacity(p.name, @intCast(i));
        return r;
    }

    /// After an edit. All is as in `base` but for `left`.
    pub fn after(a: A, backing: A, db: *Database, edit: Edit) !Reuse {
        const base = edit.base;
        const lower = db.base.?;
        const facts: Facts = .{
            .db = db,
            .crates = lower.offsets.len,
            .below = lower.definitions.len,
            .names = base.names,
            .digests = base.digests,
        };
        try facts.call(backing, base.names, edit.added);
        return .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = .empty,
            .key = undefined,
            .holds = .{},
            .old = base.graph,
            .places = base.places,
        };
    }

    /// The piece that an earlier run made under this name, if all that it read is as it was.
    pub fn piece(r: *Reuse, name: u128) A.Error!?S {
        if (r.taken == null) r.taken = try .initEmpty(r.a, r.old.pieces.len);
        const at = r.piece_at.get(name) orelse return null;
        if (r.red.isSet(flat(&r.old, .{ .kind = .piece, .index = @intCast(at) }))) return null;
        r.taken.?.set(at);
        return r.last(name);
    }

    /// The same, also when it says something else today.
    pub fn last(r: *const Reuse, name: u128) ?S {
        const p = r.old.pieces[r.piece_at.get(name) orelse return null];
        return r.old.text[p.start..][0..p.len];
    }

    /// It says something else today, or is not wanted.
    pub fn drop(r: *Reuse, name: u128) void {
        if (r.piece_at.get(name)) |at| if (r.taken) |*t| t.unset(at);
    }

    /// Keeps a piece that was made from what `from` says. `text` is copied.
    pub fn keepPiece(r: *Reuse, name: u128, from: reads.Ref, text: S) A.Error!void {
        r.drop(name);
        try r.made.append(r.a, .{ .name = name, .from = from, .text = try r.a.dupe(u8, text) });
    }

    /// Of the program that is asked, for whoever compares it with an earlier one.
    pub fn known(r: *const Reuse, team: Team) A.Error!Known {
        return .{ .facts = r.facts, .buckets = r.buckets, .said = try @import("said.zig").each(r.a, &r.facts, team) };
    }

    /// The same where `r` is `after` an edit.
    pub fn knownAfter(r: *const Reuse, edit: *const Edit) A.Error!Known {
        return .after(r.a, r.facts, edit);
    }

    /// Null for a place without a definition, or none.
    fn definition(r: *const Reuse, place: u32) ?Def {
        if (place == gone) return null;
        const d = r.db.definitions[r.facts.below + place];
        return if (d == Def.none) null else d;
    }

    /// By `reads.Ask`, what has to be asked, but for what is new.
    pub fn left(r: *Reuse, edit: Edit, workers: []const *Database.Worker, team: Team) ![3][]const Def {
        const g = &r.old;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const a = arena.allocator();
        r.red = try .initEmpty(r.a, total(g));
        r.red.set(0);
        var queue: List(u32) = .empty;
        try queue.append(a, 0);
        for (try r.facts.again(a, r.backing, edit.base.digests, edit.edited, edit.around)) |part| {
            const at = edit.base.fact_at[part];
            if (at == gone) continue;
            r.red.set(at);
            try queue.append(a, at);
        }
        // What named one of these can stand in a body that says what it did.
        for (edit.gone) |d| {
            for (edit.base.fact_at[r.facts.position(d).? * facts_mod.parts ..][0..facts_mod.parts]) |at| {
                if (at != gone and !r.red.isSet(at)) {
                    r.red.set(at);
                    try queue.append(a, at);
                }
            }
        }
        for (try r.facts.roots(a, edit.crates)) |root| {
            for (try r.facts.whole(a, r.backing, edit.base.digests, root, team)) |part| {
                const at = edit.base.fact_at[part];
                if (at == gone or r.red.isSet(at)) continue;
                r.red.set(at);
                try queue.append(a, at);
            }
        }
        for (edit.sought) |k| {
            // All that the index says is in here once a crate was read again.
            if (edit.crates.len != 0 and try r.facts.stays(a, &edit.base.buckets, k)) continue;
            const name = r.facts.bucketName(.{ k.owner, k.tag, k.payload, @backingInt(k.name) });
            for (g.buckets, g.facts.len..) |b, i| {
                if (b.name == name) {
                    r.red.set(i);
                    try queue.append(a, @intCast(i));
                }
            }
        }
        var out: [3]List(Def) = @splat(.empty);
        const units = flat(g, .{ .kind = .unit, .index = 0 });
        for (try r.spread(
            a,
            &queue,
            .{ .offsets = edit.base.offsets, .readers = edit.base.readers },
            workers,
            team,
        )) |at| {
            if (at >= units and at < units + g.units.len) {
                const what = g.units[at - units].what;
                if (r.definition(r.places[what / 4])) |d| try out[what % 4].append(r.a, d);
            }
        }
        for (edit.base.rest) |what| if (r.definition(what / 4)) |d| try out[what % 4].append(r.a, d);
        for (&out) |*list| mem.sort(Def, list.items, {}, struct {
            fn before(_: void, x: Def, y: Def) bool {
                return if (x.crate != y.crate) x.crate < y.crate else x.index < y.index;
            }
        }.before);
        return .{ out[0].items, out[1].items, out[2].items };
    }

    /// With what no question says that it reads. A crate's settings are in it whole, and what only its expansion read
    /// is not: that is in the definitions, which `facts.zig` compares.
    fn world(r: *const Reuse, key: Key) A.Error!Key {
        const db = r.db;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&.{ version, @intFromBool(db.obligations) });
        h.update(&key);
        for (std.enums.values(@import("types/query.zig").LangItem)) |item| {
            h.update(mem.asBytes(&if (db.langs.get(item)) |d| r.facts.name(d) else @as(u128, 0)));
        }
        h.update(mem.asBytes(&db.teardowns.items.len));
        for (db.teardowns.items) |d| h.update(mem.asBytes(&@as(u128, r.facts.name(d))));
        for (db.crates.unkept[r.facts.crates..]) |c| {
            c.options.hash(&h);
            h.update(&.{@intFromBool(c.quotes)});
            // Knowing a dependency does not load its impls. A path can load it without changing any impl.
            h.update(mem.asBytes(&c.loaded.items.len));
            h.update(mem.sliceAsBytes(c.loaded.items));
            h.update(&.{@intFromBool(c.procedural)});
            // Foreign hooks are declarations, absent from the provider index above.
            for (c.langItems()) |entry| {
                const parent = c.column(entry.def, .parent);
                if (parent == Def.none or c.column(parent, .kind) != .foreign_mod) continue;
                h.update(mem.asBytes(&r.facts.name(entry.def)));
                const name = c.symbols.get(entry.name);
                h.update(mem.asBytes(&name.len));
                h.update(name);
            }
            h.update(mem.asBytes(&@as(u128, 0)));
            // They name a crate in the identities of its types.
            h.update(mem.asBytes(&c.options.deps.len));
            for (c.options.deps) |dep| h.update(mem.asBytes(&@as(u32, @backingInt(dep.crate.options.id))));
            for (c.foreign.items) |other| {
                h.update(mem.asBytes(&if (other) |x|
                    @as(u32, @backingInt(x.options.id))
                else
                    @as(u32, math.maxInt(u32))));
            }
            // What a wrong name hides can be missing anywhere.
            for (c.faults()) |f| {
                h.update(mem.asBytes(&[2]u32{ @backingInt(f.code), @intCast(f.text.len) }));
                h.update(f.text);
            }
            // Its attributes switch features on, everywhere in the crate.
            if (c.rootModule()) |root| {
                h.update(mem.asBytes(&r.facts.digests[
                    r.facts.position(root).? * facts_mod.parts +
                        @backingInt(reads.Part.shell)
                ]));
            }
        }
        var out: Key = undefined;
        h.final(&out);
        return out;
    }

    /// For other answers about the same program, which have a file of their own: `old` is what it has of them, and `red`
    /// what of it does not hold. `before` is what a check knew that ran before. Each of the old answers is a unit,
    /// whose name is that of the answer.
    pub fn beside(
        a: A,
        backing: A,
        db: *Database,
        before: ?Known,
        key: Key,
        bytes: []align(16) const u8,
        workers: []const *Database.Worker,
        team: Team,
    ) !Reuse {
        const facts = if (before) |x| x.facts else try Facts.read(a, backing, db, team);
        const buckets = if (before) |x| x.buckets else try facts.buckets(a);
        var r: Reuse = .{
            .a = a,
            .backing = backing,
            .db = db,
            .facts = facts,
            .buckets = buckets,
            .key = undefined,
            .holds = .{},
        };
        r.key = try r.world(key);
        r.old = Graph.read(bytes, r.key, team) orelse .{};
        try r.redden(workers, team);
        return r;
    }

    /// The same for another file of such answers.
    pub fn with(r: *const Reuse, bytes: []align(16) const u8, workers: []const *Database.Worker, team: Team) !Reuse {
        var out: Reuse = .{
            .a = r.a,
            .backing = r.backing,
            .db = r.db,
            .facts = r.facts,
            .buckets = r.buckets,
            .key = r.key,
            .holds = .{},
        };
        out.old = Graph.read(bytes, r.key, team) orelse .{};
        try out.redden(workers, team);
        return out;
    }

    pub fn nameBeside(r: *const Reuse, i: usize) u128 {
        return r.old.names[r.old.units[i].what / 4];
    }

    pub fn holdsBeside(r: *const Reuse, i: usize) bool {
        return !r.red.isSet(flat(&r.old, .{ .kind = .unit, .index = @intCast(i) }));
    }

    /// The name of old answer `i`, or null where it does not hold.
    pub fn heldBeside(r: *const Reuse, i: usize) ?u128 {
        return if (r.holdsBeside(i)) r.nameBeside(i) else null;
    }

    /// Writes up to `most` changes that old answer `i` read, each with the answers through which it did. For whoever
    /// wants fewer changes to reach it.
    pub fn because(r: *const Reuse, i: usize, most: usize, w: *Io.Writer) !void {
        const g = &r.old;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const a = arena.allocator();
        var by: std.AutoHashMapUnmanaged(Vertex, Vertex) = .empty;
        var list: List(Vertex) = .empty;
        try list.append(a, .{ .kind = .unit, .index = @intCast(i) });
        var next: usize = 0;
        var said: usize = 0;
        while (next < list.items.len and said < most) : (next += 1) {
            const v = list.items[next];
            const below: []const Vertex = switch (v.kind) {
                .fact, .bucket, .piece => {
                    try w.writeAll("  because of");
                    var at = v;
                    while (true) {
                        try r.write(at, w);
                        at = by.get(at) orelse break;
                    }
                    try w.writeByte('\n');
                    said += 1;
                    continue;
                },
                .node => g.edges[g.nodes[v.index].start..][0..g.nodes[v.index].len],
                .step => &.{g.steps[v.index].from},
                .unit => &.{g.units[v.index].from},
            };
            for (below) |x| {
                if (x == Vertex.nothing or !r.red.isSet(flat(g, x))) continue;
                const slot = try by.getOrPut(a, x);
                if (slot.found_existing) continue;
                slot.value_ptr.* = v;
                try list.append(a, x);
            }
        }
    }

    fn write(r: *const Reuse, v: Vertex, w: *Io.Writer) !void {
        const g = &r.old;
        const place, const what: S = switch (v.kind) {
            .fact => .{
                g.facts[v.index].what / 4,
                @tagName(@as(reads.Part, @fromBackingInt(@as(u2, @intCast(g.facts[v.index].what % 4))))),
            },
            .step => .{
                g.steps[v.index].what / width,
                (comptime meta.fieldNames(cache.Topic) ++ [_]S{"nothing"})[g.steps[v.index].what % width],
            },
            .bucket => return w.print(" the impls {x}", .{g.buckets[v.index].name}),
            .node, .unit, .piece => return,
        };
        try w.print(" {s} of ", .{what});
        const at = if (place < r.places.len) r.places[place] else gone;
        try r.path(r.definition(at) orelse return w.writeAll("what is gone"), w);
        if (v.kind == .step) try w.writeAll(",");
    }

    fn path(r: *const Reuse, d: Def, w: *Io.Writer) Io.Writer.Error!void {
        const c = r.db.crates.unkept[d.crate];
        const row = c.row(d);
        if (row.parent == Def.none) return w.writeAll(c.options.name);
        try r.path(row.parent, w);
        try w.print("::{s}", .{if (row.name == .empty) @tagName(row.kind) else c.symbols.get(row.name)});
    }

    pub fn stands(r: *const Reuse, d: Def, question: reads.Ask) bool {
        // A crate below the program's own has one verdict for all of it.
        const at = r.facts.position(d) orelse return false;
        return r.holds.isSet(at * 4 + @backingInt(question));
    }

    fn flat(g: *const Graph, v: Vertex) usize {
        var at: usize = v.index;
        if (v.kind == .fact) return at;
        at += g.facts.len;
        if (v.kind == .bucket) return at;
        at += g.buckets.len;
        if (v.kind == .node) return at;
        at += g.nodes.len;
        if (v.kind == .step) return at;
        at += g.steps.len;
        if (v.kind == .unit) return at;
        return at + g.units.len;
    }

    fn total(g: *const Graph) usize {
        return flat(g, .{ .kind = .piece, .index = @intCast(g.pieces.len) });
    }

    /// Finds what holds. `workers` are of this run's lanes, whose faults the caller drops.
    pub fn verify(r: *Reuse, workers: []const *Database.Worker, team: Team) !void {
        const g = &r.old;
        try r.redden(workers, team);
        for (g.units, 0..) |u, i| {
            if (!r.red.isSet(flat(g, .{ .kind = .unit, .index = @intCast(i) }))) {
                const at = r.places[u.what / 4];
                if (at != gone) r.holds.set(at * 4 + u.what % 4);
            }
        }
    }

    fn redden(r: *Reuse, workers: []const *Database.Worker, team: Team) !void {
        const g = &r.old;
        if (g.units.len + g.pieces.len == 0) return;
        var arena: heap.ArenaAllocator = .init(r.backing);
        defer arena.deinit();
        const a = arena.allocator();
        r.places = try placesOf(r.a, r.backing, &r.facts, g);
        r.red = try .initEmpty(r.a, total(g));
        const first: First = .{ .r = r, .count = g.facts.len + g.buckets.len };
        team.few(math.divCeil(usize, first.count, First.block) catch unreachable, &first, First.some);
        var queue: List(u32) = .empty;
        var it = r.red.iterator(.{});
        while (it.next()) |i| try queue.append(a, @intCast(i));
        _ = try r.spread(
            a,
            &queue,
            if (g.offsets.len != 0) .{ .offsets = g.offsets, .readers = g.readers } else try .of(a, g, team),
            workers,
            team,
        );
    }

    const gone = Finder.gone;

    /// Compares the facts and the buckets, which come first of all.
    const First = struct {
        r: *Reuse,
        count: usize,

        /// Each thread writes to words of its own.
        const block = 256 * @bitSizeOf(usize);

        fn some(f: *const First, _: usize, i: usize) void {
            for (i * block..@min(f.count, (i + 1) * block)) |at| if (f.differs(at)) f.r.red.set(at);
        }

        fn differs(f: *const First, at: usize) bool {
            const g = &f.r.old;
            if (at < g.facts.len) return at == 0 or f.r.factOf(g.facts[at].what) != g.facts[at].digest;
            const b = g.buckets[at - g.facts.len];
            return (f.r.buckets.get(b.name) orelse 0) != b.digest;
        }
    };

    fn placesOf(a: A, backing: A, facts: *const Facts, g: *const Graph) A.Error![]const u32 {
        std.debug.assert(g.positions.len == g.names.len);
        var find: Finder = .{ .a = backing, .names = facts.names };
        defer find.deinit();
        const places = try a.alloc(u32, g.names.len);
        for (places, g.names, g.positions) |*to, name, then| to.* = if (then == gone) gone else try find.of(name, then);
        return places;
    }

    /// Who reads each vertex, by `flat`.
    const Turned = struct {
        offsets: []const u32,
        readers: []const Vertex,

        fn of(a: A, g: *const Graph, team: Team) A.Error!Turned {
            const count = g.nodes.len + g.steps.len + g.units.len + g.pieces.len;
            var t: Turning = .{
                .g = g,
                .count = count,
                .offsets = try a.alloc(u32, total(g) + 1),
                .readers = try a.alloc(Vertex, g.edges.len + g.steps.len + g.units.len + g.pieces.len),
            };
            @memset(t.offsets, 0);
            team.few(Turning.parts(count), &t, Turning.counts);
            var sum: u32 = 0;
            for (t.offsets) |*o| {
                sum += o.*;
                o.* = sum;
            }
            team.few(Turning.parts(count), &t, Turning.places);
            team.few(Turning.parts(t.offsets.len - 1), &t, Turning.sorts);
            return .{ .offsets = t.offsets, .readers = t.readers[0..sum] };
        }
    };

    /// First each vertex counts its readers, then each reader takes a place from the end of that part.
    const Turning = struct {
        g: *const Graph,
        /// Nodes, steps, units and pieces.
        count: usize,
        offsets: []u32,
        readers: []Vertex,

        const at_once = 4096;

        fn parts(n: usize) usize {
            return math.divCeil(usize, n, at_once) catch unreachable;
        }

        fn counts(t: *Turning, _: usize, i: usize) void {
            t.some(i, false);
        }

        fn places(t: *Turning, _: usize, i: usize) void {
            t.some(i, true);
        }

        fn some(t: *Turning, i: usize, comptime place: bool) void {
            const g = t.g;
            for (i * at_once..@min(t.count, (i + 1) * at_once)) |n| {
                var at = n;
                if (at < g.nodes.len) {
                    const x: Vertex = .{ .kind = .node, .index = @intCast(at) };
                    for (g.edges[g.nodes[at].start..][0..g.nodes[at].len]) |e| t.one(place, e, x);
                    continue;
                }
                at -= g.nodes.len;
                if (at < g.steps.len) {
                    t.one(place, g.steps[at].from, .{ .kind = .step, .index = @intCast(at) });
                    continue;
                }
                at -= g.steps.len;
                if (at < g.units.len) {
                    t.one(place, g.units[at].from, .{ .kind = .unit, .index = @intCast(at) });
                    continue;
                }
                at -= g.units.len;
                t.one(place, g.pieces[at].from, .{ .kind = .piece, .index = @intCast(at) });
            }
        }

        fn one(t: *Turning, comptime place: bool, of: Vertex, x: Vertex) void {
            if (of == Vertex.nothing) return;
            const at = &t.offsets[flat(t.g, of)];
            if (place) {
                t.readers[@atomicRmw(u32, at, .Sub, 1, .monotonic) - 1] = x;
            } else {
                _ = @atomicRmw(u32, at, .Add, 1, .monotonic);
            }
        }

        /// Else a file would say which thread came first.
        fn sorts(t: *Turning, _: usize, i: usize) void {
            for (i * at_once..@min(t.offsets.len - 1, (i + 1) * at_once)) |at| {
                ordered(@ptrCast(t.readers[t.offsets[at]..t.offsets[at + 1]]));
            }
        }
    };

    fn ordered(all: []u32) void {
        if (all.len <= 16) sort.insertion(u32, all, {}, sort.asc(u32)) else sort.pdq(u32, all, {}, sort.asc(u32));
    }

    /// Makes red what reads something red, but for answers that are the same when they are made again. `queue` has the
    /// first ones. Gives those that it adds.
    fn spread(
        r: *Reuse,
        a: A,
        queue: *List(u32),
        by: Turned,
        workers: []const *Database.Worker,
        team: Team,
    ) ![]const u32 {
        const g = &r.old;
        const offsets = by.offsets;
        const readers = by.readers;
        var out: List(u32) = .empty;
        var seen: DynamicBitSetUnmanaged = try .initEmpty(a, g.steps.len);
        var suspects: List(u32) = .empty;
        const walks = try a.alloc(Answers, workers.len);
        for (walks, workers) |*w, q| w.* = .init(q.a, r, q);
        while (true) {
            while (queue.pop()) |v| {
                for (readers[offsets[v]..offsets[v + 1]]) |x| {
                    const at = flat(g, x);
                    if (r.red.isSet(at)) continue;
                    if (x.kind == .step) {
                        if (seen.isSet(x.index)) continue;
                        seen.set(x.index);
                        const s = g.steps[x.index];
                        if (s.digest != 0 and r.definition(r.places[s.what / width]) != null) {
                            try suspects.append(a, x.index);
                            continue;
                        }
                    }
                    r.red.set(at);
                    try queue.append(a, @intCast(at));
                    try out.append(a, @intCast(at));
                }
            }
            if (suspects.items.len == 0) break;
            const same = try a.alloc(bool, suspects.items.len);
            var again: Again = .{ .r = r, .walks = walks, .steps = suspects.items, .same = same };
            team.each(same.len, &again, Again.one);
            if (again.failed.load(.monotonic)) return error.OutOfMemory;
            r.compared += same.len;
            for (suspects.items, same) |i, yes| {
                if (!yes) {
                    const at = flat(g, .{ .kind = .step, .index = @intCast(i) });
                    r.red.set(at);
                    try queue.append(a, @intCast(at));
                }
            }
            suspects.clearRetainingCapacity();
        }
        return out.items;
    }

    fn factOf(r: *const Reuse, what: u32) u128 {
        const at = r.places[what / 4];
        return if (at == gone) 0 else r.facts.digests[at * facts_mod.parts + what % 4];
    }

    const Again = struct {
        r: *const Reuse,
        walks: []Answers,
        steps: []const u32,
        same: []bool,
        failed: std.atomic.Value(bool) = .init(false),

        fn one(s: *Again, lane: usize, i: usize) void {
            const step = s.r.old.steps[s.steps[i]];
            const d = s.r.db.definitions[s.r.facts.below + s.r.places[step.what / width]];
            const w = &s.walks[lane];
            s.same[i] = false;
            switch (@as(
                cache.Topic,
                @fromBackingInt(@as(@typeInfo(cache.Topic).@"enum".tag_type, @intCast(step.what % width))),
            )) {
                inline else => |topic| {
                    w.q.current = d.owner();
                    ask(w.q, d, topic) catch |err|
                        return if (err == error.OutOfMemory) s.failed.store(true, .monotonic);
                    const now = w.of(topic, d) catch return s.failed.store(true, .monotonic);
                    s.same[i] = now == step.digest;
                },
            }
        }
    };

    /// Keeps the questions of this run that found nothing wrong, and the old ones that hold. `lanes` are finished.
    pub fn save(
        r: *Reuse,
        a: A,
        lanes: []const *const Reads,
        workers: []const *Database.Worker,
        team: Team,
    ) !?[]align(16) const u8 {
        for (lanes) |l| if (l.broken) return null;
        if (r.unchanged(lanes)) return null;
        var arena: Arena = .init(r.backing);
        defer arena.deinit();
        var k: Keep = try .over(arena.allocator(), &.{r}, lanes);
        for (lanes, 0..) |l, lane| {
            for (l.units.items) |u| {
                const at = u.position * 4 + @backingInt(u.ask);
                if (r.holds.isSet(at)) return error.CheckedTwice;
                r.holds.set(at);
                try k.unit(u.position, u.ask, try k.now(lane, u.from));
            }
        }
        const g = &r.old;
        for (g.units, 0..) |u, i| {
            if (r.places.len != 0 and !r.red.isSet(flat(g, .{ .kind = .unit, .index = @intCast(i) }))) {
                const at = r.places[u.what / 4];
                if (at != gone) try k.unit(at, @fromBackingInt(@as(u2, @intCast(u.what % 4))), try k.before(0, u.from));
            }
        }
        for (r.made.items) |p| try k.piece(p.name, try k.now(0, p.from), p.text);
        for (g.pieces, 0..) |p, i| {
            if (if (r.taken) |*t| !t.isSet(i) else r.red.isSet(flat(g, .{ .kind = .piece, .index = @intCast(i) }))) {
                continue;
            }
            try k.piece(p.name, try k.before(0, p.from), g.text[p.start..][0..p.len]);
        }
        try k.drain();
        // Who follows an edit of the checked program turns its graph once: see `Base`.
        try r.digested(&k, workers, team);
        defer r.old = .{};
        return try k.graph().bytes(a, r.key, team);
    }

    /// An answer of `beside`: one that a lane made, or an old one by its number. `both`: what a lane read, and what old
    /// ones did.
    pub const Beside = struct {
        name: u128,
        from: union(enum) {
            made: Made,
            held: Old,
            both: struct { made: Made, held: []const Old },
        },

        pub const Made = struct { lane: usize, ref: reads.Ref };
        pub const Old = struct { of: usize, unit: u32 };
        /// Holds as long as there is the file.
        pub const empty: Beside = .{ .name = 0, .from = .{ .made = .{ .lane = 0, .ref = .none } } };
    };

    /// Writes a graph of `list`, of which some are in `olds`, at `first` of `to`. Clears those of `keep` that read
    /// something which went wrong or that nobody recorded: they would never hold.
    pub fn saveBeside(
        r: *Reuse,
        olds: []const *const Reuse,
        list: []const Beside,
        keep: []bool,
        lanes: []const *const Reads,
        workers: []const *Database.Worker,
        team: Team,
        to: Sink,
        first: u64,
    ) !?Saved {
        for (lanes) |l| if (l.broken) return null;
        var arena: Arena = .init(r.backing);
        defer arena.deinit();
        var k: Keep = try .over(arena.allocator(), olds, lanes);
        for (list, keep) |x, yes| {
            if (yes) {
                const from = switch (x.from) {
                    .made => |m| try k.now(m.lane, m.ref),
                    .held => |h| try k.before(h.of, olds[h.of].old.units[h.unit].from),
                    .both => |b| both: {
                        var all = try k.now(b.made.lane, b.made.ref);
                        for (b.held) |h| all = try k.both(try k.before(h.of, olds[h.of].old.units[h.unit].from), all);
                        break :both all;
                    },
                };
                const held = x.from == .held and k.on == x.from.held.of;
                try k.units.append(k.a, .{
                    .what = if (held)
                        olds[k.on.?].old.units[x.from.held.unit].what
                    else
                        @intCast(k.names.items.len * 4),
                    .from = from,
                });
                if (held) continue;
                try k.names.append(k.a, x.name);
                try k.positions.append(k.a, gone);
            }
        }
        try k.drain();
        const g = k.graph();
        var by: Turned = try .of(k.a, &g, team);
        var bad: DynamicBitSetUnmanaged = try .initEmpty(k.a, by.offsets.len);
        var queue: List(u32) = .empty;
        try queue.append(k.a, 0);
        while (queue.pop()) |v| {
            for (by.readers[by.offsets[v]..by.offsets[v + 1]]) |x| {
                const at = flat(&g, x);
                if (bad.isSet(at)) continue;
                bad.set(at);
                try queue.append(k.a, @intCast(at));
            }
        }
        var n: usize = 0;
        var i: usize = 0;
        for (keep) |*yes| {
            if (yes.*) {
                yes.* = !bad.isSet(flat(&g, .{ .kind = .unit, .index = @intCast(i) }));
                if (yes.*) {
                    k.units.items[n] = k.units.items[i];
                    n += 1;
                }
                i += 1;
            }
        }
        if (n != i) {
            k.units.shrinkRetainingCapacity(n);
            by = try .of(k.a, &k.graph(), team);
        }
        try r.digested(&k, workers, team);
        defer r.old = .{};
        var out = k.graph();
        out.offsets = by.offsets;
        out.readers = by.readers;
        return out.put(r.key, team, to, first);
    }

    /// Digests of the new answers.
    fn digested(r: *Reuse, k: *Keep, workers: []const *Database.Worker, team: Team) !void {
        const walks = try k.a.alloc(Answers, workers.len);
        for (walks, workers) |*w, q| w.* = .init(q.a, r, q);
        var digesting: Digesting = .{ .r = r, .k = k, .walks = walks };
        team.each(k.fresh.items.len, &digesting, Digesting.one);
        if (digesting.failed.load(.monotonic)) return error.OutOfMemory;
    }

    /// Whether the old graph says all that a new one would.
    fn unchanged(r: *const Reuse, lanes: []const *const Reads) bool {
        for (lanes) |l| if (l.units.items.len != 0) return false;
        // The first fact is always red.
        if (r.old.facts.len == 0 or r.red.bit_length == 0 or r.red.count() != 1 or r.made.items.len != 0) return false;
        return if (r.taken) |*t| t.count() == r.old.pieces.len else true;
    }

    const Digesting = struct {
        r: *const Reuse,
        k: *Keep,
        walks: []Answers,
        failed: std.atomic.Value(bool) = .init(false),

        fn one(s: *Digesting, lane: usize, i: usize) void {
            const f = s.k.fresh.items[i];
            const topic = f.slot % width;
            // The type that a use gives a constant has no answer of its own to compare.
            if (topic == cache.Table.width) return;
            const d = s.r.db.definitions[s.r.facts.below + f.slot / width];
            switch (@as(cache.Topic, @fromBackingInt(@as(@typeInfo(cache.Topic).@"enum".tag_type, @intCast(topic))))) {
                inline else => |t| s.k.steps.items[f.step].digest = s.walks[lane].of(t, d) catch
                    return s.failed.store(true, .monotonic),
            }
        }
    };
};

fn ask(q: *Database.Worker, d: Def, comptime topic: cache.Topic) !void {
    _ = switch (topic) {
        .scalar => try constant.written(q, d),
        // Another question may have given it a type meanwhile, which `typeOf` takes without one of its own.
        .typeOf => (try cache.ask(q, d, .typeOf, @import("items/lower.zig").typeOf)).*,
        .contracts => try @import("flow/contracts.zig").ask(q, d),
        else => try @field(Database.Worker, @tagName(topic))(q, d),
    };
}

/// Digests of the answers in the table.
const Answers = struct {
    q: *Database.Worker,
    walk: digest.Walk(digest.Quick, Names),

    const Names = struct {
        facts: *const Facts,

        pub fn definition(n: Names, d: Def) error{OutOfMemory}!u128 {
            return if (d == Def.none) 0 else n.facts.name(d);
        }
    };

    fn init(a: A, r: *const Reuse, q: *Database.Worker) Answers {
        return .{ .q = q, .walk = .{ .a = a, .ts = q.types, .text = q.db.symbols, .names = .{ .facts = &r.facts } } };
    }

    /// Zero for an answer that cannot be compared.
    fn of(w: *Answers, comptime topic: cache.Topic, d: Def) A.Error!u128 {
        if (cache.Answer(topic) == @import("types/query.zig").Stored) return 0;
        const db = w.q.db;
        const x = db.memo.clean(topic, db.position(d)) orelse return 0;
        var h: digest.Quick = .{};
        w.walk.value(&h, x.*) catch |err| return switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            error.TypeTooDeep, error.GapCrateIdentity => 0,
        };
        return h.end();
    }
};

/// Puts what the kept questions read, old and new, into one graph. Where an old one has most of it (`on`), all of that
/// keeps its number, and what is new comes after it. What nothing reads any more stays there too, until there is so
/// much of it that all others are copied.
const Keep = struct {
    a: A,
    r: *const Reuse,
    lanes: []const *const Reads,
    names: List(u128) = .empty,
    positions: List(u32) = .empty,
    facts: List(Fact) = .empty,
    buckets: List(Bucket) = .empty,
    steps: List(Step) = .empty,
    units: List(Unit) = .empty,
    nodes: List(Node) = .empty,
    edges: List(Vertex) = .empty,
    pieces: List(Piece) = .empty,
    text: List(u8) = .empty,
    /// Steps whose answers this run made.
    fresh: List(struct { slot: u32, step: u32 }) = .empty,
    /// Steps to give their `from`.
    work: List(Work) = .empty,
    /// The nodes, by what they read. Lanes ask the same questions, and one asks some again.
    known: std.HashMapUnmanaged(u32, void, Closed, std.hash_map.default_max_load_percentage) = .empty,
    /// The node that is made and those around it, and what they read so far.
    open: List(Open) = .empty,
    pending: List(Vertex) = .empty,
    /// Where each thing stands in the new graph, or `none`: definitions by position, facts by position and part,
    /// steps by slot, buckets by their number in the lane or in the old graph. For a node there, as `Place`, what says
    /// the same.
    name_at: []u32,
    fact_at: []u32,
    step_at: []u32,
    lane_node: [][]u32,
    lane_bucket: [][]u32,
    olds: []Old,
    /// The one of `olds` that is in the lists above as it was, and how many edges and names were not on top of another.
    on: ?usize = null,
    whole: usize = 0,
    bucket_at: IdMap(u128, u32) = .empty,
    /// By slot: the lane that made the answer, and the place in its `steps`.
    made: []Made,

    const none = math.maxInt(u32);
    const Old = struct { r: *const Reuse, node: []u32, bucket: []u32 };
    const Before = struct { of: u32, at: u32 };
    const Made = struct { lane: u32 = none, at: u32 = 0 };
    const Work = union(enum) {
        step: struct { slot: u32, to: u32 },
        old_step: struct { of: u32, from: u32, to: u32 },
    };
    /// A node of a lane or of an old graph.
    const From = union(enum) { lane: struct { lane: u32, node: u32 }, old: struct { of: u32, node: u32 } };
    /// `edge` is the next one to look at, and `first` a place in `pending`. It has an `id` once something inside it
    /// reads it.
    const Open = struct { from: From, edge: u32 = 0, first: u32, id: u32 = none };
    /// A `Vertex`, or a place in `open`, or `none`.
    const Place = struct {
        const open_bits: u32 = 6 << 29;
        const last_kind = @typeInfo(Kind).@"enum".field_names.len - 1;
        comptime {
            std.debug.assert(last_kind < 6 and @bitOffsetOf(Vertex, "kind") == 29);
        }

        fn opened(at: u32) ?u32 {
            return if (at != none and at >= open_bits) at - open_bits else null;
        }
    };
    const Closed = struct {
        k: *const Keep,

        pub fn hash(c: Closed, id: u32) u64 {
            return Listed.hash(.{ .k = c.k }, c.k.edgesOf(id));
        }

        pub fn eql(_: Closed, x: u32, y: u32) bool {
            return x == y;
        }
    };
    const Listed = struct {
        k: *const Keep,

        pub fn hash(_: Listed, list: []const Vertex) u64 {
            return std.hash.Wyhash.hash(0, mem.sliceAsBytes(list));
        }

        pub fn eql(c: Listed, list: []const Vertex, id: u32) bool {
            return mem.eql(u32, @ptrCast(list), @ptrCast(c.k.edgesOf(id)));
        }
    };

    fn blank(a: A, n: usize) A.Error![]u32 {
        const out = try a.alloc(u32, n);
        @memset(out, none);
        return out;
    }

    /// All of `olds` are about the same crates.
    fn init(a: A, olds: []const *const Reuse, lanes: []const *const Reads) A.Error!Keep {
        const r = olds[0];
        const count = r.facts.names.len;
        const made = try a.alloc(Made, count * width);
        @memset(made, .{});
        const nodes = try a.alloc([]u32, lanes.len);
        const buckets = try a.alloc([]u32, lanes.len);
        for (lanes, nodes, buckets, 0..) |l, *n, *b, lane| {
            n.* = try blank(a, l.nodes.items.len);
            b.* = try blank(a, l.buckets.count());
            // One that is given twice says the same twice.
            for (l.steps.items, 0..) |s, i| made[s.slot] = .{ .lane = @intCast(lane), .at = @intCast(i) };
        }
        var k: Keep = .{
            .a = a,
            .r = r,
            .lanes = lanes,
            .name_at = try blank(a, count),
            .fact_at = try blank(a, count * facts_mod.parts),
            .step_at = try blank(a, count * width),
            .lane_node = nodes,
            .lane_bucket = buckets,
            .olds = try a.alloc(Old, olds.len),
            .made = made,
        };
        for (k.olds, olds) |*to, from| {
            to.* = .{
                .r = from,
                .node = try blank(a, from.old.nodes.len),
                .bucket = try blank(a, from.old.buckets.len),
            };
        }
        // Most edits leave a graph of about the old size.
        const old = &r.old;
        try k.names.ensureTotalCapacity(a, old.names.len + old.names.len / 8);
        try k.positions.ensureTotalCapacity(a, old.names.len + old.names.len / 8);
        try k.facts.ensureTotalCapacity(a, old.facts.len + old.facts.len / 8);
        try k.buckets.ensureTotalCapacity(a, old.buckets.len + old.buckets.len / 8);
        try k.steps.ensureTotalCapacity(a, old.steps.len + old.steps.len / 8);
        try k.units.ensureTotalCapacity(a, old.units.len + old.units.len / 8);
        try k.nodes.ensureTotalCapacity(a, old.nodes.len + old.nodes.len / 8);
        try k.edges.ensureTotalCapacity(a, old.edges.len + old.edges.len / 8);
        try k.work.ensureTotalCapacity(a, old.steps.len);
        try k.facts.append(a, .{ .digest = 0, .what = none });
        return k;
    }

    /// The same, on top of the one of `olds` that has most.
    fn over(a: A, olds: []const *const Reuse, lanes: []const *const Reads) !Keep {
        var on: usize = 0;
        for (olds, 0..) |r, i| {
            if (r.old.edges.len > olds[on].old.edges.len) on = i;
        }
        const r = olds[on];
        const g = &r.old;
        const all = g.edges.len + g.names.len;
        if (g.facts.len <= 1 or g.grown > all / 4) return .init(a, olds, lanes);
        var k: Keep = try .init(a, olds, lanes);
        k.on = on;
        k.whole = all - @as(usize, @intCast(g.grown));
        k.facts.clearRetainingCapacity();
        inline for (.{ "names", "facts", "buckets", "steps", "nodes", "edges" }) |column| {
            @field(k, column).appendSliceAssumeCapacity(@field(g, column));
        }
        // What was gone then has no place now.
        k.positions.appendSliceAssumeCapacity(r.places);
        for (r.places, 0..) |place, i| {
            if (place != Reuse.gone) {
                k.name_at[place] = @intCast(i);
            }
        }
        for (k.facts.items[1..], 1..) |*x, i| {
            const place = r.places[x.what / 4];
            x.digest = r.factOf(x.what);
            if (place != Reuse.gone) k.fact_at[place * facts_mod.parts + x.what % 4] = @intCast(i);
        }
        try k.bucket_at.ensureTotalCapacity(a, @intCast(g.buckets.len));
        for (k.buckets.items, 0..) |*x, i| {
            x.digest = k.r.buckets.get(x.name) orelse 0;
            k.bucket_at.putAssumeCapacity(x.name, @intCast(i));
        }
        for (g.steps, 0..) |x, i| {
            const place = r.places[x.what / width];
            if (place == Reuse.gone) continue;
            const slot = place * width + x.what % width;
            const made_now = k.made[slot].lane != none;
            // One that is another now, and that nobody asked for, is read by nothing that holds.
            if (!made_now and r.red.isSet(Reuse.flat(g, .{ .kind = .step, .index = @intCast(i) }))) continue;
            k.step_at[slot] = @intCast(i);
            if (made_now) try k.renew(@intCast(slot), @intCast(i));
        }
        return k;
    }

    fn renew(k: *Keep, slot: u32, at: u32) A.Error!void {
        k.steps.items[at].digest = 0;
        try k.fresh.append(k.a, .{ .slot = slot, .step = at });
        try k.work.append(k.a, .{ .step = .{ .slot = slot, .to = at } });
    }

    /// Without who reads what.
    fn graph(k: *const Keep) Graph {
        var out: Graph = .{};
        inline for (Graph.columns) |column| {
            if (@hasField(Keep, column)) {
                @field(out, column) = @field(k, column).items;
            }
        }
        if (k.on != null) out.grown = k.edges.items.len + k.names.items.len - k.whole;
        return out;
    }

    fn name(k: *Keep, position: usize) A.Error!u32 {
        const at = &k.name_at[position];
        if (at.* == none) {
            at.* = @intCast(k.names.items.len);
            try k.names.append(k.a, k.r.facts.names[position]);
            try k.positions.append(k.a, @intCast(position));
        }
        return at.*;
    }

    fn unit(k: *Keep, position: usize, question: reads.Ask, from: Vertex) A.Error!void {
        try k.units.append(k.a, .{ .what = try k.name(position) * 4 + @backingInt(question), .from = from });
    }

    fn piece(k: *Keep, called: u128, from: Vertex, text: S) A.Error!void {
        if (k.text.items.len + text.len > math.maxInt(u32)) return error.OutOfMemory;
        try k.pieces.append(k.a, .{
            .name = called,
            .from = from,
            .start = @intCast(k.text.items.len),
            .len = @intCast(text.len),
        });
        try k.text.appendSlice(k.a, text);
    }

    fn fact(k: *Keep, position: usize, part: usize) A.Error!Vertex {
        const i = position * facts_mod.parts + part;
        const at = &k.fact_at[i];
        if (at.* == none) {
            at.* = @intCast(k.facts.items.len);
            try k.facts.append(k.a, .{
                .digest = k.r.facts.digests[i],
                .what = @intCast(try k.name(position) * 4 + part),
            });
        }
        return .{ .kind = .fact, .index = @intCast(at.*) };
    }

    fn bucket(k: *Keep, at: *u32, called: u128) A.Error!Vertex {
        if (at.* == none) {
            const slot = try k.bucket_at.getOrPut(k.a, called);
            if (!slot.found_existing) {
                slot.value_ptr.* = @intCast(k.buckets.items.len);
                try k.buckets.append(k.a, .{ .name = called, .digest = k.r.buckets.get(called) orelse 0 });
            }
            at.* = slot.value_ptr.*;
        }
        return .{ .kind = .bucket, .index = @intCast(at.*) };
    }

    fn edgesOf(k: *const Keep, id: u32) []const Vertex {
        const n = k.nodes.items[id];
        return k.edges.items[n.start..][0..n.len];
    }

    fn placeOf(k: *const Keep, from: From) *u32 {
        return switch (from) {
            .lane => |x| &k.lane_node[x.lane][x.node],
            .old => |x| &k.olds[x.of].node[x.node],
        };
    }

    fn enter(k: *Keep, from: From) A.Error!void {
        k.placeOf(from).* = Place.open_bits + math.cast(u29, k.open.items.len).?;
        try k.open.append(k.a, .{ .from = from, .first = @intCast(k.pending.items.len) });
    }

    /// What says the same as a node of a lane or of an old graph. What it reads is made before it, and one that reads
    /// what another does is that one.
    fn node(k: *Keep, from: From) (A.Error || error{StaleRead})!Vertex {
        const place = k.placeOf(from);
        if (place.* == none) {
            std.debug.assert(k.open.items.len == 0);
            try k.enter(from);
            while (k.open.items.len != 0) try k.advance();
        }
        return @bitCast(place.*);
    }

    /// Takes one edge of the innermost open node, or opens what that leads to, or closes the node.
    fn advance(k: *Keep) !void {
        const top = &k.open.items[k.open.items.len - 1];
        const to: union(enum) { vertex: Vertex, node: From } = switch (top.from) {
            .lane => |x| blk: {
                const list = k.lanes[x.lane].of(@intCast(x.node));
                if (top.edge == list.len) return k.close();
                const ref = k.lanes[x.lane].plain(list[top.edge]);
                break :blk if (ref.kind == .node and ref != reads.Ref.none)
                    .{ .node = .{ .lane = .{ .lane = x.lane, .node = ref.index } } }
                else
                    .{ .vertex = try k.now(x.lane, ref) };
            },
            .old => |x| blk: {
                const g = &k.olds[x.of].r.old;
                const n = g.nodes[x.node];
                if (top.edge == n.len) return k.close();
                const v = g.edges[n.start..][top.edge];
                break :blk if (v.kind == .node)
                    .{ .node = .{ .old = .{ .of = x.of, .node = v.index } } }
                else
                    .{ .vertex = try k.before(x.of, v) };
            },
        };
        const v: Vertex = switch (to) {
            .vertex => |v| v,
            .node => |from| blk: {
                const at = k.placeOf(from).*;
                if (at == none) return k.enter(from);
                break :blk if (Place.opened(at)) |i|
                    .{ .kind = .node, .index = @intCast(try k.named(i)) }
                else
                    @bitCast(at);
            },
        };
        top.edge += 1;
        if (v != Vertex.nothing) try k.pending.append(k.a, v);
    }

    /// The number of an open node.
    fn named(k: *Keep, i: u32) A.Error!u32 {
        const x = &k.open.items[i];
        if (x.id == none) x.id = try k.added(.{ .start = 0, .len = 0 });
        return x.id;
    }

    fn added(k: *Keep, n: Node) A.Error!u32 {
        if (k.nodes.items.len >= math.maxInt(u29) or k.edges.items.len > math.maxInt(u29)) return error.OutOfMemory;
        try k.nodes.append(k.a, n);
        return @intCast(k.nodes.items.len - 1);
    }

    fn close(k: *Keep) A.Error!void {
        const x = k.open.pop().?;
        const list = k.pending.items[x.first..];
        defer k.pending.shrinkRetainingCapacity(x.first);
        const sorted = distinct(list);
        const v: Vertex = if (x.id == none) try k.reading(sorted) else blk: {
            k.nodes.items[x.id] = .{ .start = @intCast(k.edges.items.len), .len = @intCast(sorted.len) };
            try k.edges.appendSlice(k.a, sorted);
            break :blk .{ .kind = .node, .index = @intCast(x.id) };
        };
        k.placeOf(x.from).* = @bitCast(v);
    }

    /// What reads just these, which are sorted.
    fn reading(k: *Keep, sorted: []const Vertex) A.Error!Vertex {
        if (sorted.len == 0) return .nothing;
        if (sorted.len == 1) return sorted[0];
        const slot = try k.known.getOrPutContextAdapted(k.a, sorted, Listed{ .k = k }, .{ .k = k });
        if (!slot.found_existing) {
            slot.key_ptr.* = try k.added(.{ .start = @intCast(k.edges.items.len), .len = @intCast(sorted.len) });
            try k.edges.appendSlice(k.a, sorted);
        }
        return .{ .kind = .node, .index = @intCast(slot.key_ptr.*) };
    }

    fn both(k: *Keep, x: Vertex, y: Vertex) A.Error!Vertex {
        if (x == Vertex.nothing) return y;
        if (y == Vertex.nothing) return x;
        var list = [_]Vertex{ x, y };
        return k.reading(distinct(&list));
    }

    /// Each of `list` once, in an order that says nothing of who asked first.
    fn distinct(list: []Vertex) []const Vertex {
        const all: []u32 = @ptrCast(list);
        Reuse.ordered(all);
        var n: usize = 0;
        for (all, 0..) |x, i| {
            if (i == 0 or x != all[n - 1]) {
                all[n] = x;
                n += 1;
            }
        }
        return list[0..n];
    }

    /// An answer that this run made is taken before an old one, which can hold and still have read other things.
    fn step(k: *Keep, slot: u32, old: ?Before) A.Error!Vertex {
        const at = &k.step_at[slot];
        if (at.* == none) {
            const fresh = k.made[slot].lane != none;
            // Nobody made it or its maker met a fault, so the question that led here says that too.
            if (!fresh and old == null) return .faulty;
            at.* = @intCast(k.steps.items.len);
            try k.steps.append(k.a, .{
                .digest = if (fresh) 0 else k.olds[old.?.of].r.old.steps[old.?.at].digest,
                .what = @intCast(try k.name(slot / width) * width + slot % width),
                .from = .nothing,
            });
            if (fresh) {
                try k.renew(slot, at.*);
            } else {
                try k.work.append(k.a, .{ .old_step = .{ .of = old.?.of, .from = old.?.at, .to = at.* } });
            }
        }
        return .{ .kind = .step, .index = @intCast(at.*) };
    }

    /// Something that `lane` read.
    fn now(k: *Keep, lane: usize, given: reads.Ref) (A.Error || error{StaleRead})!Vertex {
        const ref = k.lanes[lane].plain(given);
        if (ref == reads.Ref.none) return .nothing;
        if (ref == reads.Ref.faulty) return .faulty;
        return switch (ref.kind) {
            .node => k.node(.{ .lane = .{ .lane = @intCast(lane), .node = ref.index } }),
            .step => k.step(ref.index, null),
            .fact => k.fact((ref.index - 1) / facts_mod.parts, (ref.index - 1) % facts_mod.parts),
            .bucket => k.bucket(
                &k.lane_bucket[lane][ref.index],
                k.r.facts.bucketName(k.lanes[lane].buckets.keys()[ref.index]),
            ),
        };
    }

    /// Something of the old graph that holds, so that all it read is still there.
    fn before(k: *Keep, n: usize, v: Vertex) (A.Error || error{StaleRead})!Vertex {
        if (v == Vertex.nothing) return v;
        const old = k.olds[n];
        const g = &old.r.old;
        const places = old.r.places;
        if (k.on == n) return if (old.r.red.isSet(Reuse.flat(g, v))) error.StaleRead else v;
        switch (v.kind) {
            .fact => {
                const what = g.facts[v.index].what;
                if (v.index == 0 or places[what / 4] == Reuse.gone) return error.StaleRead;
                return k.fact(places[what / 4], what % 4);
            },
            .bucket => return k.bucket(&old.bucket[v.index], g.buckets[v.index].name),
            .node => return k.node(.{ .old = .{ .of = @intCast(n), .node = v.index } }),
            .step => {
                const what = g.steps[v.index].what;
                if (places[what / width] == Reuse.gone) return error.StaleRead;
                return k.step(@intCast(places[what / width] * width + what % width), .{
                    .of = @intCast(n),
                    .at = v.index,
                });
            },
            .unit, .piece => return error.StaleRead,
        }
    }

    fn drain(k: *Keep) !void {
        while (k.work.pop()) |w| switch (w) {
            .step => |x| {
                const m = k.made[x.slot];
                const from = try k.now(m.lane, k.lanes[m.lane].steps.items[m.at].from);
                k.steps.items[x.to].from = from;
            },
            .old_step => |x| {
                const from = try k.before(x.of, k.olds[x.of].r.old.steps[x.from].from);
                k.steps.items[x.to].from = from;
            },
        };
        if (k.edges.items.len > math.maxInt(u29)) return error.OutOfMemory;
        // Only the graph is wanted from here on.
        k.known.clearAndFree(k.a);
        for ([_][]const []u32{ k.lane_node, k.lane_bucket, &.{ k.name_at, k.fact_at, k.step_at } }) |lists| {
            for (lists) |list| k.a.free(list);
        }
        for (k.olds) |old| {
            k.a.free(old.node);
            k.a.free(old.bucket);
        }
        k.lane_node, k.lane_bucket, k.olds = .{ &.{}, &.{}, &.{} };
        k.name_at, k.fact_at, k.step_at = .{ &.{}, &.{}, &.{} };
    }
};

/// Threads that ask some questions about definitions, and what each question read, as the test knows it.
const Asking = struct {
    const count = 6;
    const names: [count]u128 = .{ 1, 2, 3, 4, 5, 6 };
    /// Below `count` a definition, and a question of `reads` after that.
    reads: List(List(u32)) = .empty,
    lanes: [3]Reads,
    /// Whether a question may read itself.
    loops: bool,
    asked: List(struct { lane: usize, question: usize, ref: reads.Ref }) = .empty,

    fn run(s: *Asking, a: A, seed: u64) !void {
        // Two of them ask the same.
        for (&s.lanes, [_]u64{ 0, 0, 1 }, 0..) |*r, other, lane| {
            var random: std.Random.DefaultPrng = .init(seed * 2 + other);
            try s.one(a, r, random.random(), lane);
        }
    }

    fn one(s: *Asking, a: A, r: *Reads, m: std.Random, lane: usize) !void {
        r.* = .{ .a = a, .offsets = &.{ 0, count }, .below = 0, .width = width };
        const first = s.reads.items.len;
        var open: List(usize) = .empty;
        var named: List(reads.Ref) = .empty;
        for (0..60) |i| {
            const last = i >= 50;
            if (open.items.len == 0 or (!last and open.items.len < 6 and m.uintLessThan(u8, 3) == 0)) {
                if (last) break;
                try open.append(a, s.reads.items.len);
                try s.reads.append(a, .empty);
                r.open();
                try named.append(a, if (m.boolean()) r.here() else .none);
                continue;
            }
            const now = open.items[open.items.len - 1];
            if (last or m.uintLessThan(u8, 4) == 0) {
                const ref = r.close();
                if (named.items[now - first] == reads.Ref.none or m.boolean()) named.items[now - first] = ref;
                _ = open.pop();
                r.touch(ref);
                if (open.items.len != 0) {
                    try s.reads.items[open.items[open.items.len - 1]].append(a, @intCast(count + now));
                }
                try s.asked.append(a, .{ .lane = lane, .question = now, .ref = ref });
            } else if (m.boolean()) {
                const d = m.uintLessThan(u32, count);
                r.fact(.{ .crate = 0, .index = @intCast(d) }, .shell);
                try s.reads.items[now].append(a, d);
            } else {
                const other = first + m.uintLessThan(usize, s.reads.items.len - first);
                // One that is open and has no name yet, or that read nothing. One that is open reads itself by this.
                if (named.items[other - first] == reads.Ref.none or
                    (!s.loops and mem.findScalar(usize, open.items, other) != null))
                {
                    continue;
                }
                r.touch(named.items[other - first]);
                try s.reads.items[now].append(a, @intCast(count + other));
            }
        }
        r.finish();
    }

    fn follow(s: *const Asking, a: A, question: usize) ![count]bool {
        const seen = try a.alloc(bool, count + s.reads.items.len);
        @memset(seen, false);
        var queue: List(u32) = .empty;
        try queue.append(a, @intCast(count + question));
        while (queue.pop()) |x| {
            if (seen[x]) continue;
            seen[x] = true;
            if (x >= count) try queue.appendSlice(a, s.reads.items[x - count].items);
        }
        return seen[0..count].*;
    }

    fn led(k: *const Keep, a: A, from: Vertex) ![count]bool {
        var out: [count]bool = @splat(false);
        const seen = try a.alloc(bool, k.nodes.items.len);
        @memset(seen, false);
        var queue: List(Vertex) = .empty;
        try queue.append(a, from);
        while (queue.pop()) |v| {
            if (v == Vertex.nothing) continue;
            if (v.kind == .fact) {
                out[k.positions.items[k.facts.items[v.index].what / 4]] = true;
            } else if (!seen[v.index]) {
                try std.testing.expectEqual(Kind.node, v.kind);
                seen[v.index] = true;
                try queue.appendSlice(a, k.edgesOf(v.index));
            }
        }
        return out;
    }
};

test "rust.reuse the graph of some threads leads to all that was read and to nothing else, also when it is made from an old one" {
    const t = std.testing;
    var nodes: usize = 0;
    for (0..300) |seed| {
        errdefer std.debug.print("seed {d}\n", .{seed});
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var asking: Asking = .{ .lanes = undefined, .loops = seed % 2 == 1 };
        try asking.run(a, seed);
        const digests: [Asking.count * facts_mod.parts]u128 = @splat(0);
        var r: Reuse = .{
            .a = a,
            .backing = a,
            .db = undefined,
            .facts = .{ .db = undefined, .crates = 0, .below = 0, .names = &Asking.names, .digests = &digests },
            .buckets = .empty,
            .key = undefined,
            .holds = .{},
        };
        const lanes: [3]*const Reads = .{ &asking.lanes[0], &asking.lanes[1], &asking.lanes[2] };
        var alone: Keep = try .init(a, &.{&r}, lanes[0..1]);
        var k: Keep = try .init(a, &.{&r}, &lanes);
        for (asking.asked.items) |x| {
            if (x.lane == 0) _ = try alone.now(0, x.ref);
            const v = try k.now(x.lane, x.ref);
            const wants = try asking.follow(a, x.question);
            try t.expectEqual(wants, try Asking.led(&k, a, v));
            try k.units.append(a, .{ .what = 0, .from = v });
            // The second thread asks what the first did. A node that reads itself has its number before it is whole.
            if (x.lane == 1 and !asking.loops) try t.expectEqual(alone.nodes.items.len, k.nodes.items.len);
        }
        nodes += alone.nodes.items.len;

        r.old = k.graph();
        r.places = k.positions.items;
        var again: Keep = try .init(a, &.{&r}, &.{});
        for (k.units.items) |u| {
            try t.expectEqual(try Asking.led(&k, a, u.from), try Asking.led(&again, a, try again.before(0, u.from)));
        }
        try t.expect(again.nodes.items.len <= k.nodes.items.len and again.edges.items.len <= k.edges.items.len);

        // What others read comes on top of that.
        r.red = try .initEmpty(a, Reuse.total(&r.old));
        var others: Asking = .{ .lanes = undefined, .loops = seed % 3 == 1 };
        try others.run(a, seed + 1000);
        var over: Keep = try .over(a, &.{&r}, &.{ &others.lanes[0], &others.lanes[1], &others.lanes[2] });
        try t.expectEqual(r.old.facts.len > 1, over.on != null);
        for (others.asked.items) |x| {
            const v = try over.now(x.lane, x.ref);
            try t.expectEqual(try others.follow(a, x.question), try Asking.led(&over, a, v));
        }
        for (k.units.items) |u| {
            try t.expectEqual(try Asking.led(&k, a, u.from), try Asking.led(&over, a, try over.before(0, u.from)));
        }
    }
    try t.expect(nodes > 300);
}

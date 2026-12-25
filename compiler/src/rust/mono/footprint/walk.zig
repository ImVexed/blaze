//! What each test of a program reaches, from a graph that no longer needs the program: `footprint.zig` makes it once
//! for a program, and whichever tests somebody selects later are walked in it.
const std = @import("std");
const dense = @import("../../../store/dense.zig");
const Team = @import("../../../fast/team.zig").Team;
const Blake3 = std.crypto.hash.Blake3;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;

pub const Key = [16]u8;
/// `outside`: why it has to run every time. Tests of one `group` share memory that one of them can write to, so each
/// may depend on what the others did: all of them pass together, or nobody knows. The key has those of the others. `unread`:
/// it was not walked, because it was not to run. Nothing here says anything about it, and the others are described as
/// they are in a run without it.
pub const Test = struct {
    path: S,
    key: Key,
    outside: ?S,
    fixed: bool = false,
    group: ?u32 = null,
    streams: bool = false,
    unread: bool = false,
};

/// Why a test that nobody asked about has to run.
const not_read = "nobody has looked at what it uses";

/// What one test does to others without memory that they share by name.
pub const Does = packed struct(u8) {
    /// It says what a panic does.
    hooks: bool = false,
    /// It changes the environment.
    sets: bool = false,
    /// It asks for a backtrace, which `passed.zig` allows only where the environment turns it off.
    traces: bool = false,
    native_process: bool = false,
    inode: bool = false,
    metadata: bool = false,
    streams: bool = false,
    _: u1 = 0,

    fn refusal(x: Does) ?S {
        if (x.native_process) return "it can observe a native identifier or the timing of a child";
        if (x.inode) return "it reads an inode number";
        if (x.metadata) return "it reads platform-specific file metadata";
        return null;
    }

    fn add(x: *Does, y: Does) void {
        x.* = @bitCast(@as(u8, @bitCast(x.*)) | @as(u8, @bitCast(y)));
    }
};

/// What a node is besides its content.
pub const Is = packed struct(u16) {
    does: Does = .{},
    /// Where a panic says that it is.
    location: bool = false,
    /// A test can write to it, and another one can read it.
    shared: bool = false,
    /// It reads a `location`.
    looks: bool = false,
    /// A trusted boundary: its edges lead to its implementation, on which only the key depends.
    boundary: bool = false,
    /// It has a row in `outside`.
    outside: bool = false,
    /// Its `own` is there. Only tests that run every time reach it otherwise.
    known: bool = false,
    _: u2 = 0,
};

/// A part of `Graph.text`.
pub const Text = extern struct { at: u32 = 0, len: u32 = 0 };
pub const Named = extern struct { node: u32, text: Text };
pub const Case = extern struct {
    path: Text,
    /// How the harness runs it, such as what panic it expects.
    how: Text,
    /// `none`: the compiler has no code of it.
    node: u32,
    ignored: u32,
};
pub const none = std.math.maxInt(u32);
/// In an edge: the next word is how far into the node it leads.
pub const far = 1 << 31;

/// Functions, then data, thread-locals and imports.
pub const Graph = struct {
    /// By node, all that it says but for what the edges lead to. That has how many edges there are.
    own: []const Key,
    is: []const Is,
    /// By node, where its edges start, and at last where they all end.
    first: []const u32,
    edges: []const u32,
    /// By function, its place in `names`, or 0 for one without a name.
    owners: []const u32,
    names: []const Text,
    /// By number of the node: why it has to run every time, and the name of what is `shared`.
    outside: []const Named,
    shared: []const Named,
    /// None for a program that is not a harness: its `main` is the only one, in a process of its own.
    tests: []const Case,
    /// The harness's functions, or `main`.
    roots: []const u32,
    flags: []const Flags,
    text: []const u8,

    pub const Flags = packed struct(u32) {
        /// A process of its own.
        child: bool = false,
        /// Some code runs before `main`, and what it does is in no test.
        begins: bool = false,
        _: u30 = 0,
    };

    pub fn say(g: *const Graph, t: Text) S {
        return g.text[t.at..][0..t.len];
    }

    fn named(g: *const Graph, list: []const Named, node: u32) S {
        const i = std.sort.binarySearch(Named, list, node, struct {
            fn order(x: u32, y: Named) std.math.Order {
                return std.math.order(x, y.node);
            }
        }.order).?;
        return g.say(list[i].text);
    }

    /// The nodes whose content is in the key of a test: what those tests reach that see no reason to run every time.
    pub fn wanted(g: *const Graph, a: A) ![]const u32 {
        const passed = try a.alloc(bool, g.is.len);
        @memset(passed, false);
        var starts: ArrayList(u32) = .empty;
        if (g.flags[0].child) {
            try starts.appendSlice(a, g.roots);
        } else {
            const in: Into = try .init(a, g);
            var sees: ArrayList(u32) = .empty;
            for (g.outside) |x| {
                if (g.is[x.node].location) continue;
                passed[x.node] = true;
                try sees.append(a, x.node);
            }
            var i: usize = 0;
            while (i < sees.items.len) : (i += 1) {
                for (in.of(sees.items[i])) |from| {
                    if (passed[from]) continue;
                    passed[from] = true;
                    try sees.append(a, from);
                }
            }
            for (g.tests) |case| if (case.node != none and !passed[case.node]) try starts.append(a, case.node);
            @memset(passed, false);
        }
        var out: ArrayList(u32) = .empty;
        for (starts.items) |node| {
            if (passed[node]) continue;
            passed[node] = true;
            try out.append(a, node);
        }
        var i: usize = 0;
        while (i < out.items.len) : (i += 1) {
            var it = g.edgesOf(out.items[i]);
            while (it.next()) |e| {
                if (passed[e.to]) continue;
                passed[e.to] = true;
                try out.append(a, e.to);
            }
        }
        return out.items;
    }

    /// Whether a test sees what the edges of `node` lead to.
    fn open(g: *const Graph, node: u32) bool {
        return !g.is[node].boundary and !g.is[node].location;
    }

    fn edgesOf(g: *const Graph, node: u32) Edges {
        return .{ .rest = g.edges[g.first[node]..g.first[node + 1]] };
    }

    /// By test, whether `runs` has it, or null for all. A walk costs what the test reaches, so the others go without.
    /// `a` has the result, and `backing` what the walks need.
    pub fn describe(g: *const Graph, a: A, backing: A, team: Team, runs: ?[]const bool) ![]Test {
        std.debug.assert(g.flags.len == 1);
        if (runs) |r| std.debug.assert(r.len == g.tests.len);
        var arena: std.heap.ArenaAllocator = .init(backing);
        defer arena.deinit();
        const work = arena.allocator();
        const lanes = try work.alloc(Lane, team.size());
        for (lanes) |*l| l.* = .{ .g = g, .arena = .init(backing) };
        defer for (lanes) |*l| l.arena.deinit();
        if (g.flags[0].child) return g.main(a, &lanes[0]);
        const out = try a.alloc(Test, g.tests.len);
        var all: ArrayList(u32) = .empty;
        for (out, g.tests, 0..) |*to, case, i| {
            to.* = .{ .path = try a.dupe(u8, g.say(case.path)), .key = @splat(0), .outside = null };
            if (runs) |r| {
                if (!r[i]) {
                    to.outside = not_read;
                    to.unread = true;
                    continue;
                }
            }
            if (case.node == none) to.outside = "the compiler has no code of it" else try all.append(work, @intCast(i));
        }
        const found = try work.alloc(anyerror!Walked, all.items.len);
        const Each = struct {
            g: *const Graph,
            sight: ?*const Sight,
            lanes: []Lane,
            all: []const u32,
            found: []anyerror!Walked,

            fn one(x: @This(), lane: usize, i: usize) void {
                x.found[i] = x.of(&x.lanes[lane], x.g.tests[x.all[i]]);
            }

            fn of(x: @This(), l: *Lane, case: Case) !Walked {
                if (x.sight) |s| if (try s.describe(l.arena.allocator(), case.node)) |w| return w;
                return l.walk(case.node, x.g.say(case.path), x.g.say(case.how));
            }
        };
        // A few walks cost less than to look at the whole program once.
        const sight: ?Sight = if (all.items.len <= 4) null else try .init(work, g, team, lanes);
        team.few(found.len, Each{
            .g = g,
            .sight = if (sight) |*s| s else null,
            .lanes = lanes,
            .all = all.items,
            .found = found,
        }, Each.one);
        try g.together(a, work, &lanes[0], out, all.items, found);
        return out;
    }

    /// A fresh process has no shared state with the harness. Its main still has to obey the same limits on unrecorded
    /// observations.
    fn main(g: *const Graph, a: A, lane: *Lane) ![]Test {
        const one = try a.alloc(Test, 1);
        one[0] = .{ .path = "main", .key = @splat(0), .outside = "unknown startup code" };
        if (g.flags[0].begins or g.roots.len == 0) return one;
        const found = try lane.walk(g.roots[0], "main", "");
        one[0] = if (found.outside) |why|
            .{ .path = "main", .key = @splat(0), .outside = try a.dupe(u8, why) }
        else
            .{ .path = "main", .key = found.key, .fixed = true, .outside = null, .streams = found.does.streams };
        return one;
    }

    /// What tests are to each other. `found` is by `walked`, which has numbers of tests.
    fn together(
        g: *const Graph,
        a: A,
        work: A,
        lane: *Lane,
        out: []Test,
        walked: []const u32,
        found: []const anyerror!Walked,
    ) !void {
        // By test, another of its group, or itself.
        const groups = try work.alloc(u32, out.len);
        for (groups, 0..) |*to, i| to.* = @intCast(i);
        // By test, the name of something that it shares.
        const through = try work.alloc(S, out.len);
        @memset(through, "");
        const does = try work.alloc(Does, out.len);
        @memset(does, .{});
        // By node, a test that has it.
        var shared: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        for (walked, found) |i, result| {
            const x = try result;
            const t = &out[i];
            t.key = x.key;
            if (g.tests[i].ignored != 0) {
                // --ignored runs it in the same world, but it cannot affect an ordinary run.
                t.fixed = x.outside == null and !g.flags[0].begins;
                t.outside = "it is ignored";
                continue;
            }
            if (x.outside) |why| t.outside = try a.dupe(u8, why);
            does[i] = x.does;
            for (x.shared) |node| {
                const first = try shared.getOrPut(work, node);
                if (!first.found_existing) first.value_ptr.* = i else {
                    join(groups, first.value_ptr.*, i);
                    for ([_]u32{ first.value_ptr.*, i }) |k| {
                        if (through[k].len == 0) {
                            through[k] = g.named(g.shared, node);
                        }
                    }
                }
            }
        }
        // The harness can also reach a test's shared memory through an allocator.
        if (g.roots.len == 0) return error.MissingMain;
        if (shared.count() != 0) {
            for (try lane.harness()) |node| {
                if (shared.get(node)) |i| {
                    for (out, 0..) |*t, x| {
                        if (find(groups, @intCast(x)) == find(groups, i) and t.outside == null) {
                            t.outside = try fmt.allocPrint(a, "it uses `{s}`, which the harness changes too", .{g.named(
                                g.shared,
                                node,
                            )});
                        }
                    }
                }
            }
        }
        if (g.flags[0].begins) {
            for (out) |*t| {
                if (t.outside == null) {
                    t.outside = "some code of the program runs before `main`";
                }
            }
        }
        for (out, does) |*t, effect| {
            if (t.outside == null) t.fixed = true;
            for ([_]Does{
                .{ .metadata = effect.metadata },
                .{ .inode = effect.inode },
                .{ .native_process = effect.native_process },
            }) |part| {
                if (part.refusal()) |why| {
                    t.outside = if (t.outside) |prior| try fmt.allocPrint(a, "{s}\n  {s}", .{ prior, why }) else why;
                }
            }
        }
        for (does, 0..) |x, i| {
            for (out, does) |*t, y| {
                if (t.outside == null) {
                    if (x.hooks) t.outside = try fmt.allocPrint(a, "{s} says what a panic does", .{out[i].path});
                    if (x.sets and !out[i].fixed and y.traces) {
                        t.outside = try fmt.allocPrint(
                            a,
                            "it asks for a backtrace, and {s} changes the environment",
                            .{out[i].path},
                        );
                    }
                }
            }
        }
        try finish(a, work, out, groups, through);
    }
};

/// By node, where those that lead to it start in `from`, for the edges that a test sees.
const Into = struct {
    first: []const u32,
    from: []const u32,

    fn init(a: A, g: *const Graph) !Into {
        const first = try a.alloc(u32, g.is.len + 1);
        @memset(first, 0);
        for (0..g.is.len) |node| {
            if (!g.open(@intCast(node))) continue;
            var it = g.edgesOf(@intCast(node));
            while (it.next()) |e| first[e.to] += 1;
        }
        // Where each ends. The nodes that lead there go in from its end.
        var sum: u32 = 0;
        for (first) |*x| {
            sum += x.*;
            x.* = sum;
        }
        const from = try a.alloc(u32, sum);
        for (0..g.is.len) |node| {
            if (!g.open(@intCast(node))) continue;
            var it = g.edgesOf(@intCast(node));
            while (it.next()) |e| {
                first[e.to] -= 1;
                from[first[e.to]] = @intCast(node);
            }
        }
        return .{ .first = first, .from = from };
    }

    fn of(in: Into, node: u32) []const u32 {
        return in.from[in.first[node]..in.first[node + 1]];
    }
};

/// What each node sees, found backwards from what is sought. That goes over the edges once for 64 things, however many
/// tests ask. A test that has to run every time needs no walk then, and in a program that has many reasons most do.
const Sight = struct {
    g: *const Graph,
    /// The distinct reasons.
    why: []const S,
    /// 64 of them each.
    reasons: []const Seen,
    /// The bits of `Does`.
    does: Seen,
    /// 64 of `Graph.shared` each.
    shared: []const Seen,

    fn init(a: A, g: *const Graph, team: Team, lanes: []Lane) !Sight {
        var known: std.StringArrayHashMapUnmanaged(void) = .empty;
        var why: ArrayList(Thing) = .empty;
        for (g.outside) |x| {
            if (g.is[x.node].location) continue;
            try why.append(a, .{ .node = x.node, .number = @intCast((try known.getOrPut(a, g.say(x.text))).index) });
        }
        var does: ArrayList(Thing) = .empty;
        for (g.is, 0..) |is, node| {
            if (is.location) continue;
            var bits: u8 = @bitCast(is.does);
            while (bits != 0) : (bits &= bits - 1) {
                try does.append(a, .{ .node = @intCast(node), .number = @ctz(bits) });
            }
        }
        const shared = try a.alloc(Thing, g.shared.len);
        for (shared, g.shared, 0..) |*to, x, i| to.* = .{ .node = x.node, .number = @intCast(i) };
        const in: Into = try .init(a, g);
        const parts = std.math.divCeil(usize, known.count(), 64) catch unreachable;
        const all = try a.alloc(anyerror!Seen, parts + 1 + (std.math.divCeil(usize, shared.len, 64) catch unreachable));
        const Each = struct {
            lanes: []Lane,
            in: Into,
            parts: usize,
            why: []const Thing,
            does: []const Thing,
            shared: []const Thing,
            all: []anyerror!Seen,
        };
        team.few(all.len, Each{
            .lanes = lanes,
            .in = in,
            .parts = parts,
            .why = why.items,
            .does = does.items,
            .shared = shared,
            .all = all,
        }, struct {
            fn one(x: Each, lane: usize, i: usize) void {
                const l = &x.lanes[lane];
                const b = l.arena.allocator();
                x.all[i] = if (i < x.parts)
                    .find(b, l.g, x.in, x.why, i, true)
                else if (i == x.parts)
                    .find(b, l.g, x.in, x.does, 0, false)
                else
                    .find(b, l.g, x.in, x.shared, i - x.parts - 1, false);
            }
        }.one);
        const seen = try a.alloc(Seen, all.len);
        for (seen, all) |*to, x| to.* = try x;
        return .{
            .g = g,
            .why = known.keys(),
            .reasons = seen[0..parts],
            .does = seen[parts],
            .shared = seen[parts + 1 ..],
        };
    }

    /// What `Lane.walk` finds, or null for a test that sees no reason to run every time. Only a walk makes its key.
    fn describe(s: *const Sight, a: A, root: u32) !?Walked {
        const Path = struct {
            why: S,
            nodes: []const u32,
            /// By node but the first, which edge of the one before leads to it.
            turns: []const u32,

            /// In the order in which a walk finds the ends.
            fn less(_: void, x: @This(), y: @This()) bool {
                if (x.turns.len != y.turns.len) return x.turns.len < y.turns.len;
                return std.mem.order(u32, x.turns, y.turns) == .lt;
            }
        };
        var paths: ArrayList(Path) = .empty;
        for (s.reasons, 0..) |*seen, i| {
            var bits = seen.all[root];
            while (bits != 0) : (bits &= bits - 1) {
                const bit: u6 = @intCast(@ctz(bits));
                var left = seen.steps(root, bit);
                const nodes = try a.alloc(u32, left + 1);
                const turns = try a.alloc(u32, left);
                nodes[0] = root;
                for (nodes[1..], nodes[0..left], turns) |*to, at, *turn| {
                    left -= 1;
                    var it = s.g.edgesOf(at);
                    turn.* = 0;
                    to.* = while (it.next()) |e| : (turn.* += 1) {
                        if (seen.all[e.to] & @as(u64, 1) << bit != 0 and seen.steps(e.to, bit) == left) break e.to;
                    } else unreachable;
                }
                try paths.append(a, .{ .why = s.why[64 * i + bit], .nodes = nodes, .turns = turns });
            }
        }
        if (paths.items.len == 0) return null;
        std.mem.sortUnstable(Path, paths.items, {}, Path.less);
        var text: std.Io.Writer.Allocating = .init(a);
        for (paths.items, 0..) |x, i| {
            if (i != 0) text.writer.writeAll("\n  ") catch return error.OutOfMemory;
            s.say(&text.writer, x.why, x.nodes) catch return error.OutOfMemory;
        }
        var shared: ArrayList(u32) = .empty;
        for (s.shared, 0..) |*seen, i| {
            var bits = seen.all[root];
            while (bits != 0) : (bits &= bits - 1) try shared.append(a, s.g.shared[64 * i + @ctz(bits)].node);
        }
        return .{
            .key = @splat(0),
            .outside = text.written(),
            .does = @bitCast(@as(u8, @intCast(s.does.all[root]))),
            .shared = shared.items,
        };
    }

    /// `why`, with the functions that lead from the test to it, the last of them first.
    fn say(s: *const Sight, w: *std.Io.Writer, why: S, nodes: []const u32) std.Io.Writer.Error!void {
        try w.writeAll(why);
        var n: usize = 0;
        var i = nodes.len - 1;
        while (i != 0) : (i -= 1) {
            const at = nodes[i];
            if (at >= s.g.owners.len or s.g.owners[at] == 0) continue;
            if (n == 12) return w.writeAll(" < ..");
            try w.writeAll(if (n == 0) ": " else " < ");
            try w.writeAll(s.g.say(s.g.names[s.g.owners[at]]));
            n += 1;
        }
    }

    const Thing = struct { node: u32, number: u32 };

    /// Which of 64 things each node sees.
    const Seen = struct {
        all: []const u64,
        /// By node, the last of its `news`, or `none`.
        last: []const u32,
        news: []const News,

        /// What a node sees `round` edges away and not nearer.
        const News = struct { things: u64, round: u32, before: u32 };

        fn find(a: A, g: *const Graph, in: Into, things: []const Thing, part: usize, steps_: bool) !Seen {
            const all = try a.alloc(u64, g.is.len);
            @memset(all, 0);
            const last = try a.alloc(u32, if (steps_) g.is.len else 0);
            @memset(last, none);
            var news: ArrayList(News) = .empty;
            // What came to a node in this round, and what will in the next.
            var fresh = try a.alloc(u64, g.is.len);
            var next = try a.alloc(u64, g.is.len);
            @memset(fresh, 0);
            @memset(next, 0);
            var now: ArrayList(u32) = .empty;
            var then: ArrayList(u32) = .empty;
            for (things) |x| {
                if (x.number / 64 != part) continue;
                if (fresh[x.node] == 0) try now.append(a, x.node);
                fresh[x.node] |= @as(u64, 1) << @intCast(x.number % 64);
            }
            var round: u32 = 0;
            while (now.items.len != 0) : (round += 1) {
                for (now.items) |at| {
                    all[at] |= fresh[at];
                    if (!steps_) continue;
                    try news.append(a, .{ .things = fresh[at], .round = round, .before = last[at] });
                    last[at] = @intCast(news.items.len - 1);
                }
                for (now.items) |at| {
                    const bits = fresh[at];
                    fresh[at] = 0;
                    for (in.of(at)) |from| {
                        const new = bits & ~all[from];
                        if (new == 0) continue;
                        if (next[from] == 0) try then.append(a, from);
                        next[from] |= new;
                    }
                }
                now.clearRetainingCapacity();
                std.mem.swap(ArrayList(u32), &now, &then);
                std.mem.swap([]u64, &fresh, &next);
            }
            return .{ .all = all, .last = last, .news = news.items };
        }

        /// How many edges lead from `node` to the nearest thing with this number, which it sees.
        fn steps(s: *const Seen, node: u32, bit: u6) u32 {
            var at = s.news[s.last[node]];
            while (at.things & @as(u64, 1) << bit == 0) at = s.news[at.before];
            return at.round;
        }
    };
};

const Edges = struct {
    rest: []const u32,

    const Edge = struct { to: u32, distance: u32 };

    fn next(e: *Edges) ?Edge {
        if (e.rest.len == 0) return null;
        const to = e.rest[0];
        const long = to & far != 0;
        defer e.rest = e.rest[if (long) 2 else 1..];
        return .{ .to = to & ~@as(u32, far), .distance = if (long) e.rest[1] else 0 };
    }
};

/// Hashes many small things as few large ones.
const Sink = struct {
    h: Blake3 = .init(.{}),
    len: usize = 0,
    buffer: [16 << 10]u8 = undefined,

    fn add(s: *Sink, bytes: S) void {
        if (bytes.len > s.buffer.len - s.len) {
            s.h.update(s.buffer[0..s.len]);
            s.len = 0;
            if (bytes.len > s.buffer.len) return s.h.update(bytes);
        }
        @memcpy(s.buffer[s.len..][0..bytes.len], bytes);
        s.len += bytes.len;
    }

    fn words(s: *Sink, list: anytype) void {
        s.add(dense.bytes(&@as([list.len]u32, list)));
    }

    fn end(s: *Sink) Key {
        s.h.update(s.buffer[0..s.len]);
        var out: Key = undefined;
        s.h.final(&out);
        return out;
    }
};

const Walked = struct { key: Key, outside: ?S, does: Does, shared: []const u32 };

/// The memory of one thread, for one walk after another. What it gives lives as long as `arena`.
const Lane = struct {
    g: *const Graph,
    arena: std.heap.ArenaAllocator,
    round: u32 = 0,
    /// By node, the last walk that found it, and which place it has in that.
    seen: []u32 = &.{},
    number: []u32 = &.{},
    order: ArrayList(u32) = .empty,
    /// By place, who led to it.
    from: ArrayList(u32) = .empty,
    /// Whether `h` lacks the content of a node, so that no key may come of it.
    unknown: bool = false,

    fn begin(l: *Lane) !void {
        const a = l.arena.allocator();
        if (l.round == 0) {
            l.seen = try a.alloc(u32, l.g.own.len);
            @memset(l.seen, 0);
            l.number = try a.alloc(u32, l.g.own.len);
        }
        l.round += 1;
        l.order.clearRetainingCapacity();
        l.from.clearRetainingCapacity();
        l.unknown = false;
    }

    fn content(l: *Lane, h: *Sink, node: u32) void {
        if (!l.g.is[node].known) l.unknown = true;
        h.add(&l.g.own[node]);
    }

    /// Gives `node` the next place if it has none.
    fn find(l: *Lane, node: u32, from: u32) !u32 {
        if (l.seen[node] != l.round) {
            const a = l.arena.allocator();
            l.seen[node] = l.round;
            l.number[node] = @intCast(l.order.items.len);
            try l.order.append(a, node);
            try l.from.append(a, from);
        }
        return l.number[node];
    }

    /// Numbers what `root` reaches in the order in which it is found, which no edit elsewhere changes.
    /// Keep the shortest path to each distinct reason, in discovery order.
    fn walk(l: *Lane, root: u32, path: S, how: S) !Walked {
        const g = l.g;
        const a = l.arena.allocator();
        try l.begin();
        var h: Sink = .{};
        // The path is the seed of the test's world.
        for ([_]S{ path, how }) |s| {
            h.words(.{@as(u32, @intCast(s.len))});
            h.add(s);
        }
        _ = try l.find(root, root);
        var boundaries: ArrayList(u32) = .empty;
        var reasons: std.StringArrayHashMapUnmanaged(S) = .empty;
        var shared: ArrayList(u32) = .empty;
        var out: Walked = .{ .key = @splat(0), .outside = null, .does = .{}, .shared = &.{} };
        var looks = false;
        var i: usize = 0;
        while (i < l.order.items.len) : (i += 1) {
            const at = l.order.items[i];
            const is = g.is[at];
            if (is.shared) try shared.append(a, at);
            if (is.location) {
                h.add("location");
                continue;
            }
            out.does.add(is.does);
            const refusal: ?S = if (is.outside)
                g.named(g.outside, at)
            else if (g.flags[0].child)
                is.does.refusal()
            else
                null;
            if (refusal) |why| {
                const entry = try reasons.getOrPut(a, why);
                if (!entry.found_existing) entry.value_ptr.* = try l.through(why, at);
            }
            if (is.boundary) try boundaries.append(a, at);
            looks = looks or is.looks;
            l.content(&h, at);
            if (!is.boundary) try l.follow(&h, at);
        }
        std.mem.sortUnstable(u32, shared.items, {}, std.sort.asc(u32));
        out.shared = shared.items;
        if (reasons.count() != 0) {
            out.outside = try std.mem.join(a, "\n  ", reasons.values());
            return out;
        }
        const visible = l.order.items.len;
        try l.behind(&h, boundaries.items, visible);
        if (looks) {
            for (l.order.items[0..visible]) |at| {
                if (g.is[at].location) {
                    l.content(&h, at);
                    // The name of the file.
                    var it = g.edgesOf(at);
                    while (it.next()) |e| l.content(&h, e.to);
                }
            }
        }
        if (l.unknown) return error.UnknownFootprint;
        out.key = h.end();
        return out;
    }

    fn follow(l: *Lane, h: *Sink, at: u32) !void {
        var it = l.g.edgesOf(at);
        while (it.next()) |e| h.words(.{ try l.find(e.to, at), e.distance });
    }

    /// Goes on in the implementations, after the visible graph is finished: a helper reached both directly and behind a
    /// boundary must still report its outside effects.
    fn behind(l: *Lane, h: *Sink, boundaries: []const u32, visible: usize) !void {
        for (boundaries) |at| {
            h.words(.{l.number[at]});
            try l.follow(h, at);
        }
        var i = visible;
        while (i < l.order.items.len) : (i += 1) {
            const at = l.order.items[i];
            if (l.g.is[at].location) continue;
            l.content(h, at);
            try l.follow(h, at);
        }
    }

    /// `why`, with the functions that lead from the test to it, the last of them first.
    fn through(l: *Lane, why: S, last: u32) !S {
        var out: std.Io.Writer.Allocating = .init(l.arena.allocator());
        const w = &out.writer;
        w.writeAll(why) catch return error.OutOfMemory;
        var at = last;
        var n: usize = 0;
        while (l.number[at] != 0) : (at = l.from.items[l.number[at]]) {
            if (at >= l.g.owners.len or l.g.owners[at] == 0) continue;
            if (n == 12) {
                w.writeAll(" < ..") catch return error.OutOfMemory;
                break;
            }
            w.writeAll(if (n == 0) ": " else " < ") catch return error.OutOfMemory;
            w.writeAll(l.g.say(l.g.names[l.g.owners[at]])) catch return error.OutOfMemory;
            n += 1;
        }
        return out.written();
    }

    /// What the harness reaches but for the tests, which it calls.
    fn harness(l: *Lane) ![]const u32 {
        try l.begin();
        for (l.g.tests) |case| {
            if (case.node != none) {
                l.seen[case.node] = l.round;
            }
        }
        for (l.g.roots) |root| _ = try l.find(root, root);
        var i: usize = 0;
        while (i < l.order.items.len) : (i += 1) {
            const at = l.order.items[i];
            if (l.g.is[at].boundary) continue;
            var it = l.g.edgesOf(at);
            while (it.next()) |e| _ = try l.find(e.to, at);
        }
        return l.order.items;
    }
};

fn find(groups: []u32, i: u32) u32 {
    var at = i;
    while (groups[at] != at) {
        groups[at] = groups[groups[at]];
        at = groups[at];
    }
    return at;
}

fn join(groups: []u32, x: u32, y: u32) void {
    groups[find(groups, x)] = find(groups, y);
}

/// Gives the tests of a group what each has to know of the others.
fn finish(a: A, work: A, tests: []Test, groups: []u32, through: []const S) !void {
    var all: std.array_hash_map.Auto(u32, ArrayList(u32)) = .empty;
    for (0..tests.len) |i| {
        const slot = try all.getOrPut(work, find(groups, @intCast(i)));
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(work, @intCast(i));
    }
    for (all.values(), 0..) |list, number| {
        if (list.items.len == 1) continue;
        const outside: ?u32 = for (list.items) |i| {
            if (tests[i].outside != null) break i;
        } else null;
        // The tests are in the order of their names.
        var h: Sink = .{};
        for (list.items) |i| {
            h.words(.{@as(u32, @intCast(tests[i].path.len))});
            h.add(tests[i].path);
            h.add(&tests[i].key);
        }
        const sum = h.end();
        for (list.items) |i| {
            const t = &tests[i];
            t.group = @intCast(number);
            if (outside) |o| {
                if (t.outside == null) {
                    t.outside = try fmt.allocPrint(
                        a,
                        "it shares `{s}` with other tests, and one of them, {s}, runs every time",
                        .{ through[i], tests[o].path },
                    );
                }
                continue;
            }
            var own: Sink = .{};
            own.add(&t.key);
            own.add(&sum);
            t.key = own.end();
        }
    }
}

test "footprint what tests see is the same from one pass over the program and from a walk for each" {
    const t = std.testing;
    var prng: std.Random.DefaultPrng = .init(1);
    const random = prng.random();
    const nodes = 300;
    var reasons: usize = 0;
    var keys: usize = 0;
    for (0..60) |round| {
        var arena: std.heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        // More than 64 of each kind, so that they take more than one pass.
        const names = try a.alloc(Text, 101);
        var text: ArrayList(u8) = .empty;
        for (names, 0..) |*to, i| {
            const s = if (i == 0) "" else try fmt.allocPrint(a, "n{d}", .{i});
            to.* = .{ .at = @intCast(text.items.len), .len = @intCast(s.len) };
            try text.appendSlice(a, s);
        }
        const is = try a.alloc(Is, nodes);
        const own = try a.alloc(Key, nodes);
        const first = try a.alloc(u32, nodes + 1);
        const owners = try a.alloc(u32, nodes / 2);
        for (owners) |*o| o.* = random.uintLessThan(u32, @intCast(names.len));
        var edges: ArrayList(u32) = .empty;
        var outside: ArrayList(Named) = .empty;
        var shared: ArrayList(Named) = .empty;
        const dense_ = 1 + round % 4;
        for (is, own, first[0..nodes], 0..) |*x, *key, *from, i| {
            key.* = @splat(0);
            std.mem.writeInt(u32, key[0..4], random.uintLessThan(u32, 50), .little);
            x.* = .{ .known = true };
            const node: u32 = @intCast(i);
            const chance = random.uintLessThan(u32, 40);
            if (chance == 0) x.boundary = true;
            if (chance == 1) x.location = true;
            if (chance == 2) x.does = @bitCast(@as(u8, 1) << random.uintLessThan(u3, 7));
            if (chance == 3) x.looks = true;
            if (random.uintLessThan(u32, 4) == 0) {
                x.shared = true;
                try shared.append(a, .{ .node = node, .text = names[1 + i % 100] });
            }
            // The first rounds have few reasons, so that some tests see none.
            if (!x.boundary and random.uintLessThan(usize, 2 + 2000 / (1 + round * round)) == 0) {
                x.outside = true;
                try outside.append(a, .{ .node = node, .text = names[1 + random.uintLessThan(u32, 100)] });
            }
            from.* = @intCast(edges.items.len);
            for (0..random.uintLessThan(usize, 1 + 2 * dense_)) |_| {
                const to = random.uintLessThan(u32, nodes);
                if (random.boolean()) try edges.appendSlice(a, &.{ to | far, 8 }) else try edges.append(a, to);
            }
        }
        first[nodes] = @intCast(edges.items.len);
        const cases = try a.alloc(Case, 30);
        for (cases, 0..) |*c, i| c.* = .{ .path = names[1 + i], .how = .{}, .node = @intCast(i), .ignored = 0 };
        const g: Graph = .{
            .own = own,
            .is = is,
            .first = first,
            .edges = edges.items,
            .owners = owners,
            .names = names,
            .outside = outside.items,
            .shared = shared.items,
            .tests = cases,
            .roots = &.{0},
            .flags = &.{.{}},
            .text = text.items,
        };
        var lanes = [_]Lane{.{ .g = &g, .arena = .init(t.allocator) }};
        defer lanes[0].arena.deinit();
        const sight: Sight = try .init(a, &g, .{}, &lanes);
        const passed = try a.alloc(bool, nodes);
        @memset(passed, false);
        for (try g.wanted(a)) |node| passed[node] = true;
        for (cases) |case| {
            if (is[case.node].location) continue;
            const want = try lanes[0].walk(case.node, "path", "how");
            const got = try sight.describe(a, case.node);
            if (want.outside == null) {
                keys += 1;
                try t.expectEqual(null, got);
                for (lanes[0].order.items) |node| try t.expect(passed[node]);
                continue;
            }
            reasons += 1;
            try t.expectEqualStrings(want.outside.?, got.?.outside.?);
            try t.expectEqual(want.does, got.?.does);
            try t.expectEqualSlices(u32, want.shared, got.?.shared);
        }
    }
    try t.expect(reasons > 400);
    try t.expect(keys > 400);
}

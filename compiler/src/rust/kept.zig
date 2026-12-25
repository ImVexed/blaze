//! What a build leaves for the next one of the same program: the instances that only this program has, each with all
//! that it was made from. The next build makes again those that read something that changed: `reuse.zig` says which.
//! They lie in two files. The second has what was made since the first was written, so that a build which makes a few
//! does not write all. Where the bytes lie, and what else decides about them, is the caller's.
const std = @import("std");
const ids = @import("ids.zig");
const ty = @import("types/ty.zig");
const ssa = @import("../ir/ssa/mod.zig");
const columns = ssa.columns;
const last = @import("last.zig");
const portable = @import("types/portable.zig");
const digest = @import("types/digest.zig");
const reads = @import("types/reads.zig");
const reuse = @import("reuse.zig");
const said_mod = @import("said.zig");
const record = @import("mono/record.zig");
const defs = @import("names/defs.zig");
const Facts = @import("facts.zig").Facts;
const DB = @import("items/mod.zig").CrateDatabase;
const Team = @import("../fast/team.zig").Team;
const Timer = @import("../accel/platform.zig").Timer;
const IdMap = @import("map.zig").Map;
const Def = ids.Def;
const Record = record.Record;
const Need = record.Need;
const T = ty.Term;
const A = std.mem.Allocator;
const S = []const u8;
const heap = std.heap;
const mem = std.mem;

/// `Need`, where a place in the program's own crates is a node of its item, by `Facts.nodes`.
const Wanted = union(enum) {
    function: Need.Callee,
    demanded: @FieldType(Need, "demanded"),
    address: @FieldType(Need, "address"),
    bounds,
    machine: struct { code: S, alignment: u32, frame: u32, text: [2]u32, signature: ty.FnShape },
    table: @FieldType(Need, "table"),
    routine: @FieldType(Need, "routine"),
    static: @FieldType(Need, "static"),
    personality,
    @"resume",
    end: @FieldType(Need, "end"),
    site: struct { site: @import("code/constants.zig").Site, called: bool },
    own_site: struct { item: Def, node: u32, called: bool },
};
/// The front of the row is the function, by `columns`. At its sites it has the numbers of the program that left the
/// file.
const Written = struct {
    key: T,
    name: S,
    summary: ?record.Summary,
    needs: []const Wanted,
    deepest: u64,
    sites: []const record.Site,
    data: []const record.Datum,
    calls: []const u32,
    pure: []const u32,
    passes: @FieldType(record.Code, "passes"),
    ways: @FieldType(record.Code, "ways"),
    effects: @FieldType(record.Code, "effects"),
    made: bool,
};

pub const Kept = struct {
    a: A,
    backing: A,
    db: *DB,
    team: Team,
    /// Of the first file.
    reuse: reuse.Reuse,
    /// Of the second. Null where there is none, or where it has so much that the first is to be written again.
    since: ?reuse.Reuse = null,
    /// What the lanes of the check read, then `sides`, then `main`.
    checked: []const *const reads.Reads,
    sides: []Side,
    workers: []const *DB.Worker,
    main: reads.Reads,
    lanes: ?[]const *const reads.Reads = null,
    files: [2]?*portable.Record = @splat(null),
    /// By name, old answers that hold: all of them once the program is walked, and before that those that somebody put
    /// here.
    rows: IdMap(u128, From.Held) = .empty,
    /// How many hold.
    held: usize = 0,
    /// By position: see `shape`.
    said: ?[]said_mod.Said = null,
    /// By file, how many instances it has.
    counts: [2]usize = @splat(0),
    /// What the first file is.
    id: reuse.Key = @splat(0),
    /// By file, its `id` and `numbers`.
    heads: [2][2]reuse.Key = @splat(@splat(@splat(0))),
    /// The program that the last build linked, for `last.zig`, and why this one was walked as a new one.
    last: ?*const last.Program = null,
    walked: S = "nobody kept the last program",
    /// The program that this build links, if it had to add something to the last one.
    next: ?last.Program = null,
    /// See `mono.Product.standing`. Where the last program was followed.
    standing: struct { rows: []const u32 = &.{}, numbers: ?*const ssa.Numbers = null } = .{},
    /// Where the last one was followed: a set of those rows of the first file that the program has. `used` has the
    /// others.
    followed: ?[]u8 = null,
    /// The `id` and the `root` of the program that is to be kept.
    numbers: reuse.Key = @splat(0),
    root: reuse.Key = @splat(0),
    /// Those that this build used.
    used: std.ArrayList(Used) = .empty,
    summaries: record.Summaries = .empty,
    /// Instances that could not be kept when the last file was written, and the sum of their names.
    lost: u32 = 0,
    losing: u128 = 0,
    /// The final unit covers the program outside individual instance records.
    /// Its receipt also depends on every instance unit in the same graph.
    program: ?reads.Ref = null,
    positions: bool = false,
    proof: ?reuse.Key = null,
    shared: ?*Shared = null,

    /// Global terms belong to this database. Only the completed program
    /// publishes, so workers of the next one need no lock.
    pub const Shared = struct {
        options: ?record.Options = null,
        entries: IdMap(T, record.Keeper.Found) = .empty,

        pub fn join(s: *Shared, k: *Kept, options: record.Options) void {
            if (s.options) |before| if (!std.meta.eql(before, options)) s.entries.clearRetainingCapacity();
            s.options = options;
            k.shared = s;
        }
    };

    const From = record.From;
    /// `function` is its number in the program.
    pub const Used = struct {
        name: u128,
        key: T,
        record: *const Record,
        from: From,
        numbers: []const u32,
        function: u32,
    };
    pub const Files = [2][]align(16) u8;
    /// `used`: the bytes of a set of those rows of the first file that the program has, in the second.
    const Head = extern struct {
        magic: u64 = 0x35736e69_6f625a42,
        graph: u64,
        used: u64 = 0,
        lost: u32,
        program: u32 = 0,
        /// The sum of the names of the lost ones.
        losing: u128 = 0,
        /// Of what this file says, with the first one where it is the second.
        id: reuse.Key = @splat(0),
        /// The first one that `used` is about.
        beside: reuse.Key = @splat(0),
        /// Whose numbers the functions have: `last.Program.id`, or zeros.
        numbers: reuse.Key = @splat(0),
    };
    /// The parts of one file.
    const Part = struct {
        head: Head,
        graph: []align(16) const u8 = &.{},
        used: []const u8 = &.{},
        rows: []align(8) const u8 = &.{},

        /// How many instances it has. The unit of the program follows them.
        fn count(p: *const Part, r: *const reuse.Reuse) usize {
            return r.old.units.len -| @min(p.head.program, 1);
        }

        fn of(bytes: []align(16) const u8) Part {
            const none: Part = .{ .head = .{ .graph = 0, .lost = 0 } };
            if (bytes.len < start) return none;
            const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
            const rest = bytes[start..];
            if (head.magic != none.head.magic or head.graph > rest.len or head.used > rest.len) return none;
            const to = mem.alignForward(usize, @intCast(head.graph), 16);
            if (to > rest.len or mem.alignForward(usize, @intCast(head.used), 16) > rest.len - to) return none;
            return .{
                .head = head,
                .graph = rest[0..@intCast(head.graph)],
                .used = rest[to..][0..@intCast(head.used)],
                .rows = @alignCast(rest[to + mem.alignForward(usize, @intCast(head.used), 16) ..]),
            };
        }
    };

    /// What one thread needs. Its worker asks what `reuse.zig` compares, and its reads are those of the thread's lane
    /// too.
    pub const Side = struct {
        reads: reads.Reads,
        worker: DB.Worker,
        walk: digest.Walk(digest.Quick, Names),
        arena: heap.ArenaAllocator,
        nodes: IdMap(Def, []const defs.Place) = .empty,

        pub fn name(s: *Side, key: T) A.Error!?u128 {
            return s.walk.term(key) catch |err| switch (err) {
                error.OutOfMemory => |e| e,
                error.TypeTooDeep, error.GapCrateIdentity => null,
            };
        }

        fn nodesOf(s: *Side, facts: *const Facts, item: Def) A.Error![]const defs.Place {
            const slot = try s.nodes.getOrPut(s.arena.allocator(), item);
            if (!slot.found_existing) {
                slot.value_ptr.* = try facts.nodes(s.arena.allocator(), s.arena.allocator(), item);
            }
            return slot.value_ptr.*;
        }
    };
    const Names = struct {
        facts: *const Facts,

        pub fn definition(n: Names, d: Def) error{OutOfMemory}!u128 {
            return if (d == Def.none) 0 else n.facts.name(d);
        }
    };

    /// `bytes` become the memory of the functions that the program takes. `a` can be used by many threads. `past` is
    /// what a check of the same database left, and `key` names all that decides about an instance and is not in the
    /// program's own crates, but for the passes that are left out.
    pub fn open(
        a: A,
        backing: A,
        db: *DB,
        past: ?*const reuse.Past,
        given: portable.Key,
        files: Files,
        team: Team,
    ) !*Kept {
        var key = given;
        const left_out = mem.readInt(u64, key[0..8], .little) ^ @import("../ir/passes.zig").key();
        mem.writeInt(u64, key[0..8], left_out, .little);
        const k = try a.create(Kept);
        k.main = fresh(a, db);
        // A check that found every verdict in its file asked nothing, not even for the index.
        if (!db.indexed) {
            var q = db.worker(a, 0);
            q.reads = &k.main;
            try q.buildIndex();
        }
        const sides = try a.alloc(Side, team.size());
        const workers = try a.alloc(*DB.Worker, sides.len);
        for (sides, workers, 0..) |*s, *w, i| {
            s.* = .{
                .reads = fresh(a, db),
                .worker = db.worker(a, @intCast(i)),
                .walk = undefined,
                .arena = .init(backing),
            };
            s.worker.reads = &s.reads;
            s.worker.query_scratch = backing;
            w.* = &s.worker;
        }
        const first: Part = .of(files[0]);
        const second: Part = .of(files[1]);
        const before = if (past) |p| p.known else null;
        var timer = Timer.start();
        k.* = .{
            .a = a,
            .backing = backing,
            .db = db,
            .team = team,
            .reuse = try .beside(a, backing, db, before, key, first.graph, workers, team),
            .said = if (before) |x| x.said else null,
            .checked = if (past) |p| p.lanes else &.{},
            .sides = sides,
            .workers = workers,
            .main = k.main,
        };
        for (sides) |*s| {
            s.walk = .{
                .a = a,
                .ts = .{ .global = db.types.global },
                .text = db.symbols,
                .names = .{ .facts = &k.reuse.facts },
            };
        }
        k.counts[0] = first.count(&k.reuse);
        k.id = first.head.id;
        timer.lap("kept what holds");
        try k.read(0, first, &k.reuse);
        timer.lap("kept rows");
        if (k.files[0] != null and second.graph.len != 0) {
            const r = try k.reuse.with(second.graph, workers, team);
            k.counts[1] = second.count(&r);
            if (k.counts[1] <= k.counts[0] / 8 + few) {
                k.since = r;
                try k.read(1, second, &k.since.?);
                if (k.files[1] == null) k.since = null;
            }
        }
        timer.lap("kept since");
        k.heads = .{ .{ first.head.id, first.head.numbers }, .{ second.head.id, second.head.numbers } };
        k.proof = k.stands(first, second);
        // Whoever makes one again hears of what went wrong here.
        db.told.clearRetainingCapacity();
        for (sides) |*s| s.worker.faults.clearRetainingCapacity();
        return k;
    }

    const zeros: [16]u8 = @splat(0);
    const start = mem.alignForward(usize, @sizeOf(Head), 16);
    /// So many instances cost less to make again than to look at both files' sizes.
    const few = 64;

    /// The name of the program that left the files, if this one is the same.
    fn stands(k: *const Kept, first: Part, second: Part) ?reuse.Key {
        const part, const r = if (k.since) |*s| .{ second, s } else .{ first, &k.reuse };
        if (part.head.program != 1 or part.head.lost != 0 or k.files[0] == null) return null;
        const n = part.count(r);
        for (0..n) |i| if (r.heldBeside(i) == null) return null;
        if (k.since != null) {
            if (!mem.eql(u8, &second.head.beside, &first.head.id) or second.used.len != setSize(k.counts[0])) {
                return null;
            }
            for (0..k.counts[0]) |i| {
                if (second.used[i / 8] >> @intCast(i % 8) & 1 != 0 and k.reuse.heldBeside(i) == null) return null;
            }
        }
        const layout = r.heldBeside(n) orelse return null;
        return if (layout == k.layoutKey(layout & 1 != 0)) part.head.id else null;
    }

    fn members(set: []const u8) usize {
        var n: usize = 0;
        for (set) |x| n += @popCount(x);
        return n;
    }

    pub fn setSize(n: usize) usize {
        return (n + 7) / 8;
    }

    fn fresh(a: A, db: *const DB) reads.Reads {
        return .{
            .a = a,
            .offsets = db.offsets,
            .below = if (db.base) |b| b.definitions.len else 0,
            .width = reuse.width,
        };
    }

    /// For `mono.Product`.
    pub fn keeper(k: *Kept) !record.Keeper {
        const lanes = try k.a.alloc(*reads.Reads, k.sides.len);
        for (lanes, k.sides) |*to, *s| to.* = &s.reads;
        return .{
            .of = k,
            .first_lane = k.checked.len,
            .positions = &k.positions,
            .lanes = lanes,
            .main = &k.main,
            .expected = k.held,
            .take = take,
            .walk = walk,
            .begin = begin,
            .use = use,
            .follow = follow,
            .summaries = &k.summaries,
            .allocator = k.a,
        };
    }

    /// The numbers of the crates below stay as long as the key is the same.
    fn crates(k: *const Kept) ![]const portable.Key {
        const out = try k.a.alloc(portable.Key, k.reuse.facts.crates);
        for (out, 0..) |*to, i| {
            to.* = @splat(0);
            mem.writeInt(u32, to[0..4], @intCast(i), .little);
        }
        return out;
    }

    fn read(k: *Kept, n: u1, part: Part, r: *const reuse.Reuse) !void {
        if (r.old.units.len == 0) return;
        k.lost = part.head.lost;
        k.losing = part.head.losing;
        var numbers: std.AutoHashMapUnmanaged(portable.Key, u11) = .empty;
        for (try k.crates(), 0..) |x, i| try numbers.put(k.a, x, @intCast(i));
        const file = portable.Record.open(
            k.a,
            part.rows,
            r.key,
            k.db.types,
            k.db.symbols,
            &numbers,
            k.team,
        ) catch |err| switch (err) {
            error.OutOfMemory, error.GapTermSpace => |e| return e,
            // A file that cannot be read has nothing.
            error.TornRecord, error.OutOfStep, error.OtherRecord, error.MissingCrate => return,
        };
        const names = file.find(0, .names) orelse return;
        const each = @divExact(@sizeOf(u128), @sizeOf(u8));
        if (names.front.len % each != 0 or names.front.len / each * @sizeOf(u32) != names.rest.len) return;
        const own = try k.a.alloc(Def, names.front.len / each);
        var find: reuse.Finder = .{ .a = k.backing, .names = k.reuse.facts.names };
        defer find.deinit();
        for (own, 0..) |*d, i| {
            const name = mem.bytesToValue(u128, names.front[i * each ..][0..each]);
            const at = try find.of(name, mem.readInt(u32, names.rest[i * @sizeOf(u32) ..][0..@sizeOf(u32)], .little));
            d.* = if (at == reuse.Finder.gone) .none else k.db.definitions[k.reuse.facts.below + at];
        }
        file.own = own;
        for (0..k.counts[n]) |i| k.held += @intFromBool(r.holdsBeside(i));
        k.files[n] = file;
    }

    pub fn graphOf(k: *const Kept, n: u1) *const reuse.Reuse {
        return if (n == 0) &k.reuse else &k.since.?;
    }

    /// Nobody followed the last program, so each instance is looked for by its name.
    fn walk(of: *anyopaque) anyerror!void {
        const k: *Kept = @ptrCast(@alignCast(of));
        k.rows.clearRetainingCapacity();
        try k.rows.ensureTotalCapacity(k.a, @intCast(k.held));
        for (k.files, k.counts, 0..) |file, count, n| {
            if (file != null) {
                const r = k.graphOf(@intCast(n));
                for (0..count) |i| {
                    if (r.heldBeside(i)) |name| {
                        k.rows.putAssumeCapacity(name, .{ .file = @intCast(n), .row = @intCast(i) });
                    }
                }
            }
        }
    }

    fn follow(
        of: *anyopaque,
        queue: *@import("mono/mod.zig").Queue,
        workers: ?*@import("../fast/work_pool.zig").WorkPool,
    ) anyerror!bool {
        const k: *Kept = @ptrCast(@alignCast(of));
        const program = k.last orelse return false;
        k.walked = try last.follow(k, program, queue, workers) orelse return true;
        return false;
    }

    /// The old instance of `key`, if it holds. Threads ask at once, each with its side.
    fn take(of: *anyopaque, lane: usize, key: T) A.Error!?record.Keeper.Found {
        const k: *const Kept = @ptrCast(@alignCast(of));
        const side = &k.sides[lane];
        if (k.shared) |s| if (s.entries.get(key)) |x| return x;
        const at = k.rows.get(try side.name(key) orelse return null) orelse return null;
        const x = try k.old(side, at) orelse return null;
        return .{ .record = x.record, .from = .{ .held = at } };
    }

    pub const Old = struct { key: T, record: *const Record };

    /// What a row has, also one that no longer holds. Caller locations of the program's own then stand anywhere in
    /// their item. Null where it names something that is gone.
    pub fn old(k: *const Kept, side: *Side, at: From.Held) A.Error!?Old {
        const file = k.files[at.file] orelse return null;
        const holds = k.graphOf(at.file).heldBeside(at.row) != null;
        const row = file.find(at.row, .instance) orelse return null;
        const x = file.one(k.a, Written, row.rest) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else null;
        const needs = try k.a.alloc(Need, x.needs.len);
        for (x.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| .{ .machine = .{
                .code = .{ .code = m.code, .alignment = m.alignment, .frame = m.frame, .text = m.text, .refs = &.{} },
                .signature = m.signature,
            } },
            .site => |s| .{ .site = .{ .site = s.site, .called = s.called } },
            .own_site => |s| blk: {
                const nodes = try side.nodesOf(&k.reuse.facts, s.item);
                if (nodes.len == 0 or holds and s.node >= nodes.len) return null;
                const place = nodes[@min(s.node, nodes.len - 1)];
                const tree = k.db.crates.unkept[s.item.crate].ast(place.buffer);
                break :blk .{ .site = .{
                    .site = .{ .crate = s.item.crate, .origin = .{ .place = place, .token = tree.token(place.node) } },
                    .called = s.called,
                } };
            },
            inline .function, .demanded, .address, .table, .routine, .static, .end => |v, tag| @unionInit(
                Need,
                @tagName(tag),
                v,
            ),
            inline .bounds, .personality, .@"resume" => |_, tag| @unionInit(Need, @tagName(tag), {}),
        };
        if (!mem.isAligned(@intFromPtr(row.front.ptr), columns.alignment)) return null;
        // It is in the bytes that `open` got, and nobody else takes this row.
        var f = columns.over(@alignCast(@constCast(row.front))) orelse return null;
        f.name = x.name;
        const out = try k.a.create(Record);
        out.* = .{
            .needs = needs,
            .deepest = @intCast(x.deepest),
            .result = .{ .code = .{
                .needs = needs,
                .function = f,
                .summary = x.summary,
                .sites = x.sites,
                .data = x.data,
                .calls = x.calls,
                .pure = x.pure,
                .passes = x.passes,
                .ways = x.ways,
                .effects = x.effects,
                .made = x.made,
            } },
        };
        return .{ .key = x.key, .record = out };
    }

    /// The function in a row of a file, without its name.
    pub fn function(k: *const Kept, at: From.Held) ?ssa.Function {
        const row = (k.files[at.file] orelse return null).find(at.row, .instance) orelse return null;
        return columns.over(@alignCast(@constCast(row.front)));
    }

    /// Of all that instance `key` asks the program for and says to its callers, which is the record but for the body
    /// and for where its caller locations stand in their item. Null where a file cannot have it.
    pub fn asks(k: *Kept, key: T, r: *const Record) !?reuse.Key {
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        const a = arena.allocator();
        const c = if (r.result == .code) &(r.result.code orelse return null) else return null;
        const f = &c.function;
        if (f.machine != null) return null;
        const home = k.reuse.facts.home(k.db.types.get(key).fn_def.def);
        const needs = try a.alloc(Wanted, r.needs.len);
        for (r.needs, needs) |from, *to| to.* = switch (from) {
            .site => |s| if (s.site.crate < k.reuse.facts.crates)
                .{ .site = .{ .site = s.site, .called = s.called } }
            else
                .{ .own_site = .{ .item = home, .node = 0, .called = s.called } },
            else => try wanted(from) orelse return null,
        };
        const Asked = struct {
            key: T,
            needs: []const Wanted,
            data: []const record.Datum,
            calls: []const u32,
            pure: []const u32,
            passes: @FieldType(record.Code, "passes"),
            ways: @FieldType(record.Code, "ways"),
            effects: @FieldType(record.Code, "effects"),
            made: bool,
            name: S,
            attrs: u64,
            distinct: u32,
            params: []const ssa.IrType,
            result: ssa.IrType,
            convention: @FieldType(ssa.Function, "convention"),
        };
        const x: Asked = .{
            .key = key,
            .needs = needs,
            .data = c.data,
            .calls = c.calls,
            .pure = c.pure,
            .passes = c.passes,
            .ways = c.ways,
            .effects = c.effects,
            .made = c.made,
            .name = f.name,
            .attrs = @bitCast(f.attrs),
            .distinct = f.param_noalias_mask,
            .params = f.param_types[0..f.param_count],
            .result = f.ret_type,
            .convention = f.convention,
        };
        return k.keyOf(a, Asked, &x);
    }

    /// What a closure is to those who do not have its body. Null where a file cannot have it.
    pub fn says(k: *const Kept, q: *DB.Worker, d: Def) !?reuse.Key {
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        const c = try q.callable(d);
        const Says = struct { kind: @TypeOf(c.kind), regions: u32, sig: T, captures: T, moved: bool };
        return k.keyOf(
            arena.allocator(),
            Says,
            &.{
                .kind = c.kind,
                .regions = c.signature.regions,
                .sig = c.signature.sig,
                .captures = c.captures,
                .moved = c.moved != null,
            },
        );
    }

    /// The same for the same names, whatever the numbers of the definitions and types are.
    fn keyOf(k: *const Kept, a: A, comptime X: type, x: *const X) !?reuse.Key {
        var w = k.writer(a);
        var b = w.bytes(a);
        try b.one(X, x);
        if (w.failed) |err| return if (err == error.OutOfMemory) error.OutOfMemory else null;
        try w.row(0, .instance, &.{ "", b.bytes.items });
        try w.row(0, .names, &.{ "", mem.sliceAsBytes(w.own_names.items) });
        var out: reuse.Key = undefined;
        std.crypto.hash.sha2.Sha256.hash(try w.finish(@splat(0), try k.crates()), &out, .{});
        return out;
    }

    fn writer(k: *const Kept, a: A) portable.Writer {
        return .{
            .a = a,
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{ .offsets = k.db.offsets, .below = k.reuse.facts.below, .names = k.reuse.facts.names },
        };
    }

    /// A need that is no caller location. Null where a file cannot have it.
    fn wanted(from: Need) A.Error!?Wanted {
        return switch (from) {
            .site => unreachable,
            .machine => |m| if (m.code.refs.len != 0)
                null
            else
                .{ .machine = .{
                    .code = m.code.code,
                    .alignment = m.code.alignment,
                    .frame = m.code.frame,
                    .text = m.code.text,
                    .signature = m.signature,
                } },
            inline .function, .demanded, .address, .table, .routine, .static, .end => |v, tag| @unionInit(
                Wanted,
                @tagName(tag),
                v,
            ),
            inline .bounds, .personality, .@"resume" => |_, tag| @unionInit(Wanted, @tagName(tag), {}),
        };
    }

    /// The node of the instance's item where `site` stands, or null for a place in another item, or for a token that is
    /// not the node's own.
    pub fn nodeOf(k: *Kept, item: Def, site: @FieldType(@FieldType(Need, "site"), "site")) !?u32 {
        const place = site.origin.place;
        if (item.crate != site.crate or place.node == .none) return null;
        if (k.db.crates.unkept[site.crate].ast(place.buffer).token(place.node) != site.origin.token) return null;
        return for (try k.sides[0].nodesOf(&k.reuse.facts, item), 0..) |p, i| {
            if (std.meta.eql(p, place)) break @intCast(i);
        } else null;
    }

    /// Who makes an instance reads the item that its caller locations are nodes of.
    fn begin(of: *anyopaque, lane: usize, key: T) void {
        const k: *const Kept = @ptrCast(@alignCast(of));
        const r = &k.sides[lane].reads;
        const item = k.reuse.facts.home(k.db.types.get(key).fn_def.def);
        r.fact(item, .shell);
        r.fact(item, .body);
    }

    /// The program links `r`, which a lane of a side made or `take` found. `numbers` are by its sites, or none.
    pub fn use(
        of: *anyopaque,
        function_: u32,
        key: T,
        r: *const Record,
        from: From,
        numbers: []const u32,
    ) A.Error!void {
        const k: *Kept = @ptrCast(@alignCast(of));
        if (r.result != .code or r.result.code == null) return;
        try k.summaries.put(k.a, key, null);
        // `take` found a kept one by its name.
        const name = switch (from) {
            .held => |at| k.graphOf(at.file).nameBeside(at.row),
            .made => try k.sides[0].name(key) orelse return,
        };
        try k.used.append(k.a, .{
            .name = name,
            .key = key,
            .record = r,
            .from = from,
            .numbers = numbers,
            .function = function_,
        });
    }

    fn write(
        k: *Kept,
        w: *portable.Writer,
        item: u32,
        x: *const Used,
        body: *std.array_list.Aligned(u8, .fromByteUnits(columns.alignment)),
    ) !bool {
        const code = &x.record.result.code.?;
        const f = &code.function;
        if (f.machine != null) return false;
        const needs = try w.a.alloc(Wanted, x.record.needs.len);
        for (x.record.needs, needs) |from, *to| to.* = switch (from) {
            .site => |s| if (s.site.crate < k.reuse.facts.crates)
                .{ .site = .{ .site = s.site, .called = s.called } }
            else blk: {
                const item_of = k.reuse.facts.home(k.db.types.get(x.key).fn_def.def);
                break :blk .{ .own_site = .{
                    .item = item_of,
                    .node = try k.nodeOf(item_of, s.site) orelse return false,
                    .called = s.called,
                } };
            },
            else => try wanted(from) orelse return false,
        };
        const row: Written = .{
            .key = x.key,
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
        };
        var b = w.bytes(w.a);
        try b.one(Written, &row);
        // It names an item that the compiler made up for this run.
        if (w.failed) |err| {
            w.failed = null;
            return if (err == error.OutOfMemory) error.OutOfMemory else false;
        }
        try body.resize(w.a, columns.size(f));
        columns.put(body.items, f);
        var own = columns.over(body.items).?;
        if (x.numbers.len != 0) _ = record.number(&own, code.sites, x.numbers);
        try w.alignTo(columns.alignment);
        try w.row(item, .instance, &.{ body.items, b.bytes.items });
        return true;
    }

    // Facts deliberately ignore numbering and places. A linked program cannot:
    // new definitions may add roots and caller locations carry line and column.
    fn layoutKey(k: *const Kept, positions: bool) u128 {
        const add = ssa.digest.add;
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        const f = &k.reuse.facts;
        add(&h, .{ f.names, positions });
        for (k.db.crates.unkept[f.crates..]) |c| {
            add(&h, .{ c.options.printed, c.sources().len });
            for (c.sources(), 0..) |src, i| {
                const text = c.texts.getPtr(@fromBackingInt(@as(u32, @intCast(i)))) orelse continue;
                add(&h, .{ i, text.file });
                if (!positions) continue;
                add(&h, .{ text.lines, text.rest, text.len });
                if (src.tokens.starts) |starts| {
                    add(&h, starts.len());
                    for (0..starts.len()) |j| add(&h, starts.at(@intCast(j)));
                }
            }
        }
        return mem.readInt(u128, h.finalResult()[0..16], .little) & ~@as(u128, 1) | @intFromBool(positions);
    }

    /// Of all that definitions say to others.
    pub fn shape(k: *Kept) !reuse.Key {
        if (k.said == null) k.said = try said_mod.each(k.a, &k.reuse.facts, k.team);
        return said_mod.sum(k.said.?);
    }

    /// The entry, adapters, effects and test grouping also read declarations
    /// outside the stored instances. Only an ordinary runtime body can be
    /// absent: constants and opaque return types can feed other definitions.
    pub fn watch(k: *Kept, owners: []const Def) void {
        const f = &k.reuse.facts;
        const r = &k.main;
        r.open();
        for (k.db.definitions[f.below..]) |d| {
            if (d == Def.none) continue;
            r.fact(d, .shell);
            r.fact(d, .scope);
            r.fact(d, .children);
            if (said_mod.feeds(f, d)) |item| r.fact(item, .body);
        }
        for (owners) |d| if (!d.isMade() and d.crate >= f.crates) r.fact(f.home(d), .body);
        k.program = r.close();
    }

    pub fn known(k: *Kept) !reuse.Known {
        _ = try k.shape();
        return .{ .facts = k.reuse.facts, .buckets = k.reuse.buckets, .said = k.said.? };
    }

    /// Every lane has ended. Those whose answers the next program of this database finds. An instance from the file is
    /// this program's own memory, so the next one takes it from its own file.
    pub fn finish(k: *Kept, a: A) ![]const *const reads.Reads {
        if (k.shared) |s| {
            for (k.used.items) |x| {
                if (!x.key.isLocal() and x.from == .made) {
                    try s.entries.put(a, x.key, .{ .record = x.record, .from = x.from });
                }
            }
        }
        const lanes = try a.alloc(*const reads.Reads, k.checked.len + k.sides.len + 1);
        @memcpy(lanes[0..k.checked.len], k.checked);
        for (lanes[k.checked.len..][0..k.sides.len], k.sides) |*to, *s| {
            s.reads.finish();
            s.worker.reads = null;
            to.* = &s.reads;
        }
        k.main.finish();
        lanes[lanes.len - 1] = &k.main;
        k.lanes = lanes;
        return lanes;
    }

    /// The file that `save` writes, if the files are not as good as new ones. After the program is made.
    pub fn choice(k: *const Kept) ?u1 {
        var made: usize = 0;
        var names: u128 = 0;
        for (k.used.items) |x| {
            if (x.from == .made) {
                made += 1;
                names +%= x.name;
            }
        }
        const n: u1 = @intFromBool(k.files[0] != null and made <= k.lost + k.held / 8);
        // Those that no file can have are made again by each build.
        return if (n == 1 and made == k.lost and names == k.losing and (k.program == null or k.proof != null))
            null
        else
            n;
    }

    /// `file`, whose `id` this is, is to have `parts`. If it is the first, the second has nothing that it lacks, and `rows`
    /// says by `used` where each instance is in it, or `no_row`.
    pub const Left = struct { file: u1, id: reuse.Key, parts: []const S, rows: ?[]const u32 };

    /// Null where the files are as good as new ones. After `finish`.
    pub fn save(k: *Kept, a: A) !?Left {
        var made: usize = 0;
        var shared: usize = 0;
        for (k.used.items) |x| {
            if (x.from == .made) {
                made += 1;
                shared += @intFromBool(x.from.made.lane < k.checked.len);
            }
        }
        if (@import("../accel/platform.zig").timing()) {
            std.debug.print("instances {d} made {d} shared {d} lost {d}, {s}{s}\n", .{
                if (k.followed) |x| members(x) + k.used.items.len else k.used.items.len,
                made - shared,
                shared,
                k.lost,
                if (k.followed == null) "walked: " else "followed",
                if (k.followed == null) k.walked else "",
            });
        }
        const n = k.choice() orelse return null;
        // Who follows the last program makes few.
        std.debug.assert(n == 1 or k.followed == null);
        k.proof = null;
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        return try k.leave(a, arena.allocator(), n);
    }

    /// The first file with all instances of this program, or the second with those that the first lacks.
    fn leave(k: *Kept, a: A, scratch: A, n: u1) !?Left {
        const lanes = k.lanes.?;
        var chosen: std.ArrayList(*const Used) = .empty;
        const used = try a.alloc(u8, if (n == 1) setSize(k.counts[0]) else 0);
        if (k.followed) |x| @memcpy(used, x) else @memset(used, 0);
        for (k.used.items) |*x| if (n == 1 and x.from == .held and x.from.held.file == 0) {
            const at = x.from.held.row;
            used[at / 8] |= @as(u8, 1) << @intCast(at % 8);
        } else try chosen.append(scratch, x);
        const count = chosen.items.len;
        const program = k.program != null;
        const keep = try scratch.alloc(bool, count + @intFromBool(program));
        const list = try scratch.alloc(reuse.Reuse.Beside, keep.len);
        var w = k.writer(scratch);
        var body: std.array_list.Aligned(u8, .fromByteUnits(columns.alignment)) = .empty;
        for (chosen.items, keep[0..count], list[0..count], 0..) |x, *yes, *to, i| {
            yes.* = try k.write(&w, @intCast(i), x, &body);
            to.* = .{ .name = x.name, .from = switch (x.from) {
                .held => |at| .{ .held = .{ .of = if (n == 1) 0 else at.file, .unit = at.row } },
                .made => |m| .{ .made = .{ .lane = m.lane, .ref = m.ref } },
            } };
        }
        if (program) {
            keep[count] = true;
            list[count] = .{
                .name = k.layoutKey(k.positions),
                .from = .{ .made = .{ .lane = lanes.len - 1, .ref = k.program.? } },
            };
        }
        const written = try scratch.dupe(bool, keep[0..count]);
        // The second file has the reads of its own instances only.
        var since = k.since orelse try k.reuse.with(&.{}, k.workers, k.team);
        const olds: []const *const reuse.Reuse = if (n == 1) &.{&since} else &.{ &k.reuse, &since };
        const r = if (n == 1) &since else &k.reuse;
        const graph = try r.saveBeside(a, olds, list, keep, lanes, k.workers, k.team) orelse return null;
        // A row goes by the number of its unit.
        const placed = try a.alloc(u32, count);
        @memset(placed, last.no_row);
        var row: usize = 0;
        var to: u32 = 0;
        for (written, keep[0..count], placed) |had, yes, *at| {
            if (had) {
                defer row += 1;
                if (!yes) continue;
                w.rows.items[to] = w.rows.items[row];
                w.rows.items[to].item = to;
                at.* = to;
                to += 1;
            }
        }
        std.debug.assert(row == w.rows.items.len);
        w.rows.shrinkRetainingCapacity(to);
        try w.row(0, .names, &.{ mem.sliceAsBytes(w.own_names.items), mem.sliceAsBytes(w.own_positions.items) });
        var head: Head = .{
            .graph = graph.len,
            .used = used.len,
            .lost = 0,
            .program = @intFromBool(program and keep[count]),
            .beside = if (n == 1) k.id else @splat(0),
            .numbers = k.numbers,
        };
        for (keep[0..count], list[0..count]) |yes, x| {
            if (!yes) {
                head.lost += 1;
                head.losing +%= x.name;
            }
        }
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        for ([_]S{ &head.beside, used, graph }) |part| h.update(part);
        h.final(&head.id);
        if (head.program == 1 and head.lost == 0) k.proof = head.id;
        const front = try a.alloc(u8, start);
        @memset(front, 0);
        @memcpy(front[0..@sizeOf(Head)], mem.asBytes(&head));
        const rows = try a.dupe(u8, try w.finish(k.reuse.key, try k.crates()));
        return .{
            .file = n,
            .id = head.id,
            .parts = try a.dupe(S, &.{ front, graph, zeros[0..pad(graph.len)], used, zeros[0..pad(used.len)], rows }),
            .rows = if (n == 0) placed else null,
        };
    }

    fn pad(len: usize) usize {
        return mem.alignForward(usize, len, 16) - len;
    }

    pub fn close(k: *Kept) void {
        for (k.sides) |*s| {
            @import("body/stored.zig").release(&s.worker);
            s.arena.deinit();
        }
    }
};

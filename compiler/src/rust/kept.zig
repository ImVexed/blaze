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
const Rows = @import("rows.zig").Rows;
const codes = @import("codes.zig");
const said_mod = @import("said.zig");
const Event = @import("code/requests.zig").Event;
const record = @import("mono/record.zig");
const mono = @import("mono/mod.zig");
const defs = @import("names/defs.zig");
const Facts = @import("facts.zig").Facts;
const DB = @import("items/mod.zig").CrateDatabase;
const Team = @import("../fast/team.zig").Team;
const Sink = @import("../fast/sink.zig").Sink;
const Timer = @import("../accel/platform.zig").Timer;
const IdMap = @import("map.zig").Map;
const Def = ids.Def;
const Record = record.Record;
const Beside = reuse.Reuse.Beside;
const Need = record.Need;
const T = ty.Term;
const A = std.mem.Allocator;
const S = []const u8;
const heap = std.heap;
const mem = std.mem;
const ArrayList = std.ArrayList;

/// `Need`, where a place in the program's own crates is a node of its item, by `Facts.nodes`.
pub const Wanted = union(enum) {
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
/// The code is elsewhere in the file: see `codes.zig`. At its sites it has the numbers of the program that left the
/// file.
pub const Written = struct {
    /// It is a value of its own, since it can be there still where the others name what is gone.
    key: T,
    of: Of,

    pub fn put(x: *const Written, b: *portable.Writer.Bytes) !void {
        try b.one(T, &x.key);
        try b.one(Of, &x.of);
    }
};
pub const Of = struct {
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
    /// See `rows.zig`. The files are the same for any number.
    at_once: usize = @import("rows.zig").at_once,
    /// Of the first file.
    reuse: reuse.Reuse,
    /// Of the second. Null where there is none.
    since: ?reuse.Reuse = null,
    /// What the lanes of the check read, then `sides`, then `main`.
    checked: []const *const reads.Reads,
    sides: []Side,
    workers: []const *DB.Worker,
    main: reads.Reads,
    lanes: ?[]const *const reads.Reads = null,
    files: [2]?*portable.Record = @splat(null),
    codes: [2]codes.Codes = @splat(.{}),
    /// By name, old answers that hold: all of them once the program is walked, and before that those that somebody put
    /// here.
    rows: IdMap(u128, From.Held) = .empty,
    /// How many hold.
    held: usize = 0,
    /// By position: see `shape`.
    said: ?[]said_mod.Said = null,
    /// By file, how many instances it has.
    counts: [2]usize = @splat(0),
    /// What the first file is, and its `Head.rows`.
    id: reuse.Key = @splat(0),
    rows_id: reuse.Key = @splat(0),
    /// By file, which `Parts` it has.
    parts_of: [2]u16 = @splat(Parts.nothing),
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
    used: ArrayList(Used) = .empty,
    /// How many of them it made, and how many are not in the first file.
    made: usize = 0,
    apart: usize = 0,
    /// Set by whoever has a file for `save` before the program is made.
    early: ?codes.Early = null,
    /// How many of `used` the walk has put into that file, and how long their code is there.
    settled: usize = 0,
    wrote: u64 = 0,
    /// Instances that this build made since then and that are not in `used`, because no file can name them.
    nameless: ArrayList(*const Record) = .empty,
    summaries: record.Summaries = .empty,
    /// Instances that could not be kept when the last file was written, and the sum of their names.
    lost: u32 = 0,
    losing: u128 = 0,
    /// The unit after the instances covers the rest of the program.
    /// Its receipt also depends on every instance unit in the same graph.
    program: ?reads.Ref = null,
    /// What the parts read that this build made and that are no instances. Null for none.
    parts: ?reads.Ref = null,
    /// Whether the parts other than the separately recorded data still hold.
    parts_hold: bool = false,
    data_reads: IdMap(Event, reads.Ref) = .empty,
    /// The units between the program and its other parts name data pieces and function addresses.
    data_start: [2]usize = @splat(0),
    stale_data: IdMap(Event, void) = .empty,
    positions: bool = false,
    proof: ?reuse.Key = null,
    /// A layout that needs the last program to say which files its callers are in.
    pending: ?struct { id: reuse.Key, layout: u128 } = null,
    callers: []const last.Program.File = &.{},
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
        /// Where its code is in the new file, if the walk put it there.
        place: ?codes.Extent = null,
        /// Its row of the first file says all this too, so it stays the same row of a new one.
        stays: bool = false,
    };
    pub const Files = [2][]align(16) u8;
    /// `used`: the bytes of a set of those rows of the first file that the program has, in the second.
    const Head = extern struct {
        magic: u64 = 0x3a736e69_6f625a42,
        code: u64 = 0,
        graph: u64,
        used: u64 = 0,
        /// One extent per instance, empty for a row without code.
        places: u64 = 0,
        lost: u32,
        program: u16 = 0,
        /// `Parts`. Their unit is the last one.
        parts: u16 = 0,
        /// The sum of the names of the lost ones.
        losing: u128 = 0,
        /// Of what this file says, with the first one where it is the second.
        id: reuse.Key = @splat(0),
        /// The first one that `used` is about.
        beside: reuse.Key = @splat(0),
        /// Whose numbers the functions have: `last.Program.id`, or zeros.
        numbers: reuse.Key = @splat(0),
        /// Two first files with the same one have the same code in each row that is in both.
        rows: reuse.Key = @splat(0),
    };
    /// What a file says of the parts that the program made for itself.
    const Parts = struct {
        const nothing = 0;
        /// What they read.
        const all = 1;
        /// What those read that are new since the first file.
        const more = 2;
    };
    /// The parts of one file.
    pub const Part = struct {
        head: Head,
        code: []align(16) const u8 = &.{},
        graph: []align(16) const u8 = &.{},
        used: S = &.{},
        places: []const codes.Extent = &.{},
        rows: []align(8) const u8 = &.{},

        fn partsHold(p: *const Part, r: *const reuse.Reuse) bool {
            const n = r.old.units.len;
            return p.head.parts != Parts.nothing and n != 0 and r.holdsBeside(n - 1);
        }

        pub fn of(bytes: []align(16) const u8) Part {
            const none: Part = .{ .head = .{ .graph = 0, .lost = 0 } };
            if (bytes.len < start) return none;
            const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
            if (head.magic != none.head.magic) return none;
            var it: Cut = .{ .rest = bytes[start..] };
            const code = it.next(head.code) orelse return none;
            const graph = it.next(head.graph) orelse return none;
            const used = it.next(head.used) orelse return none;
            const places = it.next(head.places *| @sizeOf(codes.Extent)) orelse return none;
            return .{
                .head = head,
                .code = code,
                .graph = graph,
                .used = used,
                .places = @ptrCast(places),
                .rows = it.rest,
            };
        }

        /// Each piece of a file starts at a multiple of 16.
        const Cut = struct {
            rest: []align(16) const u8,

            fn next(c: *Cut, len: u64) ?[]align(16) const u8 {
                if (len > c.rest.len) return null;
                const out = c.rest[0..@intCast(len)];
                c.rest = @alignCast(c.rest[@min(c.rest.len, after(len))..]);
                return out;
            }
        };
    };

    fn after(len: u64) usize {
        return @intCast(mem.alignForward(u64, len, 16));
    }

    /// What one thread needs. Its worker asks what `reuse.zig` compares, and its reads are those of the thread's lane
    /// too.
    pub const Side = struct {
        reads: reads.Reads,
        worker: DB.Worker,
        walk: digest.Walk(digest.Quick, Names),
        nodes: Nodes,

        pub fn name(s: *Side, key: T) A.Error!?u128 {
            return s.walk.term(key) catch |err| switch (err) {
                error.OutOfMemory => |e| e,
                error.TypeTooDeep, error.GapCrateIdentity => null,
            };
        }
    };
    /// The nodes of items, each found once.
    pub const Nodes = struct {
        arena: heap.ArenaAllocator,
        of: IdMap(Def, []const defs.Place) = .empty,

        fn get(n: *Nodes, facts: *const Facts, item: Def) A.Error![]const defs.Place {
            const a = n.arena.allocator();
            const slot = try n.of.getOrPut(a, item);
            if (!slot.found_existing) slot.value_ptr.* = try facts.nodes(a, a, item);
            return slot.value_ptr.*;
        }
    };
    const Names = struct {
        facts: *const Facts,

        pub fn definition(n: Names, d: Def) error{OutOfMemory}!u128 {
            return if (d == Def.none) 0 else n.facts.name(d);
        }
    };

    /// `bytes` become the memory of the functions that the program takes. What the database learns is in `keep`, and
    /// what only this, the next program and `reuse.Past` need is in `a`. Many threads can use both. `past` is
    /// what a check of the same database left, and `key` names all that decides about an instance and is not in the
    /// program's own crates, but for the passes that are left out.
    pub fn open(
        keep: A,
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
            var q = db.worker(keep, 0);
            q.reads = &k.main;
            try q.buildIndex();
        }
        const sides = try a.alloc(Side, team.size());
        const workers = try a.alloc(*DB.Worker, sides.len);
        for (sides, workers, 0..) |*s, *w, i| {
            s.* = .{
                .reads = fresh(a, db),
                .worker = db.worker(keep, @intCast(i)),
                .walk = undefined,
                .nodes = .{ .arena = .init(backing) },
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
        k.counts[0] = first.places.len;
        k.id = first.head.id;
        k.rows_id = first.head.rows;
        timer.lap("kept what holds");
        try k.read(0, first, &k.reuse);
        timer.lap("kept rows");
        if (k.files[0] != null and second.graph.len != 0) {
            const r = try k.reuse.with(second.graph, workers, team);
            k.counts[1] = second.places.len;
            k.since = r;
            try k.read(1, second, &k.since.?);
            if (k.files[1] == null) k.since = null;
        }
        timer.lap("kept since");
        k.heads = .{ .{ first.head.id, first.head.numbers }, .{ second.head.id, second.head.numbers } };
        k.parts_of = .{ first.head.parts, second.head.parts };
        k.proof = try k.stands(first, second);
        k.parts_hold = k.partsHold(first, second);
        if (k.parts_hold) {
            if (k.since == null or second.head.parts != Parts.all) try k.readData(0, first);
            if (k.since != null) try k.readData(1, second);
        }
        // Whoever makes one again hears of what went wrong here.
        db.told.clearRetainingCapacity();
        for (sides) |*s| s.worker.faults.clearRetainingCapacity();
        return k;
    }

    const start = mem.alignForward(usize, @sizeOf(Head), 16);
    /// So many instances cost less to write again in each build than the first file does.
    const few = 64;

    /// The name of the program that left the files, if this one is the same.
    fn stands(k: *Kept, first: Part, second: Part) !?reuse.Key {
        const part, const r = if (k.since) |*s| .{ second, s } else .{ first, &k.reuse };
        if (part.head.program != 1 or part.head.lost != 0 or k.files[0] == null) return null;
        const n = part.places.len;
        if (n >= r.old.units.len) return null;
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
        if (layout & 2 != 0) {
            k.pending = .{ .id = part.head.id, .layout = layout };
            return null;
        }
        return if (layout == try k.layoutKey(layout & 1 != 0, &.{})) part.head.id else null;
    }

    pub fn attach(k: *Kept, p: *const last.Program) !void {
        k.last = p;
        const check = k.pending orelse return;
        if (p.valued or !p.about(k)) return;
        if (check.layout == try k.layoutKey(true, p.files_of_sites)) k.proof = check.id;
    }

    fn readData(k: *Kept, file: u1, part: Part) !void {
        const r = k.graphOf(file);
        const from = part.places.len + @as(usize, @intFromBool(part.head.program != 0));
        const end = r.old.units.len - 1;
        if (from > end) {
            k.parts_hold = false;
            return;
        }
        k.data_start[file] = from;
        for (from..end) |i| {
            const number = std.math.cast(u32, r.nameBeside(i)) orelse {
                k.parts_hold = false;
                return;
            };
            const event: Event = @bitCast(number);
            if (event.kind != .piece and event.kind != .wanted and event.kind != .thread) {
                k.parts_hold = false;
                return;
            }
            if (!r.holdsBeside(i)) try k.stale_data.put(k.a, event, {});
        }
    }

    fn partsHold(k: *const Kept, first: Part, second: Part) bool {
        if (k.files[0] == null) return false;
        if (second.graph.len != 0) {
            const since = if (k.since) |*s| s else return false;
            if (!mem.eql(u8, &second.head.beside, &first.head.id) or !second.partsHold(since)) return false;
            if (second.head.parts == Parts.all) return true;
        }
        return first.head.parts == Parts.all and first.partsHold(&k.reuse);
    }

    fn members(set: S) usize {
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
            .settle = settle,
            .follow = follow,
            .parts = &k.parts,
            .data_reads = &k.data_reads,
            .summaries = &k.summaries,
            .allocator = k.a,
            .backing = k.backing,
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
        if (r.old.units.len == 0 or part.places.len > r.old.units.len) return;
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
        // The program writes into the bytes that `open` got.
        k.codes[n] = .{ .bytes = @constCast(part.code), .list = part.places };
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
        queue: *mono.Queue,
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
        return .{ .record = x.record orelse return null, .from = .{ .held = at } };
    }

    /// Without a record it names something that is gone.
    pub const Old = struct { key: T, record: ?*const Record = null };

    /// What a row has, also one that no longer holds. Caller locations of the program's own then stand anywhere in
    /// their item. Null where the instance is of something that is gone.
    pub fn old(k: *const Kept, side: *Side, at: From.Held) A.Error!?Old {
        const file = k.files[at.file] orelse return null;
        const holds = k.graphOf(at.file).heldBeside(at.row) != null;
        const row = file.find(at.row, .instance) orelse return null;
        var rest = row.rest;
        const key = file.next(k.a, T, &rest) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else null;
        const x = file.next(k.a, Of, &rest) catch |err|
            return if (err == error.OutOfMemory) error.OutOfMemory else .{ .key = key };
        const needs = try k.a.alloc(Need, x.needs.len);
        for (x.needs, needs) |from, *to| to.* = switch (from) {
            .machine => |m| .{ .machine = .{
                .code = .{ .code = m.code, .alignment = m.alignment, .frame = m.frame, .text = m.text, .refs = &.{} },
                .signature = m.signature,
            } },
            .site => |s| .{ .site = .{ .site = s.site, .called = s.called } },
            .own_site => |s| blk: {
                const nodes = try side.nodes.get(&k.reuse.facts, s.item);
                if (nodes.len == 0 or holds and s.node >= nodes.len) return .{ .key = key };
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
        var f = k.function(at) orelse return .{ .key = key };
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
        return .{ .key = key, .record = out };
    }

    /// The function in a row of a file, without its name.
    pub fn function(k: *const Kept, at: From.Held) ?ssa.Function {
        return k.codes[at.file].function(at.row);
    }

    /// Whether this build made the code of `x`, and in a form that a file can have.
    pub fn owns(k: *const Kept, x: *const Used) bool {
        return x.from == .made and
            x.from.made.lane >= k.checked.len and
            x.record.result.code.?.function.machine == null;
    }

    /// The queue is between two waves, and what it took has its numbers. Whether the memory can go in which this build
    /// made code: it is in the file then, or in `stays` where no file has it. `last_wave`: there is no other.
    fn settle(of: *anyopaque, stays: A, scratch: A, last_wave: bool) anyerror!bool {
        const k: *Kept = @ptrCast(@alignCast(of));
        const list = k.used.items[k.settled..];
        if (k.settled == 0) {
            if (k.early == null or k.made < k.at_once or !k.many()) return false;
        } else if (list.len < k.at_once and !last_wave) return false;
        if (k.early) |*early| {
            const end = try codes.Wave.write(k, scratch, list, early, start, k.wrote);
            if (end) |n| k.wrote = n else k.early = null;
        }
        for (list) |*x| {
            if (x.from != .made or x.from.made.lane < k.checked.len or k.early != null and k.owns(x)) continue;
            try k.nameless.append(k.a, x.record);
        }
        for (k.nameless.items) |r| try mono.retain(stays, &@constCast(r).result.code.?.function);
        k.nameless.clearRetainingCapacity();
        k.settled = k.used.items.len;
        return true;
    }

    /// Whether the first file is written: this build made many instances, or the second one would have many.
    pub fn many(k: *const Kept) bool {
        return k.files[0] == null or
            k.made > k.lost + k.held / 8 or
            k.apart > k.lost + k.counts[0] / 8 + few;
    }

    /// The program is made in another way after all.
    pub fn restart(k: *Kept) void {
        k.used.clearRetainingCapacity();
        k.nameless.clearRetainingCapacity();
        k.summaries.clearRetainingCapacity();
        k.data_reads.clearRetainingCapacity();
        k.made, k.apart = .{ 0, 0 };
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

    /// An instance, and what `asks` says of it.
    pub const Asking = struct { key: T, record: *const Record, asks: ?reuse.Key = null };

    /// Those that have no answer yet get it, on all threads. One that still has none is in no file.
    pub fn askAll(k: *Kept, list: []Asking) !void {
        const Work = struct {
            k: *Kept,
            list: []Asking,
            failed: std.atomic.Value(u16) = .init(0),

            fn one(w: *@This(), _: usize, i: usize) void {
                const x = &w.list[i];
                const given = x.asks;
                if (given != null and !std.debug.runtime_safety) return;
                x.asks = w.k.asks(x.key, x.record) catch |err|
                    return w.failed.store(@intFromError(err), .monotonic);
                if (given) |then| std.debug.assert(mem.eql(u8, &then, &x.asks.?));
            }
        };
        var work: Work = .{ .k = k, .list = list };
        k.team.each(list.len, &work, Work.one);
        const failed = work.failed.load(.monotonic);
        if (failed != 0) return @errorFromInt(failed);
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

    pub fn writer(k: *const Kept, a: A) portable.Writer {
        return .{
            .a = a,
            .ts = k.db.types,
            .text = k.db.symbols,
            .own = .{ .offsets = k.db.offsets, .below = k.reuse.facts.below, .names = k.reuse.facts.names },
        };
    }

    /// A need that is no caller location. Null where a file cannot have it.
    pub fn wanted(from: Need) A.Error!?Wanted {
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
    pub fn nodeOf(k: *const Kept, nodes: *Nodes, item: Def, site: @FieldType(@FieldType(Need, "site"), "site")) !?u32 {
        const place = site.origin.place;
        if (item.crate != site.crate or place.node == .none) return null;
        if (k.db.crates.unkept[site.crate].ast(place.buffer).token(place.node) != site.origin.token) return null;
        return for (try nodes.get(&k.reuse.facts, item), 0..) |p, i| {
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
            .made => |m| try k.sides[0].name(key) orelse {
                if (m.lane >= k.checked.len) try k.nameless.append(k.a, r);
                return;
            },
        };
        try k.used.append(k.a, .{
            .name = name,
            .key = key,
            .record = r,
            .from = from,
            .numbers = numbers,
            .function = function_,
        });
        k.made += @intFromBool(from == .made);
        k.apart += @intFromBool(from == .made or from.held.file != 0);
    }

    // Facts deliberately ignore numbering and places. A linked program cannot:
    // new definitions may add roots and caller locations carry line and column.
    fn layoutKey(k: *const Kept, positions: bool, files: []const last.Program.File) !u128 {
        // A follow can move a caller without replacing the program file. Take only the
        // file names from it. The positions to compare are those of the current build.
        var used: IdMap(u128, void) = .empty;
        defer used.deinit(k.backing);
        if (positions) for (files) |file| try used.put(k.backing, file.name, {});
        const scoped = used.count() != 0;
        const add = ssa.digest.add;
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        const f = &k.reuse.facts;
        add(&h, .{ f.names, positions, scoped });
        for (k.db.crates.unkept[f.crates..], f.crates..) |c, id| {
            add(&h, .{ c.options.printed, c.sources().len });
            for (c.sources(), 0..) |src, i| {
                const buffer: ids.Buffer = @fromBackingInt(@intCast(i));
                const text = c.texts.getPtr(buffer) orelse continue;
                add(&h, .{ i, text.file });
                if (!positions) continue;
                if (scoped) {
                    const observed = text.part or text.fixed or c.lines.contains(buffer) or
                        (if (text.placed) |flag| flag.load(.monotonic) else false) or
                        used.contains(last.nameOf(@intCast(id), text.file));
                    add(&h, observed);
                    if (!observed) continue;
                }
                add(&h, src.tokens.starts != null);
                if (src.tokens.starts) |starts| {
                    const prefix = if (scoped) text.caller_prefix else null;
                    add(&h, prefix orelse text.tokens orelse text.tokensOf(starts));
                } else add(&h, .{ text.lines, text.rest, text.len });
            }
        }
        const flags: u128 = if (scoped) 3 else @intFromBool(positions);
        return mem.readInt(u128, h.finalResult()[0..16], .little) & ~@as(u128, 3) | flags;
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
        std.debug.assert(made == k.made);
        const n: u1 = @intFromBool(!k.many());
        if (n == 0 or made != k.lost or names != k.losing) return n;
        if (k.program != null and k.proof == null) return n;
        // Those that no file can have are made again by each build, and can ask for other parts.
        if (k.parts != null and (k.followed != null or !k.parts_hold or k.stale_data.count() != 0 or k.lost != 0)) {
            return n;
        }
        return null;
    }

    /// What file `n` is to say of the program's own parts.
    fn ofParts(k: *const Kept, a: A, n: u1) !struct { u16, @FieldType(Beside, "from") } {
        const none: reads.Ref = .none;
        const made: Beside.Made = .{ .lane = k.lanes.?.len - 1, .ref = k.parts orelse none };
        if (k.followed == null) return .{ if (k.parts == null) Parts.nothing else Parts.all, .{ .made = made } };
        if (!k.parts_hold) return .{ Parts.nothing, .{ .made = made } };
        // This build made few of them, or none.
        var held: ArrayList(Beside.Old) = .empty;
        if (k.since) |*s| try held.append(a, .{ .of = n ^ 1, .unit = @intCast(s.old.units.len - 1) });
        const all = k.since != null and k.parts_of[1] == Parts.all;
        if (n == 0 and !all) try held.append(a, .{ .of = 0, .unit = @intCast(k.reuse.old.units.len - 1) });
        return .{
            if (n == 0 or all) Parts.all else Parts.more,
            .{ .both = .{ .made = made, .held = held.items } },
        };
    }

    /// Carry data from the same files as the other parts. A new walk replaces all of them.
    fn ofData(k: *const Kept, a: A, n: u1, parts: @FieldType(Beside, "from")) ![]const Beside {
        var out: ArrayList(Beside) = .empty;
        if (parts == .both) {
            for (parts.both.held) |h| {
                const file: u1 = if (n == 1) 1 else @intCast(h.of);
                const r = k.graphOf(file);
                for (k.data_start[file]..h.unit) |i| {
                    if (!r.holdsBeside(i)) continue;
                    try out.append(a, .{ .name = r.nameBeside(i), .from = .{
                        .held = .{ .of = h.of, .unit = @intCast(i) },
                    } });
                }
            }
        }
        var it = k.data_reads.iterator();
        while (it.next()) |e| {
            try out.append(a, .{ .name = @as(u32, @bitCast(e.key_ptr.*)), .from = .{
                .made = .{ .lane = k.lanes.?.len - 1, .ref = e.value_ptr.* },
            } });
        }
        return out.items;
    }

    /// The `id` of `file`. If it is the first, the second has nothing that it lacks, and `rows` says by `used` where
    /// each instance is in it, or `no_row`, and `about` is its `Head.rows`.
    pub const Left = struct { file: u1, id: reuse.Key, rows: ?[]const u32, about: reuse.Key };

    /// By `list`, its unit in the new file, and how many units that takes. Those that stay leave the ones empty that
    /// nobody uses, unless these are the most.
    fn unitsOf(k: *const Kept, a: A, list: []const *const Used) !struct { []const u32, usize } {
        const out = try a.alloc(u32, list.len);
        var stay: usize = 0;
        for (list) |x| stay += @intFromBool(x.stays);
        const first = if (stay < k.counts[0] / 2) 0 else k.counts[0];
        var next = first;
        for (list, out) |x, *to| {
            if (x.stays and first != 0) {
                to.* = x.from.held.row;
            } else {
                to.* = @intCast(next);
                next += 1;
            }
        }
        return .{ out, next };
    }

    /// What this build took and made.
    pub fn tell(k: *const Kept) void {
        if (!@import("../accel/platform.zig").timing()) return;
        var made: usize = 0;
        var shared: usize = 0;
        for (k.used.items) |x| {
            if (x.from == .made) {
                made += 1;
                shared += @intFromBool(x.from.made.lane < k.checked.len);
            }
        }
        std.debug.print("instances {d} made {d} shared {d} lost {d}, {s}{s}\n", .{
            if (k.followed) |x| members(x) + k.used.items.len else k.used.items.len,
            made - shared,
            shared,
            k.lost,
            if (k.followed == null) "walked: " else "followed",
            if (k.followed == null) k.walked else "",
        });
        if (k.followed == null and !k.parts_hold and @import("../fast/os_fast.zig").why()) k.because();
    }

    /// What changed of all that the program read for what it made for itself.
    fn because(k: *const Kept) void {
        var out: std.Io.Writer.Allocating = .init(k.backing);
        defer out.deinit();
        for ([_]?*const reuse.Reuse{ &k.reuse, if (k.since) |*s| s else null }) |each| {
            const r = each orelse continue;
            const n = r.old.units.len;
            if (n != 0) r.because(n - 1, 40, &out.writer) catch {};
        }
        std.debug.print("{s}", .{out.written()});
    }

    /// Writes file `n`, which `choice` gave after `finish`, into `to`. Null for one that nobody may use. Many threads
    /// use `a`.
    pub fn save(k: *Kept, a: A, n: u1, to: Sink) !?Left {
        k.proof = null;
        var arena: heap.ArenaAllocator = .init(k.backing);
        defer arena.deinit();
        return try k.leave(a, arena.allocator(), n, to);
    }

    /// The first file with all instances of this program, or the second with those that the first lacks.
    fn leave(k: *Kept, a: A, scratch: A, n: u1, to: Sink) !?Left {
        const lanes = k.lanes.?;
        var chosen: ArrayList(*const Used) = .empty;
        const used = try scratch.alloc(u8, if (n == 1) setSize(k.counts[0]) else 0);
        @memset(used, 0);
        if (n == 1) if (k.followed) |x| @memcpy(used, x);
        for (k.used.items) |*x| if (n == 1 and x.from == .held and x.from.held.file == 0) {
            const at = x.from.held.row;
            used[at / 8] |= @as(u8, 1) << @intCast(at % 8);
        } else try chosen.append(scratch, x);
        const units, const count = try k.unitsOf(scratch, chosen.items);
        const program = k.program != null;
        const parts, const parts_from = try k.ofParts(scratch, n);
        const data_units = if (parts != Parts.nothing) try k.ofData(scratch, n, parts_from) else &.{};
        const data_at = count + @as(usize, @intFromBool(program));
        const keep = try scratch.alloc(bool, data_at + data_units.len + @intFromBool(parts != Parts.nothing));
        const list = try scratch.alloc(Beside, keep.len);
        @memset(keep, true);
        @memset(list, .empty);
        var timer = Timer.start();
        const can = try scratch.alloc(bool, chosen.items.len);
        var rows: Rows = try .init(k, scratch, chosen.items, can);
        timer.lap("save names");
        for (chosen.items, units, can) |x, unit, yes| {
            keep[unit] = yes;
            list[unit] = .{ .name = x.name, .from = switch (x.from) {
                .held => |at| .{ .held = .{ .of = if (n == 1) 0 else at.file, .unit = at.row } },
                .made => |m| .{ .made = .{ .lane = m.lane, .ref = m.ref } },
            } };
        }
        if (program) {
            list[count] = .{
                .name = try k.layoutKey(k.positions, k.callers),
                .from = .{ .made = .{ .lane = lanes.len - 1, .ref = k.program.? } },
            };
        }
        @memcpy(list[data_at..][0..data_units.len], data_units);
        if (parts != Parts.nothing) list[keep.len - 1] = .{ .name = 0, .from = parts_from };
        // The second file has the reads of its own instances only.
        var since = k.since orelse try k.reuse.with(&.{}, k.workers, k.team);
        const olds: []const *const reuse.Reuse = if (n == 1) &.{&since} else &.{ &k.reuse, &since };
        const r = if (n == 1) &since else &k.reuse;
        const graph_at = start + after(rows.code);
        const graph = try r.saveBeside(olds, list, keep, lanes, k.workers, k.team, to, graph_at) orelse return null;
        timer.lap("save graph");
        // A row goes by the number of its unit, and the graph can lack some.
        const now = try scratch.alloc(u32, count);
        var there: u32 = 0;
        for (keep[0..count], now) |yes, *at| {
            at.* = if (yes) there else last.no_row;
            there += @intFromBool(yes);
        }
        const placed = try a.alloc(u32, units.len);
        var written: usize = 0;
        var same = n == 0 and count > units.len;
        for (chosen.items, units, placed) |x, unit, *at| {
            at.* = now[unit];
            written += @intFromBool(at.* != last.no_row);
            if (x.stays and at.* != x.from.held.row) same = false;
        }
        const used_at = graph_at + after(graph.len);
        to.write(used_at, used);
        const w = &rows.all;
        // The row after those of the instances is that of the names.
        const places_at = used_at + after(used.len);
        const tables_at = places_at + after(there * @sizeOf(codes.Extent));
        const bodies_at = tables_at + try w.room(written + 1);
        try rows.write(placed, to, start, bodies_at);
        const places = try scratch.alloc(codes.Extent, there);
        @memset(places, .{ .at = 0, .len = 0 });
        for (placed, rows.extents) |row, x| {
            if (row != last.no_row) {
                places[row] = x;
            }
        }
        to.write(places_at, mem.sliceAsBytes(places));
        try w.row(0, .names, &.{ mem.sliceAsBytes(w.own_names.items), mem.sliceAsBytes(w.own_positions.items) });
        to.write(bodies_at + w.apart, w.bodies.items);
        const tables = try w.start(k.reuse.key, try k.crates(), k.team);
        std.debug.assert(tables.len == bodies_at - tables_at);
        to.write(tables_at, tables);
        timer.lap("save rows");
        var head: Head = .{
            .code = rows.code,
            .graph = graph.len,
            .used = used.len,
            .places = there,
            .lost = 0,
            .program = @intFromBool(program and keep[count]),
            .parts = if (parts != Parts.nothing and mem.findScalar(bool, keep[data_at..], false) == null)
                parts
            else
                Parts.nothing,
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
        for ([_]S{ &head.beside, used, &graph.id }) |part| h.update(part);
        h.final(&head.id);
        head.rows = if (same) k.rows_id else about: {
            h = .init(.{});
            for ([_]S{ &head.id, &head.numbers }) |part| h.update(part);
            break :about h.finalResult();
        };
        if (head.program == 1 and head.lost == 0) k.proof = head.id;
        to.write(0, mem.asBytes(&head));
        return .{ .file = n, .id = head.id, .rows = if (n == 0) placed else null, .about = head.rows };
    }

    pub fn close(k: *Kept) void {
        for (k.sides) |*s| {
            @import("body/stored.zig").release(&s.worker);
            s.nodes.arena.deinit();
        }
    }
};

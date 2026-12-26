//! An edit whose functions ask the program for something else than they did. A queue that knows what the last program
//! has gives them what they ask for (`code/past.zig`): what is there keeps its number and its place, and all that is
//! new comes after it. Then `mono/renumber.zig` says from the notes of both which numbers and places a walk of the
//! whole program would give. Nobody looks at a function that is as it was.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const ids = @import("ids.zig");
const mono = @import("mono/mod.zig");
const record = @import("mono/record.zig");
const past = @import("code/past.zig");
const recursion = @import("recursion.zig");
const last = @import("last.zig");
const limits = @import("mono/effects/limits.zig");
const nonshared = @import("mono/nonshared.zig");
const Kept = @import("kept.zig").Kept;
const Map = @import("mono/renumber.zig").Map;
const gone = @import("mono/renumber.zig").gone;
const A = std.mem.Allocator;
const Def = ids.Def;
const Program = last.Program;
const Follow = last.Follow;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const T = @FieldType(mono.Job, "key");
const Notes = @FieldType(@FieldType(Program, "notes"), "notes");

/// `program` has the numbers of the last one, `Program.map` those of the one to link, and `Follow.from` its functions.
pub const Result = union(enum) { program: *Program, refused: S };

pub fn of(f: *Follow, ahead: *record.Ahead) !Result {
    if (f.l.notes == .none) return .{ .refused = f.l.notes.none };
    if (f.l.limited) return .{ .refused = "somebody limits what functions do" };
    if (try f.locate(false)) |why| return .{ .refused = why };
    const main = f.queue;
    const k = f.k;
    const depth = if (main.q.reads) |r| r.depth() else undefined;
    const mark = main.q.mark();
    var g: Grown = .{
        .f = f,
        .a = f.a,
        .scratch = main.scratch,
        .l = f.l,
        .notes = f.l.notes.notes,
        .q = undefined,
        .past = undefined,
    };
    defer main.attach();
    defer ahead.queue = main;
    const made = g.make(ahead) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        main.q.forget(mark);
        if (main.q.reads) |r| r.abandon(depth);
        k.restart();
        return .{ .refused = g.why orelse g.past.why orelse @errorName(err) };
    };
    return .{ .program = made };
}

const Grown = struct {
    f: *Follow,
    a: A,
    scratch: A,
    l: *const Program,
    /// Those of the last program, but for the caller locations that nobody may find there.
    notes: Notes,
    q: mono.Queue,
    past: past.Past,
    names: past.Names = undefined,
    why: ?S = null,
    /// Functions to make: they ask for something else, or nobody asked for them in the last program.
    pending: ArrayList(Pending) = .empty,
    made: std.AutoArrayHashMapUnmanaged(u32, Made) = .empty,
    owners: ArrayList(Def) = .empty,
    limits: limits.Limits = .{},

    const Pending = struct { function: u32, key: T };
    /// `kept`: it is the instance that a file has. `alone`: no record has it.
    const Made = struct { function: ssa.Function, kept: bool, alone: bool, moved: bool };

    fn refuse(g: *Grown, why: S) error{OutsideRecord} {
        g.why = why;
        return error.OutsideRecord;
    }

    fn make(g: *Grown, ahead: *record.Ahead) !*Program {
        const f = g.f;
        const l = g.l;
        const out = try g.a.create(mono.Product);
        out.* = f.queue.out.*;
        out.module = .{ .word = out.module.word };
        inline for (comptime std.meta.fieldNames(last.Data)) |name| {
            @field(out.module, name) = try last.copy(g.a, @field(l.module, name));
        }
        for (out.module.extern_syms.items, 0..) |name, i| try out.module.extern_sym_map.put(g.a, name, @intCast(i));
        for (f.patches.items) |x| {
            mem.writeInt(u32, out.module.globals.items[x.offset + l.at[0] ..][0..4], x.line, .little);
            mem.writeInt(u32, out.module.globals.items[x.offset + l.at[1] ..][0..4], x.column, .little);
        }
        g.notes.pieces = try g.withoutStale(&out.module);
        const available = try l.parts.retire(g.a, &f.k.stale_data, g.notes.homes);
        g.past = .{
            .a = g.scratch,
            .namer = last.namer(f.k),
            .names = &available,
            .kept = l.called,
            .notes = &g.notes,
            .module = &out.module,
            .pieces = l.module.pieces.items,
            .pointers = l.module.data_pointers.items,
        };
        g.q = try f.queue.another(out, &g.past, &g.notes);
        defer f.queue.shared = g.q.shared;
        g.q.attach();
        g.q.ahead = ahead;
        ahead.queue = &g.q;
        try g.owners.ensureTotalCapacity(g.a, l.called.len);
        g.owners.appendSliceAssumeCapacity(l.owners);
        // The program's entry has none.
        g.owners.appendNTimesAssumeCapacity(.none, l.called.len - l.owners.len);
        for (f.others.items) |*x| {
            if (!x.lost) try g.pending.append(g.scratch, .{ .function = x.function, .key = x.key });
        }
        try g.bring();
        const notes, const map = try g.walk(ahead);
        try g.check(&map);
        try g.q.pool.extendThreads(l.threads_end);
        try g.q.pool.link(&g.q.ids);
        return g.program(notes, map);
    }

    /// The caller locations of edited functions are where nothing has to be any more, so nobody may find one there.
    fn withoutStale(g: *Grown, module: *const ssa.Module) ![]const @TypeOf(g.notes.pieces[0]) {
        const f = g.f;
        const out = try g.a.dupe(@TypeOf(g.notes.pieces[0]), g.notes.pieces);
        var stale: std.AutoHashMapUnmanaged(u32, void) = .empty;
        for (g.l.sites) |*x| if (x.node == .of and f.isEdited(x.item)) try stale.put(g.scratch, x.offset, {});
        for (f.moved.sites) |offset| try stale.put(g.scratch, offset, {});
        if (stale.count() == 0) return out;
        for (g.l.sites) |*x| {
            if (x.node != .of or !f.isEdited(x.item)) {
                _ = stale.remove(x.offset);
            }
        }
        for (module.pieces.items, out) |x, *to| {
            if (x.global and to.shared and stale.contains(x.at)) {
                to.shared = false;
            }
        }
        return out;
    }

    /// What nobody asked for in the last program can still be in the first file.
    fn bring(g: *Grown) !void {
        const f = g.f;
        const k = f.k;
        for (f.from, g.l.called, g.l.rows) |from, name, row| {
            if (from.kind == .gone and name != 0 and row != last.no_row and k.reuse.holdsBeside(row)) {
                try k.rows.put(k.a, name, .{ .file = 0, .row = @intCast(row) });
            }
        }
    }

    /// Makes what is asked for, until all that the program then has is there.
    fn walk(g: *Grown, ahead: *record.Ahead) !struct { Notes, Map } {
        const q = &g.q;
        const log = &q.pool.log;
        var i = q.jobs.items.len;
        while (true) {
            for (g.pending.items) |x| {
                q.jobs.items[x.function] = .{ .key = x.key, .depth = 0, .parent = x.function };
                q.done(x.function);
                const start = log.open();
                try q.prepare(x.function);
                try log.body(start, x.function);
                try g.harvest(x.function);
            }
            g.pending.clearRetainingCapacity();
            q.done(i);
            while (i < q.jobs.items.len) {
                try ahead.make(i);
                const from = i;
                try q.turn(&i, q.jobs.items.len);
                for (from..i) |n| try g.harvest(@intCast(n));
            }
            if (log.lost) return g.refuse("something depends on who asked first");
            if (q.pool.wanted.items.len != 0) return error.UnplacedConstant;
            const notes = try log.after(
                g.a,
                &g.notes,
                @intCast(q.jobs.items.len),
                @intCast(q.out.module.extern_syms.items.len),
            );
            const map = try Map.of(g.a, g.scratch, &notes, q.out.module.pieces.items) orelse
                return g.refuse("the notes make no sense");
            try g.back(&map);
            if (g.pending.items.len == 0) return .{ notes, map };
            const keys = try g.scratch.alloc(T, g.pending.items.len);
            for (keys, g.pending.items) |*to, x| to.* = x.key;
            try ahead.these(keys);
        }
    }

    /// Functions that nobody asked for in the last program, and that somebody asks for again.
    fn back(g: *Grown, map: *const Map) !void {
        var unknown = false;
        var lost = false;
        for (g.f.from, map.numbers.functions[0..g.f.from.len], 0..) |from, to, n| {
            if (to == gone or g.made.contains(@intCast(n))) continue;
            if (from.kind == .again) lost = true;
            if (from.kind != .gone) continue;
            if (g.l.called[n] == 0) {
                // The program has the function that it made for itself.
                try g.made.put(g.scratch, @intCast(n), .{
                    .function = g.l.rest[from.at],
                    .kept = false,
                    .alone = false,
                    .moved = false,
                });
                continue;
            }
            const key = if (g.q.jobs.items[n].key != T.unit) g.q.jobs.items[n].key else blk: {
                const k = g.f.k;
                const at = k.rows.get(g.l.called[n]) orelse {
                    // One of those that ask for it says which it is, if they are made first.
                    unknown = true;
                    continue;
                };
                break :blk (try k.old(&k.sides[0], at) orelse
                    return g.refuse("a function that nobody asked for names something that is gone")).key;
            };
            try g.pending.append(g.scratch, .{ .function = @intCast(n), .key = key });
        }
        if (g.pending.items.len != 0) return;
        if (unknown) return g.refuse("a function that nobody asked for is in no file");
        // Else one that is made again stopped asking for it.
        if (lost) return g.refuse("a function of the last program names something that is gone");
    }

    /// Takes the function of a prepared job.
    fn harvest(g: *Grown, n: u32) !void {
        const q = &g.q;
        const d = q.ts.get(q.jobs.items[n].key).fn_def.def;
        if (n == g.owners.items.len) try g.owners.append(g.a, d) else g.owners.items[n] = d;
        q.out.owners = g.owners.items;
        // What is asked about an instance is not the program's own.
        q.own.?.r.open();
        defer q.own.?.job(q.workOf(n).linked != null);
        if (try g.limits.one(q, n)) return g.refuse("an edit limits what functions do");
        const linked = q.workOf(n).linked;
        var x: Made = .{ .function = undefined, .kept = false, .alone = linked == null, .moved = false };
        if (linked) |own| {
            if (own.own == .held) {
                const code = &own.code.?;
                x.function = code.*.function;
                x.moved = record.number(&x.function, code.*.sites, own.sites);
            }
        }
        if (linked == null or linked.?.own != .held) x.function = try q.lower(n, g.a);
        const other = try q.ended(n, &x.function);
        x.kept = !other and linked != null and linked.?.kept;
        try g.made.put(g.scratch, n, x);
    }

    /// What only a walk of the whole program can give a place to.
    fn check(g: *Grown, map: *const Map) !void {
        const l = g.l;
        // An unchanged function or another part can still reach data by its old number.
        for (g.past.names.retired) |event| {
            const numbers = switch (event.kind) {
                .wanted => map.wanted,
                .thread => map.numbers.threads,
                .piece => map.pieces,
                else => unreachable, // Only these three kinds have separate reads.
            };
            if (numbers[event.at] != gone) return g.refuse("the program still needs changed data");
        }
        const module = &g.q.out.module;
        const old = l.module.extern_syms.items.len;
        for (module.extern_syms.items[old..]) |name| {
            if (l.symbols != null) return g.refuse("an archive can define a new import");
            if (try nonshared.has(name)) return g.refuse("the program needs its own copy of a new import");
        }
        if (l.symbols) |requests| {
            if (!requests.same(map.numbers.symbols)) return g.refuse("the archives are asked for other imports");
        }
        var before: u32 = 0;
        var where: u32 = 0;
        for (l.module.definitions.items) |x| {
            const to = map.numbers.symbols[x.sym];
            if (to == gone or x.sym >= before and to < where) return g.refuse("the program defines other imports");
            before = x.sym;
            where = to;
        }
        if (limits.inData(&g.q)) return g.refuse("data limits what a function does");
        try g.deep(map);
    }

    /// As `Queue.append` refuses it.
    fn deep(g: *Grown, map: *const Map) !void {
        const limit = recursion.of(g.q.q);
        const levels = try g.scratch.alloc(u32, map.askers.len);
        for (map.askers, levels, 0..) |by, *to, n| to.* = if (by == n) 0 else levels[by] + 1;
        const order = try Map.order(g.scratch, map.numbers.functions);
        const drop = g.q.q.lang(.drop_glue);
        for (levels, 0..) |level, n| {
            if (level >= limit) {
                const d = g.owners.items[order[n]];
                var count: usize = 0;
                var at: u32 = @intCast(n);
                while (map.askers[at] != at) {
                    at = map.askers[at];
                    count += @intFromBool(g.owners.items[order[at]] == d);
                }
                if ((if (drop == d) count / 4 else count) > limit) {
                    return g.refuse("functions ask for each other without an end");
                }
            }
        }
    }

    /// The last program with all that is new.
    fn program(g: *Grown, notes: Notes, map: Map) !*Program {
        const f = g.f;
        const k = f.k;
        const l = g.l;
        const a = g.a;
        const q = &g.q;
        const n = q.jobs.items.len;
        const p = try a.create(Program);
        p.* = l.*;
        p.definitions = try .of(a, k.backing, &k.reuse.facts);
        p.shape = try k.shape();
        p.map = map;
        p.notes = .{ .notes = notes };
        p.owners = g.owners.items;
        inline for (comptime std.meta.fieldNames(last.Data)) |name| @field(p.module, name) = @field(q.out.module, name);
        try g.functions(p, n);
        try g.places(p);
        p.positions = l.positions or q.locations.own.items.len != 0;
        // Finding which name owns an address looks at each static again. Its binding already recorded that read.
        const reads = q.own.?.r;
        reads.open();
        var beside: past.Parts = try .beside(q, l.notes.notes.counts);
        reads.drop();
        beside.functions = try g.named(p);
        const names: past.Names = try .of(a, g.past.namer, &beside);
        p.parts = try g.past.names.with(a, &names);
        p.valued = q.locations.valued;
        p.id = g.identity(p);
        return p;
    }

    /// Those that no kept instance is, and that the last program did not have so.
    fn named(g: *Grown, p: *const Program) ![]const past.Parts.Function {
        const machines: past.Machines = try .of(&g.q);
        var out: ArrayList(past.Parts.Function) = .empty;
        for (g.made.keys()) |i| {
            if (p.called[i] == 0 and (i >= g.l.called.len or g.l.called[i] != 0)) {
                try out.append(g.a, .{ .number = i, .is = machines.is(&g.q, i) });
            }
        }
        return out.items;
    }

    fn functions(g: *Grown, p: *Program, n: usize) !void {
        const f = g.f;
        const k = f.k;
        const l = g.l;
        const a = g.a;
        const old = l.called.len;
        const called = try mem.concat(a, u128, &.{ l.called, try zeros(a, u128, n - old) });
        const rows = try mem.concat(a, u32, &.{ l.rows, try zeros(a, u32, n - old) });
        @memset(rows[old..], last.no_row);
        const attrs = try a.alloc(Program.Attrs, n);
        @memcpy(attrs[0..old], l.attrs);
        for (g.made.keys(), g.made.values()) |i, x| {
            attrs[i] = .{ .attrs = x.function.attrs, .heap = x.function.system_heap };
            called[i] = 0;
            rows[i] = last.no_row;
        }
        var apart: ArrayList(Program.Apart) = .empty;
        var asked: ArrayList(Kept.Asking) = .empty;
        var moved: ArrayList(Program.Moved) = .empty;
        var numbers: ArrayList(Program.Number) = .empty;
        for (l.moved) |x| {
            if (!g.made.contains(x.function)) {
                try moved.append(a, .{ .function = x.function, .start = @intCast(numbers.items.len), .len = x.len });
                try numbers.appendSlice(a, l.numbers[x.start..][0..x.len]);
            }
        }
        for (k.used.items) |*x| {
            const code = &x.record.result.code.?;
            if (g.made.get(x.function).?.kept) called[x.function] = x.name;
            if (x.from != .held or x.from.held.file != 0) {
                try apart.append(a, .{
                    .function = x.function,
                    .asks = undefined,
                    .known = try .of(a, code, x.numbers),
                });
                try asked.append(g.scratch, f.asking(x.function, x.key, x.from, x.record));
                continue;
            }
            rows[x.function] = x.from.held.row;
            if (!g.made.get(x.function).?.moved) continue;
            try moved.append(a, .{
                .function = x.function,
                .start = @intCast(numbers.items.len),
                .len = @intCast(code.sites.len),
            });
            for (code.sites, x.numbers) |site, to| try numbers.append(a, .{ .at = site.at, .to = to });
        }
        try k.askAll(asked.items);
        for (apart.items, asked.items) |*to, x| {
            to.asks = x.asks orelse return g.refuse("nobody can keep an edited function");
        }
        mem.sort(Program.Moved, moved.items, {}, struct {
            fn before(_: void, x: Program.Moved, y: Program.Moved) bool {
                return x.function < y.function;
            }
        }.before);
        p.called = called;
        p.rows = rows;
        p.attrs = attrs;
        p.apart = apart.items;
        p.moved = moved.items;
        p.numbers = numbers.items;
        try g.chosen(p);
    }

    fn zeros(a: A, comptime X: type, n: usize) ![]X {
        const out = try a.alloc(X, n);
        @memset(out, 0);
        return out;
    }

    /// Archive code names its thread-locals by number. The new Rust
    /// thread-locals precede them, even when some will be dropped later.
    fn oldBody(g: *Grown, at: u32) !ssa.Function {
        var body = g.l.rest[at];
        const x = body.machine orelse return body;
        const first = g.l.parts.threads.len;
        const added: u32 = @intCast(g.q.pool.thread_images.items.len);
        if (added == 0 or first == g.l.module.threads.offsets.len) return body;
        const m = try g.a.create(ssa.Machine);
        m.* = x.*;
        m.refs = try g.a.dupe(ssa.Machine.Ref, x.refs);
        for (m.refs) |*r| {
            if (r.kind == .thread and r.kind.thread.number >= first) r.kind.thread.number += added;
        }
        const fields = try g.a.dupe(ssa.Machine.Field, x.fields);
        for (fields) |*f| {
            if (f.target == .thread and f.target.thread.number >= first) f.target.thread.number += added;
        }
        m.fields = fields;
        body.machine = m;
        return body;
    }

    /// Says where each function of `p` comes from, and gathers those that no instance is.
    fn chosen(g: *Grown, p: *Program) !void {
        const f = g.f;
        const map = &p.map.?;
        const from = try g.scratch.alloc(Follow.From, p.called.len);
        var rest: ArrayList(ssa.Function) = .empty;
        f.again.clearRetainingCapacity();
        for (from, p.called, 0..) |*to, name, i| {
            const there = map.numbers.functions[i] != gone;
            const made = g.made.getPtr(@intCast(i));
            if (name == 0) {
                to.* = .{ .at = @intCast(rest.items.len), .kind = if (there) .rest else .gone };
                // One that was an instance had no place in the list.
                try rest.append(g.a, if (made) |x| x.function else try g.oldBody(f.from[i].at));
            } else if (!there) {
                to.* = .{ .at = 0, .kind = .gone };
            } else if (made) |x| {
                to.* = .{ .at = @intCast(f.again.items.len), .kind = .again };
                try f.again.append(g.a, x.function);
            } else to.* = f.from[i];
        }
        f.from = from;
        p.rest = rest.items;
    }

    /// The caller locations of what was edited are where the queue found them, and all others where they were.
    fn places(g: *Grown, p: *Program) !void {
        const f = g.f;
        const a = g.a;
        const now = try last.placesOf(f.k, a, try g.q.located());
        const Same = struct { offset: u32, item: Def, node: u64, called: bool };
        const same = struct {
            fn same(x: *const Program.Spot) Same {
                return .{ .offset = x.offset, .item = x.item, .node = switch (x.node) {
                    .of => |n| n,
                    .declared => 1 << 32,
                    .unknown => 1 << 33,
                }, .called = x.called };
            }
        }.same;
        var new: std.AutoHashMapUnmanaged(Same, void) = .empty;
        for (now.sites) |*x| try new.put(g.scratch, same(x), {});
        const states = try last.filesOf(f.k, g.scratch);
        var files: std.array_hash_map.Auto(u128, u128) = .empty;
        for ([_][]const Program.File{ g.l.files_of_sites, now.files }) |list| {
            for (list) |x| try files.put(g.scratch, x.name, states.get(x.name) orelse x.state);
        }
        var sites: ArrayList(Program.Spot) = .empty;
        for (g.l.sites) |*x| {
            if (x.node == .of and f.isEdited(x.item) or new.contains(same(x))) continue;
            try sites.append(a, x.*);
            sites.items[sites.items.len - 1].file = @intCast(files.getIndex(g.l.files_of_sites[x.file].name).?);
        }
        for (now.sites) |x| {
            try sites.append(a, x);
            sites.items[sites.items.len - 1].file = @intCast(files.getIndex(now.files[x.file].name).?);
        }
        const out = try a.alloc(Program.File, files.count());
        for (out, files.keys(), files.values()) |*to, name, state| to.* = .{ .name = name, .state = state };
        p.sites = sites.items;
        p.files_of_sites = out;
        if (g.q.locations.offsets) |o| p.at = o[1..3].*;
        if (g.l.spans.len != 0 or g.l.threads.len != 0 or g.q.out.test_child or
            (g.q.root != null and g.q.root.?.harness != Def.none))
        {
            const spans, const threads = try g.q.pool.spans(a, &g.q.dispatch.vtables, false);
            p.spans = try mem.concat(a, @TypeOf(spans[0]), &.{ g.l.spans, spans });
            p.threads = try mem.concat(a, @TypeOf(threads[0]), &.{ g.l.threads, threads });
        }
        try g.closures(p);
    }

    fn closures(g: *Grown, p: *Program) !void {
        var alone: ArrayList(u32) = .empty;
        for (g.made.keys(), g.made.values()) |i, x| if (x.alone) try alone.append(g.scratch, i);
        var known: std.AutoHashMapUnmanaged(Def, void) = .empty;
        for (g.l.closures) |x| try known.put(g.scratch, x.def, {});
        var out: ArrayList(Program.Closure) = .empty;
        try out.appendSlice(g.a, g.l.closures);
        for (try @import("mono/mentioned.zig").of(&g.q, alone.items)) |x| {
            if (!known.contains(x.def)) {
                try out.append(g.a, .{
                    .def = x.def,
                    .says = if (x.suspends)
                        null
                    else
                        try g.f.k.says(g.q.q, x.def) orelse return g.refuse("nobody can keep a closure"),
                });
            }
        }
        p.closures = out.items;
    }

    /// The numbers go on from those of the last program.
    fn identity(g: *const Grown, p: *const Program) [32]u8 {
        const l = g.l;
        var h = std.crypto.hash.Blake3.init(.{});
        const m = &p.module;
        for ([_]S{
            &l.id,
            mem.sliceAsBytes(p.called[l.called.len..]),
            mem.sliceAsBytes(p.owners[l.called.len..]),
            m.rodata.items[l.module.rodata.items.len..],
            m.globals.items[l.module.globals.items.len..],
        }) |x| {
            h.update(mem.asBytes(&x.len));
            h.update(x);
        }
        for (m.extern_syms.items[l.module.extern_syms.items.len..]) |name| {
            h.update(name);
            h.update("\x00");
        }
        // What the edited functions ask for can be all that is another.
        for (p.apart) |x| h.update(&x.asks);
        var out: [32]u8 = undefined;
        h.final(&out);
        return out;
    }
};

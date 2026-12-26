//! What the last program has, by name. A queue that makes only what an edit asks for looks here before it gives a
//! number or a place to anything: what the last program has too keeps what it has there, and the rest comes after all
//! of that. `renumber.zig` then puts everything where a walk of the whole program would.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const requests = @import("requests.zig");
const Quick = @import("../types/digest.zig").Quick;
const A = std.mem.Allocator;
const S = []const u8;
const T = ty.Term;
const Def = ids.Def;
const Map = @import("../map.zig").Map;
const Kind = requests.Kind;
const Notes = requests.Notes;
const Piece = ssa.Module.Piece;
const math = std.math;
const Target = @FieldType(ssa.DataPointer, "target");

/// What a function is made for.
pub const Is = union(enum) {
    /// The code of an item.
    item: T,
    /// The function that somebody without the hidden argument calls for an item.
    shim: T,
    /// What a failed bounds check calls.
    bounds,
    /// Machine code without references that the compiler puts together.
    text: struct { machine: *const ssa.Machine, signature: T },
    /// Of a `global_asm!`.
    part: struct { of: Def, n: u32 },
    /// Nobody asks for it by a name.
    nameless,
};

/// What the parts of a program are, by what they are called in the queue that made it.
pub const Parts = struct {
    /// Functions that no kept instance is the name of.
    functions: []const Function = &.{},
    /// By their numbers, from the first that `past` did not have.
    statics: []const Def = &.{},
    threads: []const Def = &.{},
    wanted: []const Wanted = &.{},
    tables: []const Table = &.{},

    pub const Function = struct { number: u32, is: Is };
    pub const Wanted = struct { function: T, to: Target };
    pub const Table = struct { source: T, interface: T, piece: u32 };

    /// Of a queue that is done.
    pub fn of(queue: anytype) !Parts {
        var functions: std.ArrayList(Function) = .empty;
        const names: Machines = try .of(queue);
        for (0..queue.jobs.items.len) |i| {
            if (queue.workOf(i).linked) |l| if (l.kept) continue;
            try functions.append(queue.a, .{ .number = @intCast(i), .is = names.is(queue, @intCast(i)) });
        }
        var out = try beside(queue, @splat(0));
        out.functions = functions.items;
        return out;
    }

    /// All but the functions. `already`: how many of each kind the queue began with.
    pub fn beside(queue: anytype, already: [requests.kinds]u32) !Parts {
        const a = queue.a;
        const pool = &queue.pool;
        const old = already[@backingInt(Kind.static)];
        const statics = try a.alloc(Def, pool.log.homes.items.len);
        @memset(statics, .none);
        // A foreign one can stand for one that the program has.
        for ([_]bool{ true, false }) |foreign| {
            var known = pool.statics.iterator();
            while (known.next()) |e| {
                if (pool.numbered.get(e.value_ptr.*)) |n| {
                    if (n >= old and (queue.q.node(e.key_ptr.*).item_static.value == .none) == foreign) {
                        statics[n - old] = e.key_ptr.*;
                    }
                }
            }
        }
        const prior_threads = already[@backingInt(Kind.thread)];
        const threads = try a.alloc(Def, pool.thread_images.items.len);
        var locals = pool.threads.iterator();
        while (locals.next()) |e| {
            if (e.value_ptr.number >= prior_threads) threads[e.value_ptr.number - prior_threads] = e.key_ptr.*;
        }
        const first = already[@backingInt(Kind.wanted)];
        const wanted = try a.alloc(Wanted, pool.log.wanted - first);
        @memset(wanted, .{ .function = T.unit, .to = .{ .rodata = 0 } });
        var addressed = pool.functions.iterator();
        while (addressed.next()) |e| {
            if (pool.numbered.get(e.value_ptr.*)) |n| {
                if (n >= first) {
                    wanted[n - first] = .{
                        .function = e.key_ptr.*,
                        .to = try queue.ids.get(e.key_ptr.*).?.dataAddress(),
                    };
                }
            }
        }
        var tables: std.ArrayList(Table) = .empty;
        var each = queue.dispatch.vtables.tables.valueIterator();
        while (each.next()) |t| {
            const piece = pool.pieces.get(.{ .offset = t.span().offset, .global = 0 }).?;
            if (piece >= already[@backingInt(Kind.piece)]) {
                try tables.append(a, .{ .source = t.key.source, .interface = t.key.interface, .piece = piece });
            }
        }
        std.mem.sort(Table, tables.items, {}, struct {
            fn before(_: void, x: Table, y: Table) bool {
                return x.piece < y.piece;
            }
        }.before);
        return .{ .statics = statics, .threads = threads, .wanted = wanted, .tables = tables.items };
    }
};

/// The machine code that a queue has a job for, by the number of the job.
pub const Machines = struct {
    by_number: Map(u32, Is) = .empty,

    pub fn of(queue: anytype) !Machines {
        var out: Machines = .{};
        var assembled = queue.assembled.valueIterator();
        while (assembled.next()) |key| {
            const it = queue.ids.get(key.*).?;
            try out.by_number.put(queue.scratch, it.id, .{ .text = .{
                .machine = queue.howOf(queue.jobs.items[it.id]).machine orelse continue,
                .signature = it.signature.term,
            } });
        }
        var made = queue.globals.made.iterator();
        while (made.next()) |e| {
            try out.by_number.put(queue.scratch, e.value_ptr.*, .{ .part = .{
                .of = queue.globals.blocks.items[e.key_ptr.block].def,
                .n = e.key_ptr.part,
            } });
        }
        return out;
    }

    pub fn is(m: *const Machines, queue: anytype, i: u32) Is {
        const job = queue.jobs.items[i];
        const how = queue.howOf(job);
        if (how.shim != null) return .{ .shim = job.key };
        if (how.bounds != null) return .bounds;
        return m.by_number.get(i) orelse
            if (queue.ts.get(job.key).fn_def.def.isMade()) .nameless else .{ .item = job.key };
    }
};

/// Says what a type or an item is called in every build. Null for a type that has no such name.
pub const Namer = struct {
    of: *anyopaque,
    type: *const fn (*anyopaque, T) A.Error!?u128,
    item: *const fn (*anyopaque, Def) u128,

    /// An item has the name of its type, as a kept instance.
    fn function(n: Namer, is: Is) A.Error!?u128 {
        if (is == .item) return n.type(n.of, is.item);
        var h: Quick = .{};
        h.word(@backingInt(is));
        switch (is) {
            .item => unreachable,
            .shim => |key| h.wide(try n.type(n.of, key) orelse return null),
            .bounds => {},
            .text => |x| {
                const m = x.machine;
                h.wide(try n.type(n.of, x.signature) orelse return null);
                for ([_]u64{
                    m.alignment, @intFromBool(m.vendor), @backingInt(m.touches),
                    m.text[0],   m.text[1],              @intFromBool(m.one != null),
                }) |w| {
                    h.word(w);
                }
                h.bytes(m.code);
            },
            .part => |x| {
                h.wide(n.item(n.of, x.of));
                h.word(x.n);
            },
            .nameless => return null,
        }
        return h.end();
    }

    fn table(n: Namer, source: T, interface: T) A.Error!?u128 {
        var h: Quick = .{};
        for ([_]T{ source, interface }) |t| h.wide(try n.type(n.of, t) orelse return null);
        return h.end();
    }
};

/// The names of all that the notes on a program give a number to, but for the kept instances. Zero for what nobody can
/// ask for by a name.
pub const Names = struct {
    functions: []const Function,
    statics: []const u128,
    threads: []const u128,
    wanted: []const Wanted,
    tables: []const Table,
    /// No old reference to one of these pieces or addresses may survive.
    retired: []const requests.Event = &.{},

    pub const Function = struct { name: u128, number: u32 };
    pub const Wanted = struct { name: u128, to: Target };
    pub const Table = struct { name: u128, piece: u32 };

    /// Keep the old numbers for the replay, but give new requests new places.
    pub fn retire(x: *const Names, a: A, stale: *const Map(requests.Event, void), homes: []const u32) A.Error!Names {
        if (stale.count() == 0) return x.*;
        var out = x.*;
        var retired: std.ArrayList(requests.Event) = .empty;
        try retired.appendSlice(a, x.retired);
        const tables = try a.dupe(Table, x.tables);
        for (tables) |*t| {
            const key: requests.Event = .{ .kind = .piece, .at = math.cast(u29, t.piece) orelse continue };
            if (!stale.contains(key)) continue;
            t.name = 0;
            try retired.append(a, key);
        }
        out.tables = tables;
        const statics = try a.dupe(u128, x.statics);
        for (statics, homes) |*name, piece| {
            const key: requests.Event = .{ .kind = .piece, .at = math.cast(u29, piece) orelse continue };
            if (!stale.contains(key)) continue;
            name.* = 0;
            try retired.append(a, key);
        }
        out.statics = statics;
        const threads = try a.dupe(u128, x.threads);
        for (threads, 0..) |*name, i| {
            const key: requests.Event = .{ .kind = .thread, .at = math.cast(u29, i) orelse continue };
            if (!stale.contains(key)) continue;
            name.* = 0;
            try retired.append(a, key);
        }
        out.threads = threads;
        const wanted = try a.dupe(Wanted, x.wanted);
        for (wanted, 0..) |*item, i| {
            const key: requests.Event = .{ .kind = .wanted, .at = math.cast(u29, i) orelse continue };
            if (!stale.contains(key)) continue;
            item.name = 0;
            try retired.append(a, key);
        }
        out.wanted = wanted;
        out.retired = retired.items;
        return out;
    }

    pub fn of(a: A, n: Namer, parts: *const Parts) A.Error!Names {
        const functions = try a.alloc(Function, parts.functions.len);
        for (parts.functions, functions) |x, *to| to.* = .{ .name = try n.function(x.is) orelse 0, .number = x.number };
        const wanted = try a.alloc(Wanted, parts.wanted.len);
        for (parts.wanted, wanted) |x, *to| to.* = .{ .name = try n.type(n.of, x.function) orelse 0, .to = x.to };
        const tables = try a.alloc(Table, parts.tables.len);
        for (parts.tables, tables) |x, *to| {
            to.* = .{ .name = try n.table(x.source, x.interface) orelse 0, .piece = x.piece };
        }
        return .{
            .functions = functions,
            .statics = try items(a, n, parts.statics),
            .threads = try items(a, n, parts.threads),
            .wanted = wanted,
            .tables = tables,
        };
    }

    /// With what has the numbers after these.
    pub fn with(x: *const Names, a: A, y: *const Names) A.Error!Names {
        var out: Names = undefined;
        inline for (comptime std.meta.fieldNames(Names)) |name| {
            @field(out, name) = try std.mem.concat(
                a,
                @typeInfo(@FieldType(Names, name)).pointer.child,
                &.{ @field(x, name), @field(y, name) },
            );
        }
        return out;
    }

    fn items(a: A, n: Namer, list: []const Def) A.Error![]u128 {
        const out = try a.alloc(u128, list.len);
        for (list, out) |d, *to| to.* = if (d == Def.none) 0 else n.item(n.of, d);
        return out;
    }
};

/// Finds numbers by names.
const Index = struct {
    slots: []u32 = &.{},
    const none = math.maxInt(u32);

    fn init(a: A, n: usize) A.Error!Index {
        const slots = try a.alloc(u32, math.ceilPowerOfTwoAssert(usize, @max(16, 2 * n)));
        @memset(slots, none);
        return .{ .slots = slots };
    }

    fn put(x: Index, hash: u64, n: usize) void {
        var at = hash & (x.slots.len - 1);
        while (x.slots[at] != none) at = (at + 1) & (x.slots.len - 1);
        x.slots[at] = @intCast(n);
    }

    /// Of `names`, or of what has them in a field `name`.
    fn of(a: A, names: anytype) A.Error!Index {
        const x: Index = try .init(a, names.len);
        for (names, 0..) |it, n| {
            const name = nameOf(it);
            if (name != 0) x.put(@truncate(name), n);
        }
        return x;
    }

    fn find(x: Index, names: anytype, name: u128) ?u32 {
        var found = x.all(@truncate(name));
        while (found.next()) |n| if (nameOf(names[n]) == name) return n;
        return null;
    }

    fn nameOf(it: anytype) u128 {
        return if (@TypeOf(it) == u128) it else it.name;
    }

    fn all(x: Index, hash: u64) Iterator {
        return .{ .x = x, .at = hash & (x.slots.len - 1) };
    }

    const Iterator = struct {
        x: Index,
        at: usize,

        fn next(it: *Iterator) ?u32 {
            const n = it.x.slots[it.at];
            it.at = (it.at + 1) & (it.x.slots.len - 1);
            return if (n == none) null else n;
        }
    };
};

pub const Past = struct {
    a: A,
    namer: Namer,
    names: *const Names,
    /// By function, the name of the kept instance, or zero for one that is in `names`.
    kept: []const u128,
    notes: *const Notes,
    /// Has the data of the last program, and then what is new.
    module: *const ssa.Module,
    /// How much of `module` is of the last program.
    pieces: []const Piece,
    pointers: []const ssa.DataPointer,
    instances: ?Index = null,
    functions: ?Index = null,
    statics: ?Index = null,
    threads: ?Index = null,
    wanted_: ?Index = null,
    tables: ?Index = null,
    contents: ?Index = null,
    /// What the last program does not say, so that all of it has to be walked.
    why: ?S = null,

    /// Something is new that only a walk of the whole program finds a place for.
    pub fn refuse(p: *Past, why: S) error{OutsideRecord} {
        p.why = why;
        return error.OutsideRecord;
    }

    fn find(p: *Past, comptime which: S, names: anytype, name: u128) A.Error!?u32 {
        const index = &@field(p, which);
        if (index.* == null) index.* = try .of(p.a, names);
        return index.*.?.find(names, name);
    }

    /// The number of the function that is made for this, or null where the last program has none.
    pub fn function(p: *Past, is: Is) !?u32 {
        if (is == .nameless) return p.refuse("a function without a name is new");
        const name = try p.namer.function(is) orelse return p.refuse("a function has a type without a name");
        if (try p.find("instances", p.kept, name)) |n| return n;
        return p.names.functions[try p.find("functions", p.names.functions, name) orelse return null].number;
    }

    /// The number that `notes` have for a static.
    pub fn static(p: *Past, d: Def) !?u32 {
        return p.find("statics", p.names.statics, p.namer.item(p.namer.of, d));
    }

    pub fn thread(p: *Past, d: Def) !?u32 {
        return p.find("threads", p.names.threads, p.namer.item(p.namer.of, d));
    }

    /// The number that `notes` have for the address of a function in data.
    pub fn wanted(p: *Past, key: T) !?u32 {
        const name = try p.namer.type(p.namer.of, key) orelse return p.refuse("a function has a type without a name");
        return p.find("wanted_", p.names.wanted, name);
    }

    /// The piece that has a table.
    pub fn table(p: *Past, source: T, interface: T) !?u32 {
        const name = try p.namer.table(source, interface) orelse return p.refuse("a table has a type without a name");
        const n = try p.find("tables", p.names.tables, name) orelse return null;
        return p.names.tables[n].piece;
    }

    /// An address in data that somebody looks for.
    pub const Link = struct { at: u32, target: Target };

    /// The piece that whoever has this content, and never writes to it, uses.
    pub fn data(p: *Past, bytes: S, alignment: u32, links: []const Link) A.Error!?u32 {
        if (p.contents == null) p.contents = try p.byContent();
        var found = p.contents.?.all(hash(bytes, alignment));
        next: while (found.next()) |n| {
            const it = p.pieces[n];
            const own = p.bytesOf(n);
            if (p.notes.pieces[n].alignment != @ctz(alignment) or !std.mem.eql(u8, own, bytes)) continue;
            const pointers = if (it.global) p.pointersIn(it) else &.{};
            if (pointers.len != links.len) continue;
            for (pointers, links) |x, y| if (x.at - it.at != y.at or !std.meta.eql(x.target, y.target)) continue :next;
            return n;
        }
        return null;
    }

    fn byContent(p: *Past) A.Error!Index {
        const x: Index = try .init(p.a, p.pieces.len);
        for (p.pieces, p.notes.pieces[0..p.pieces.len], 0..) |_, said, n| {
            if (said.shared) {
                x.put(hash(p.bytesOf(n), @as(u32, 1) << said.alignment), n);
            }
        }
        return x;
    }

    /// Of the value that is there, which can have none.
    pub fn bytesOf(p: *const Past, n: usize) S {
        const it = p.pieces[n];
        const list = if (it.global) p.module.globals.items else p.module.rodata.items;
        return list[it.at..][0..if (p.notes.pieces[n].empty) 0 else it.len];
    }

    fn hash(bytes: S, alignment: u32) u64 {
        return std.hash.Wyhash.hash(alignment, bytes);
    }

    fn pointersIn(p: *const Past, it: Piece) []const ssa.DataPointer {
        const from = std.sort.partitionPoint(ssa.DataPointer, p.pointers, it.at, below);
        const to = std.sort.partitionPoint(ssa.DataPointer, p.pointers, it.at + it.len, below);
        return p.pointers[from..to];
    }

    fn below(at: u32, x: ssa.DataPointer) bool {
        return x.at < at;
    }
};

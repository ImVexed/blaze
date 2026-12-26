//! The program that the last build linked. Most edits change what a function does and not which functions, tables and
//! data it asks for. Everything in the program then has the number and the place that it had, so a build takes the last
//! program, gives it the new bodies, and walks nothing.
//!
//! What has to be the same for that: all that definitions say to others (`Kept.shape`), what each function that is made
//! again asks the program for and says to its callers (`Kept.asks`), what the tables and functions that the program
//! makes for itself see of closures (`Kept.says`), and which caller locations are one record, for an edit moves the
//! lines below it. A function that asks for something else gets that as in a new program, but for all that the last one
//! has: `grown.zig`. That is also the way where a definition is new, gone (`definitions.zig`) or says something else to
//! others, if nothing of that reaches what the program made for itself (`Kept.parts_hold`). Whatever else is not the
//! same, is a reason to walk the program as if it was new.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const ids = @import("ids.zig");
const mono = @import("mono/mod.zig");
const record = @import("mono/record.zig");
const recursion = @import("recursion.zig");
const work = @import("../fast/work_pool.zig");
const Kept = @import("kept.zig").Kept;
const Text = @import("names/text.zig").Text;
const Locations = @import("mono/locations.zig").Locations;
const IdMap = @import("map.zig").Map;
const definitions = @import("definitions.zig");
const A = std.mem.Allocator;
const Def = ids.Def;
const ArrayList = std.ArrayList;
const mem = std.mem;
const meta = std.meta;
const math = std.math;
const Key = [32]u8;
const S = []const u8;
const Site = @FieldType(mono.LinkedProgram.Location, "site");
const Held = record.From.Held;
const T = @FieldType(Kept.Old, "key");
const past = @import("code/past.zig");
/// No number of a need or a datum that the body does not name.
const unknown = math.maxInt(u32);
pub const no_row = math.maxInt(u32);
const last_instance = math.maxInt(@FieldType(record.From.Held, "row"));
const renumber = @import("mono/renumber.zig");
const Map = renumber.Map;

/// Its parts keep their numbers and places from one build to the next, so that what follows an edit is new and all else
/// stays as it is. Where `map` is set, the program that was linked has others.
pub const Program = struct {
    /// Stands for its numbers. A file of instances with the same one has functions with these numbers.
    id: Key,
    /// The `id` of the walked program that these numbers began with.
    root: Key,
    /// The files that `moved` is about, which have other numbers. Zeros for one that is written after the program.
    files: [2]Key,
    shape: Key,
    definitions: definitions.Definitions,
    /// By function, the name of the kept instance, or zero for one that is in `rest`.
    called: []const u128,
    /// By function, its row in the first file, or a number above `last_instance`
    /// for an original body in `rest`. A changed or unknown body has `no_row`.
    rows: []const u32,
    /// By function, what the program says beside the instance.
    attrs: []const Attrs,
    /// The functions that the program made for itself, in their order.
    rest: []const ssa.Function,
    owners: []const Def,
    /// Without functions.
    module: Data,
    entry: ssa.FnId,
    spans: @FieldType(mono.Product, "spans"),
    threads: @FieldType(mono.Product, "threads"),
    begins: bool,
    positions: bool,
    /// By item.
    sites: []const Spot,
    /// The files that `sites` are in, by `Spot.file`.
    files_of_sites: []const File,
    /// See `mono.LinkedProgram`.
    at: [2]u32,
    moved: []const Moved,
    numbers: []const Number,
    /// Instances that were not in the first file.
    apart: []const Apart,
    closures: []const Closure,
    map: ?Map,
    /// What each part asked for, or why that is not known, and how the parts are called.
    notes: @FieldType(mono.LinkedProgram, "notes"),
    parts: past.Names,
    limited: bool,
    symbols: @FieldType(mono.LinkedProgram, "symbols"),
    /// Where the thread-locals end in the globals.
    threads_end: u32,
    /// See `mono.LinkedProgram`. Nobody follows such a program.
    valued: bool = false,

    /// Whether the files have the instances that this program knows.
    pub fn about(l: *const Program, k: *const Kept) bool {
        for (k.heads, l.files, [_]bool{ true, k.since != null }) |head, file, has| {
            if (has and !mem.eql(u8, &head[0], &file) and !mem.eql(u8, &head[1], &l.id)) return false;
        }
        return true;
    }

    /// The number that a part has in the program that was linked, or null where it does not have it any more.
    fn there(p: *const Program, function: usize) ?u32 {
        const m = if (p.map) |*x| x else return @intCast(function);
        return if (m.numbers.functions[function] == renumber.gone) null else m.numbers.functions[function];
    }

    pub const Attrs = struct { attrs: ssa.Attributes, heap: @FieldType(ssa.Function, "system_heap") };
    /// The place of a caller location, as an edit elsewhere leaves it: a node of `item` by its order, or where `item`
    /// is declared, or one that no item is known to have. `offset` is where its record is in the globals.
    pub const Spot = struct {
        offset: u32,
        file: u32,
        item: Def,
        node: union(enum) { of: u32, declared, unknown },
        called: bool,
    };
    /// Two builds that agree on `state` have each token of the file at the same place and with the same number.
    pub const File = struct { name: u128, state: u128 };
    /// `numbers` of a function, from `start` on.
    pub const Moved = struct { function: u32, start: u32, len: u32 };
    pub const Number = struct { at: u32, to: u32 };
    /// One that something in `rest` or in the tables is made for. `says` is `Kept.says`, or null for one that suspends.
    pub const Closure = struct { def: Def, says: ?Key };
    pub const Apart = struct { function: u32, asks: Key, known: Known };

    comptime {
        const moved = [_]S{ "owners", "spans", "threads", "sites", "closures" };
        for (@typeInfo(Program).@"struct".field_names, @typeInfo(Program).@"struct".field_types) |name, F| {
            const known = for (moved) |x| {
                if (mem.eql(u8, x, name)) break true;
            } else false;
            if (definitions.holds(F) != known) @compileError("`Moved` has to find the definitions in `" ++ name ++ "`");
        }
    }
};

/// The numbers that a function's needs and data have in the program.
pub const Known = struct {
    needs: []const u32,
    data: []const u32,

    pub fn of(a: A, code: *const record.Code, numbers: []const u32) !Known {
        const needs = try a.alloc(u32, code.needs.len);
        @memset(needs, unknown);
        const data = try a.alloc(u32, code.data.len);
        @memset(data, unknown);
        for (code.sites, numbers) |site, n| switch (site.to) {
            .need => |i| needs[i] = n,
            .datum => |i| data[i] = n,
            .symbol => {},
        };
        return .{ .needs = needs, .data = data };
    }

    /// By the sites of `code`, which asks for the same. Null where it names what the last body did not.
    fn at(k: Known, a: A, code: *const record.Code, symbols: *const std.StringHashMapUnmanaged(u32)) !?[]const u32 {
        const out = try a.alloc(u32, code.sites.len);
        for (code.sites, out) |site, *to| {
            to.* = switch (site.to) {
                .need => |i| k.needs[i],
                .datum => |i| k.data[i],
                .symbol => |name| symbols.get(name) orelse unknown,
            };
            if (to.* == unknown) return null;
        }
        return out;
    }
};

/// `ssa.Module` but for what is found again: the functions, and the map of the external symbols.
pub const Data = blk: {
    const others = .{ "functions", "extern_sym_map", "traces" };
    var names: []const S = &.{};
    var types: []const type = &.{};
    for (meta.fieldNames(ssa.Module)) |name| {
        if (for (others) |x| {
            if (mem.eql(u8, x, name)) break true;
        } else false) continue;
        names = names ++ .{name};
        types = types ++ .{@FieldType(ssa.Module, name)};
    }
    break :blk @Struct(.auto, null, names, types[0..names.len], &@splat(.{}));
};

/// The program in `p`, for whoever writes it before anything changes `p`. `rewritten`: which files this build writes.
/// The caller says what the others are.
pub fn capture(k: *Kept, a: A, p: *const mono.Product, rewritten: [2]bool) !?Program {
    const linked = p.linked orelse return null;
    if (linked.valued) return null;
    const facts = &k.reuse.facts;
    const n = p.module.functions.items.len;
    const called = try a.alloc(u128, n);
    @memset(called, 0);
    for (k.used.items) |*x| called[x.function] = x.name;
    for (linked.replaced) |i| called[i] = 0;
    const attrs = try a.alloc(Program.Attrs, n);
    var rest: ArrayList(ssa.Function) = .empty;
    for (p.module.functions.items, called, attrs) |*f, name, *to| {
        to.* = .{ .attrs = f.attrs, .heap = f.system_heap };
        if (name == 0) try rest.append(a, f.*);
    }
    const places = try placesOf(k, a, linked.sites);
    var data: Data = undefined;
    inline for (comptime meta.fieldNames(Data)) |name| @field(data, name) = @field(p.module, name);

    // The program can have made another body of an instance.
    var functions: ArrayList(past.Names.Function) = .empty;
    for (k.used.items) |*x| {
        if (called[x.function] == 0) try functions.append(a, .{ .name = x.name, .number = x.function });
    }
    var named: past.Names = try .of(a, namer(k), &linked.parts);
    try functions.appendSlice(a, named.functions);
    named.functions = functions.items;
    const others = try othersOf(k, a, linked, rewritten) orelse return null;
    const closures = try a.alloc(Program.Closure, linked.closures.len);
    var q = k.db.worker(a, 0);
    for (closures, linked.closures) |*to, x| {
        to.* = .{ .def = x.def, .says = if (x.suspends) null else try k.says(&q, x.def) orelse return null };
    }
    var h = std.crypto.hash.Blake3.init(.{});
    for ([_]S{
        mem.sliceAsBytes(called), mem.sliceAsBytes(p.owners), p.module.rodata.items, p.module.globals.items,
        mem.asBytes(&n),
    }) |x| {
        h.update(x);
    }
    for (p.module.extern_syms.items) |name| {
        h.update(name);
        h.update("\x00");
    }
    // The native file can also name bodies made by the walk itself. Their
    // instructions, including the original numbers, must agree across walks.
    ssa.digest.add(&h, rest.items);
    var id: Key = undefined;
    h.final(&id);
    return .{
        .id = id,
        .root = id,
        .files = undefined,
        .shape = try k.shape(),
        .definitions = try .of(a, k.backing, facts),
        .called = called,
        .rows = &.{},
        .attrs = attrs,
        .rest = rest.items,
        .owners = p.owners,
        .module = data,
        .entry = p.entry,
        .spans = p.spans,
        .threads = p.threads,
        .begins = p.begins,
        .positions = k.positions,
        .sites = places.sites,
        .files_of_sites = places.files,
        .at = linked.at,
        .moved = others.moved,
        .numbers = others.numbers,
        .apart = others.apart,
        .closures = closures,
        .map = null,
        .notes = linked.notes,
        .parts = named,
        .limited = linked.limited,
        .symbols = linked.symbols,
        .threads_end = @intCast(p.module.globals.items.len),
    };
}

pub fn namer(k: *Kept) past.Namer {
    const Of = struct {
        fn typeOf(of: *anyopaque, t: T) A.Error!?u128 {
            const x: *Kept = @ptrCast(@alignCast(of));
            return x.sides[0].name(t);
        }

        fn itemOf(of: *anyopaque, d: Def) u128 {
            const x: *Kept = @ptrCast(@alignCast(of));
            return x.reuse.facts.name(d);
        }
    };
    return .{ .of = k, .type = Of.typeOf, .item = Of.itemOf };
}

/// Says where the instances lie, once their files are written. `rows` are by `Kept.used` where the first one is new:
/// it has all of them then, with the numbers of `p`.
pub fn locateRows(k: *const Kept, a: A, p: *Program, rows: ?[]const u32) !void {
    if (rows != null) p.moved, p.numbers, p.apart = .{ &.{}, &.{}, &.{} };
    const out = try a.alloc(u32, p.called.len);
    @memset(out, no_row);
    for (k.used.items, 0..) |*x, i| {
        if (p.called[x.function] != 0) {
            out[x.function] = if (rows) |r|
                r[i]
            else if (x.from == .held and x.from.held.file == 0)
                x.from.held.row
            else
                no_row;
        }
    }
    // A follow retains these numbers through renumbering. Grown.functions
    // clears the row of every body that it makes, including replacements.
    var rest: usize = 0;
    for (p.called, out, 0..) |name, *row, i| {
        if (name != 0) continue;
        defer rest += 1;
        if (k.followed == null) {
            if (p.rest[rest].machine == null and i < no_row - last_instance - 1) {
                row.* = no_row - 1 - @as(u32, @intCast(i));
            }
        } else if (p.rows[i] > last_instance) row.* = p.rows[i];
    }
    p.rows = out;
}

/// Which functions of `p` are as a row of the first file has them. `left`: what this build writes. Null where the
/// numbers in that file are of no program that is known.
pub fn standingIn(
    k: *const Kept,
    a: A,
    p: *const mono.Product,
    left: ?Kept.Left,
    next: ?*const Program,
) !?mono.Standing {
    const new = if (left) |x| x.rows else null;
    const about, const numbers = if (new != null) .{ left.?.about, k.numbers } else .{ k.rows_id, k.heads[0][1] };
    for ([_]Key{ numbers, k.root }) |x| if (mem.allEqual(u8, &x, 0)) return null;
    var file: Key = undefined;
    var h = std.crypto.hash.Blake3.init(.{});
    for ([_]S{ &about, &k.root }) |x| h.update(x);
    h.final(&file);
    if (k.followed != null) {
        var rows = k.standing.rows;
        if (new != null) {
            const all = try a.alloc(u32, rows.len);
            for (all, next.?.rows, 0..) |*to, row, i| to.* = if (next.?.there(i) == null) no_row else row;
            rows = all;
        }
        return .{ .file = file, .rows = rows, .numbers = k.standing.numbers };
    }
    const linked = p.linked orelse return null;
    const rows = try a.alloc(u32, p.module.functions.items.len);
    @memset(rows, no_row);
    for (k.used.items, 0..) |*x, i| {
        rows[x.function] = if (new) |r|
            r[i]
        else if (x.from == .held and x.from.held.file == 0)
            x.from.held.row
        else
            no_row;
    }
    // The new file has the numbers of this program.
    for ([_][]const u32{ linked.replaced, if (new == null) linked.moved else &.{} }) |list| {
        for (list) |i| {
            rows[i] = no_row;
        }
    }
    if (next) |program| {
        for (program.rows, rows) |row, *to| {
            if (row > last_instance and row != no_row) to.* = row;
        }
    }
    return .{ .file = file, .rows = rows };
}

/// By crate and name, what each file of the program's own crates is.
pub fn filesOf(k: *const Kept, a: A) !IdMap(u128, u128) {
    var out: IdMap(u128, u128) = .empty;
    const below = k.reuse.facts.crates;
    for (k.db.crates.unkept[below..], below..) |c, id| {
        var texts = c.texts.iterator();
        while (texts.next()) |e| {
            if (!e.value_ptr.part) {
                const x = e.value_ptr;
                const of = try out.getOrPutValue(a, nameOf(@intCast(id), x.file), 0);
                // A file can be in a crate more than once.
                of.value_ptr.* +%= x.tokens orelse
                    Text.tokensOf(x, c.sources()[@backingInt(e.key_ptr.*)].tokens.starts orelse continue);
            }
        }
    }
    return out;
}

pub fn nameOf(crate: u32, file: S) u128 {
    return @import("names/text.zig").digestOf(&.{ mem.asBytes(&crate), file });
}

pub fn placesOf(
    k: *Kept,
    a: A,
    list: []const mono.LinkedProgram.Location,
) !struct { sites: []const Program.Spot, files: []const Program.File } {
    var arena: std.heap.ArenaAllocator = .init(k.backing);
    defer arena.deinit();
    const scratch = arena.allocator();
    const facts = &k.reuse.facts;
    const states = try filesOf(k, scratch);
    var files: std.array_hash_map.Auto(u128, u128) = .empty;
    const sites = try a.alloc(Program.Spot, list.len);
    // What each was before the rows are in the order of their items.
    const from = try scratch.alloc(struct { item: Def, i: u32 }, sites.len);
    for (from, list, 0..) |*to, x, i| {
        const known = !x.by.isMade() and facts.position(x.by) != null;
        to.* = .{ .item = if (!known) .none else if (x.definition) x.by else facts.home(x.by), .i = @intCast(i) };
    }
    mem.sort(@TypeOf(from[0]), from, {}, struct {
        fn before(_: void, x: @TypeOf(from[0]), y: @TypeOf(from[0])) bool {
            return if (x.item.crate != y.item.crate)
                x.item.crate < y.item.crate
            else if (x.item.index != y.item.index)
                x.item.index < y.item.index
            else
                x.i < y.i;
        }
    }.before);
    var nodes: Nodes = .{ .k = k, .a = scratch };
    for (from, sites) |x, *to| {
        const it = &list[x.i];
        const text = (try Locations.in(k.db.crates.unkept[it.site.crate], it.site, it.called)).text;
        const name = nameOf(it.site.crate, text.file);
        const file = try files.getOrPutValue(a, name, states.get(name) orelse return error.InvalidRecord);
        to.* = .{
            .offset = it.offset,
            .file = @intCast(file.index),
            .item = x.item,
            .called = it.called,
            .node = if (x.item == Def.none)
                .unknown
            else if (it.definition)
                .declared
            else if (try nodes.find(x.item, it.site)) |n|
                .{ .of = n }
            else
                .unknown,
        };
    }
    const out = try a.alloc(Program.File, files.count());
    for (out, files.keys(), files.values()) |*to, name, state| to.* = .{ .name = name, .state = state };
    return .{ .sites = sites, .files = out };
}

/// The nodes of one item at a time.
const Nodes = struct {
    k: *Kept,
    a: A,
    item: Def = .none,
    list: []const Place = &.{},
    by_place: IdMap(Place, u32) = .empty,

    const Place = @FieldType(@FieldType(Site, "origin"), "place");

    fn of(n: *Nodes, item: Def) ![]const Place {
        if (n.item == item) return n.list;
        n.list = try n.k.reuse.facts.nodes(n.a, n.a, item);
        n.item = item;
        n.by_place.clearRetainingCapacity();
        for (n.list, 0..) |p, i| {
            const slot = try n.by_place.getOrPut(n.a, p);
            if (!slot.found_existing) slot.value_ptr.* = @intCast(i);
        }
        return n.list;
    }

    /// Null for a place in another item, or for a token that is not the node's own.
    fn find(n: *Nodes, item: Def, site: Site) !?u32 {
        const place = site.origin.place;
        if (item.crate != site.crate or place.node == .none) return null;
        if (n.k.db.crates.unkept[site.crate].ast(place.buffer).token(place.node) != site.origin.token) return null;
        _ = try n.of(item);
        return n.by_place.get(place);
    }
};

const Others = struct { moved: []const Program.Moved, numbers: []const Program.Number, apart: []const Program.Apart };

/// By name, what each instance of the second file asks for, as far as the last program says it.
fn askedOf(k: *const Kept, a: A) !IdMap(u128, Key) {
    var out: IdMap(u128, Key) = .empty;
    const l = k.last orelse return out;
    if (!l.about(k)) return out;
    try out.ensureTotalCapacity(a, @intCast(l.apart.len));
    for (l.apart) |*x| if (l.called[x.function] != 0) out.putAssumeCapacity(l.called[x.function], x.asks);
    return out;
}

/// What the files do not say about the numbers in the program.
fn othersOf(k: *Kept, a: A, linked: mono.LinkedProgram, rewritten: [2]bool) !?Others {
    var moved: ArrayList(Program.Moved) = .empty;
    var numbers: ArrayList(Program.Number) = .empty;
    var apart: ArrayList(Program.Apart) = .empty;
    var asking: ArrayList(Kept.Asking) = .empty;
    var next: usize = 0;
    const known = try askedOf(k, a);
    for (k.used.items) |*x| {
        const code = &x.record.result.code.?;
        while (next < linked.moved.len and linked.moved[next] < x.function) next += 1;
        const other = next < linked.moved.len and linked.moved[next] == x.function;
        const file: ?u1 = if (x.from == .held) x.from.held.file else null;
        if (other and !rewritten[file.?]) {
            try moved.append(a, .{
                .function = x.function,
                .start = @intCast(numbers.items.len),
                .len = @intCast(code.sites.len),
            });
            for (code.sites, x.numbers) |site, to| try numbers.append(a, .{ .at = site.at, .to = to });
        }
        if (rewritten[0] or file == 0) continue;
        try apart.append(a, .{
            .function = x.function,
            .asks = undefined,
            .known = try .of(a, code, x.numbers),
        });
        try asking.append(a, .{
            .key = x.key,
            .record = x.record,
            .asks = if (file == 1) known.get(x.name) else null,
        });
    }
    try k.askAll(asking.items);
    for (apart.items, asking.items) |*to, x| to.asks = x.asks orelse return null;
    return .{ .moved = moved.items, .numbers = numbers.items, .apart = apart.items };
}

/// Makes the program of `queue` from `l`. Else why it cannot.
pub fn follow(k: *Kept, l: *const Program, queue: *mono.Queue, workers: ?*work.WorkPool) !?S {
    const pool = workers orelse return "one thread";
    if (recursion.of(queue.q) != recursion.default) return "the crate has a recursion limit";
    if (k.files[0] == null) return "no instances are kept";
    if (!l.about(k)) return "the instances are of another program";
    const facts = &k.reuse.facts;
    const now = try definitions.Now.of(queue.scratch, k.backing, &l.definitions, facts) orelse
        return "the program has other crates";
    const declared = now.at != null or !mem.eql(u8, &l.shape, &try k.shape());
    if (declared) {
        if (!k.parts_hold) return "what the program made for itself can be another one now";
        if (l.definitions.rooted != try definitions.rootedIn(k.backing, facts)) {
            return "a definition that nobody asks for changed";
        }
    }
    const moved: definitions.Moved = try .of(queue.a, &now, l);
    var f: Follow = .{
        .k = k,
        .l = moved.program,
        .queue = queue,
        .pool = pool,
        .a = queue.a,
        .edited = try now.edited(queue.scratch),
        .declared = declared,
        .moved = moved,
    };
    return f.run();
}

pub const Follow = struct {
    k: *Kept,
    l: *const Program,
    queue: *mono.Queue,
    pool: *work.WorkPool,
    a: A,
    /// By position, the definitions that are new or are no longer what they were.
    edited: std.DynamicBitSetUnmanaged,
    /// More changed than the bodies of functions.
    declared: bool,
    moved: definitions.Moved,
    /// By function: a row that holds in the first file, a place in `Program.rest`, or in `again`.
    from: []From = &.{},
    /// Functions that are made again, or are in the second file.
    others: ArrayList(Other) = .empty,
    /// The code of those, with the numbers of `Program`.
    again: ArrayList(ssa.Function) = .empty,
    /// By function, what the last program knew of those that are not in the first file.
    apart: IdMap(u32, *const Program.Apart) = .empty,
    /// By the name of one of `others`, its row in each file where that no longer holds.
    old: IdMap(u128, [2]?u31) = .empty,
    patches: ArrayList(Patch) = .empty,

    pub const From = packed struct(u32) { at: u30, kind: enum(u2) { first, rest, again, gone } };
    const Other = struct {
        function: u32,
        asks: Key = @splat(0),
        known: Known = .{ .needs = &.{}, .data = &.{} },
        summary: ?record.Summary = null,
        made: ?record.Ahead.Made = null,
        key: T = undefined,
        numbers: []const u32 = &.{},
        /// It cannot be made from the old record. The replay must prove that nobody asks for it.
        lost: bool = false,
    };
    pub const Patch = struct { offset: u32, line: u32, column: u32 };

    pub fn isEdited(f: *const Follow, d: Def) bool {
        const facts = &f.k.reuse.facts;
        if (d.isMade()) return false;
        return if (facts.position(d) == null) false else f.edited.isSet(facts.position(facts.home(d)).?);
    }

    fn run(f: *Follow) !?S {
        var timer = @import("../accel/platform.zig").Timer.start();
        if (!f.starts()) return "the program starts with another function";
        // The first file can still have the reads of a piece that the second file dropped.
        for (f.l.parts.retired) |event| _ = f.k.stale_data.remove(event);
        if (try f.choose()) |why| return why;
        timer.lap("last choose");
        if (try f.remember()) |why| return why;
        var ahead = try record.Ahead.init(f.queue, f.pool) orelse return "each body is read once";
        defer ahead.close();
        const others = try f.remake(&ahead);
        if (others == .refused) return others.refused;
        timer.lap("last remake");
        // A declaration can limit what a function does, and only a function that is made again is asked for that.
        if (others == .same and !f.declared and f.k.stale_data.count() == 0 and try f.locate(true) == null) {
            timer.lap("last locate");
            for (f.others.items) |*x| try f.link(x);
            const why = try f.finish(f.l) orelse {
                timer.lap("last finish");
                return null;
            };
            f.forget();
            return why;
        }

        f.patches.clearRetainingCapacity();
        const p = switch (try @import("grown.zig").of(f, &ahead)) {
            .refused => |why| return why,
            .program => |p| p,
        };
        timer.lap("last grown");
        if (try f.finish(p)) |why| {
            f.forget();
            return why;
        }
        // What the files say of the parts stays about the last program that one can go on from.
        const read = if (f.queue.own) |own| own.close() else null;
        f.queue.own = null;
        if (!p.valued) {
            f.k.next = p.*;
            f.k.parts = read;
        }
        timer.lap("last finish");
        return null;
    }

    fn starts(f: *const Follow) bool {
        const owners = f.l.owners;
        const q = f.queue;
        if (q.jobs.items.len != 0) {
            for (q.jobs.items, 0..) |job, i| {
                if (i >= owners.len or owners[i] != q.ts.get(job.key).fn_def.def) return false;
            }
            return true;
        }
        const root = q.root.?;
        const main = if (root.harness != Def.none)
            root.harness
        else
            (@import("items/entry.zig").find(q.q, root) catch null) orelse return false;
        // What starts the program comes before it.
        return for (owners[0..@min(owners.len, 2)]) |d| {
            if (d == main) break true;
        } else false;
    }

    /// The instructions still hold, but they must ask for the new addresses when linked.
    fn needsData(f: *const Follow, i: usize) bool {
        const stale = &f.k.stale_data;
        if (stale.count() == 0 or f.l.notes == .none) return false;
        const notes = &f.l.notes.notes;
        const range = notes.bodies[i];
        for (notes.events[range.start..][0..range.len]) |e| {
            const key: @TypeOf(e) = switch (e.kind) {
                .piece, .wanted, .thread => e,
                .static => .{ .kind = .piece, .at = math.cast(u29, notes.homes[e.at]) orelse continue },
                else => continue,
            };
            if (stale.contains(key)) return true;
        }
        return false;
    }

    /// Says where each function comes from.
    fn choose(f: *Follow) !?S {
        const k = f.k;
        f.from = try f.queue.scratch.alloc(From, f.l.called.len);
        var rest: u30 = 0;
        for (f.l.called, f.l.rows, f.from, 0..) |name, row, *to, i| {
            const there = f.l.there(i) != null;
            if (name == 0) {
                if (there and i < f.l.owners.len and f.isEdited(f.l.owners[i])) {
                    return "the program makes an edited function for itself";
                }
                to.* = .{ .at = rest, .kind = if (there) .rest else .gone };
                rest += 1;
                continue;
            }
            if (!there) {
                to.* = .{ .at = 0, .kind = .gone };
                continue;
            }
            if (row != no_row and k.reuse.holdsBeside(row) and !f.needsData(i)) {
                to.* = .{ .at = @intCast(row), .kind = .first };
                continue;
            }
            to.* = .{ .at = @intCast(f.others.items.len), .kind = .again };
            try f.others.append(f.queue.scratch, .{ .function = @intCast(i) });
        }
        try f.find();
        var made: usize = 0;
        for (f.others.items) |x| made += @intFromBool(!k.rows.contains(f.l.called[x.function]));
        return if (made > f.l.called.len / 2) "too many functions changed" else null;
    }

    /// The rows that `others` have. Those that hold are where `Kept.take` finds them.
    fn find(f: *Follow) !void {
        const k = f.k;
        const a = f.queue.scratch;
        try f.old.ensureTotalCapacity(a, @intCast(f.others.items.len));
        for (f.others.items) |x| f.old.putAssumeCapacity(f.l.called[x.function], @splat(null));
        for (k.files, k.counts, 0..) |file, count, n| {
            if (file != null) {
                const r = k.graphOf(@intCast(n));
                for (0..count) |i| {
                    const name = r.nameBeside(i);
                    const at = f.old.getPtr(name) orelse continue;
                    if (r.holdsBeside(i)) {
                        try k.rows.put(k.a, name, .{ .file = @intCast(n), .row = @intCast(i) });
                    } else {
                        at[n] = @intCast(i);
                    }
                }
            }
        }
    }

    const Asked = union(enum) { same, others, refused: S };

    /// Makes what is in no file, and compares what it asks for.
    fn remake(f: *Follow, ahead: *record.Ahead) !Asked {
        const k = f.k;
        for (f.l.closures) |x| {
            if (f.isEdited(x.def)) {
                const now = try k.says(f.queue.q, x.def);
                if (x.says == null or now == null or !mem.eql(u8, &x.says.?, &now.?)) {
                    return .{ .refused = "the program has a table or a shim of a closure that is another one now" };
                }
            }
        }
        var keys: ArrayList(T) = try .initCapacity(f.queue.scratch, f.others.items.len);
        for (f.others.items) |*x| if (!x.lost) keys.appendAssumeCapacity(x.key);
        try ahead.these(keys.items);
        var symbols: std.StringHashMapUnmanaged(u32) = .empty;
        for (f.l.module.extern_syms.items, 0..) |name, i| try symbols.put(f.queue.scratch, name, @intCast(i));
        var asked: ArrayList(Kept.Asking) = try .initCapacity(f.queue.scratch, f.others.items.len);
        for (f.others.items) |*x| {
            if (x.lost) continue;
            const made = ahead.made.get(x.key) orelse
                return .{ .refused = "an edited function has a fault, or is the program's to make" };
            const from = made.from orelse return .{ .refused = "nobody keeps an edited function" };
            asked.appendAssumeCapacity(f.asking(x.function, x.key, from, made.record));
            x.made = made;
        }
        try k.askAll(asked.items);
        var same = true;
        var next: usize = 0;
        for (f.others.items) |*x| {
            if (x.lost) {
                same = false;
                continue;
            }
            const made = x.made.?;
            const ask = asked.items[next];
            next += 1;
            const now = ask.asks orelse {
                // A changed table can drop a method whose old instantiation no longer makes sense.
                // As for a missing key, Grown.back refuses the program if the function is still reachable.
                x.lost = true;
                same = false;
                continue;
            };
            same = same and mem.eql(u8, &now, &x.asks);
            if (!same) continue;
            // It can name now what it only mentioned.
            x.numbers = try x.known.at(f.a, &made.record.result.code.?, &symbols) orelse blk: {
                same = false;
                break :blk &.{};
            };
        }
        return if (same) .same else .others;
    }

    /// What the last program knew of each of `others`.
    fn remember(f: *Follow) !?S {
        const k = f.k;
        for (f.l.apart) |*x| try f.apart.put(f.queue.scratch, x.function, x);
        for (f.others.items) |*x| {
            const name = f.l.called[x.function];
            const gone = f.old.get(name).?;
            // The later file has what the last build made.
            const newest: Held = k.rows.get(name) orelse
                if (gone[1]) |row|
                    .{ .file = 1, .row = row }
                else if (gone[0]) |row|
                    .{ .file = 0, .row = row }
                else
                    return "a function of the last program is in no file";
            const old = try k.old(&k.sides[0], newest) orelse {
                x.lost = true;
                continue;
            };
            x.key = old.key;
            // Where its body named what is gone, it asks for something else now.
            const record_then = old.record orelse continue;
            x.summary = record_then.result.code.?.summary;
            if (f.apart.get(x.function)) |known| {
                x.asks = known.asks;
                x.known = known.known;
                continue;
            }
            // When the last program was kept, it was in the first file.
            const row = f.l.rows[x.function];
            if (row == no_row) return "a function of the last program is in no file";
            const first = try k.old(&k.sides[0], .{ .file = 0, .row = @intCast(row) });
            const then = (if (first) |it| it.record else null) orelse continue;
            const code = &then.result.code.?;
            x.asks = try k.asks(first.?.key, then) orelse return "a file has what it cannot have";
            x.known = try .of(f.a, code, try f.numbersOf(f.a, x.function, code));
        }
        return null;
    }

    /// For `Kept.askAll`. The last program knows it of a function that is still the one which that build left in the
    /// second file.
    pub fn asking(f: *const Follow, function: u32, key: T, from: record.From, r: *const record.Record) Kept.Asking {
        const known = if (from == .held and from.held.file == 1) f.apart.get(function) else null;
        return .{ .key = key, .record = r, .asks = if (known) |x| x.asks else null };
    }

    fn movedOf(f: *const Follow, function: u32) []const Program.Number {
        const i = std.sort.partitionPoint(Program.Moved, f.l.moved, function, struct {
            fn less(at: u32, x: Program.Moved) bool {
                return x.function < at;
            }
        }.less);
        if (i == f.l.moved.len or f.l.moved[i].function != function) return &.{};
        return f.l.numbers[f.l.moved[i].start..][0..f.l.moved[i].len];
    }

    fn numbersOf(f: *const Follow, a: A, function: u32, code: *const record.Code) ![]const u32 {
        const moved = f.movedOf(function);
        const out = try a.alloc(u32, code.sites.len);
        for (code.sites, out, 0..) |site, *to, i| {
            to.* = if (moved.len != 0) moved[i].to else record.numberAt(&code.function, site.at).*;
        }
        return out;
    }

    /// Where the caller locations are now. Two of them that were one record have to be one, and two that were not, two.
    /// `same`: the edited functions name those that they named.
    pub fn locate(f: *Follow, same: bool) !?S {
        const k = f.k;
        const l = f.l;
        const scratch = f.queue.scratch;
        const now = try filesOf(k, scratch);
        const changed = try scratch.alloc(bool, l.files_of_sites.len);
        for (changed, l.files_of_sites) |*to, x| to.* = now.get(x.name) != x.state;
        var there: Records = .{ .f = f };
        var nodes: Nodes = .{ .k = k, .a = scratch };
        // The files of those that edited functions had.
        var files: IdMap(u32, u128) = .empty;
        for (l.sites) |*x| {
            if (changed[x.file]) {
                const file = l.files_of_sites[x.file].name;
                const site: Site = switch (x.node) {
                    .unknown => return "a caller location stands in no function that is known",
                    .declared => @import("mono/dispatch.zig").definitionSite(f.queue.q, x.item),
                    // What it asks for now is in `others`.
                    .of => |n| if (f.isEdited(x.item)) {
                        try files.put(scratch, x.offset, file);
                        continue;
                    } else blk: {
                        const place = (try nodes.of(x.item))[n];
                        break :blk .{
                            .crate = x.item.crate,
                            .origin = .{
                                .place = place,
                                .token = k.db.crates.unkept[x.item.crate].ast(place.buffer).token(place.node),
                            },
                        };
                    },
                };
                if (try there.add(site, x.called, x.offset, file)) |why| return why;
            }
        }
        if (!same) return null;
        for (f.others.items) |*x| {
            for (x.made.?.record.needs, x.known.needs) |need, n| {
                if (need == .site) {
                    if (need.site.site.crate < k.reuse.facts.crates) continue;
                    if (n == unknown) return "a caller location that nobody names";
                    if (try there.add(need.site.site, need.site.called, n, files.get(n))) |why| return why;
                }
            }
        }
        // One that nobody names any more would not be there.
        for (l.sites) |*x| {
            if (changed[x.file] and !there.by_offset.contains(x.offset)) {
                if (l.map) |*m| if (m.numbers.globals.within(x.offset) == null) continue;
                return "a caller location is gone";
            }
        }
        return null;
    }

    const Records = struct {
        f: *Follow,
        by_place: IdMap(Place, u32) = .empty,
        by_offset: IdMap(u32, Place) = .empty,

        const Place = struct { file: u128, line: u32, column: u32 };

        /// `file`: the one that the record names. An edit can move its line there, and no other file has its text.
        fn add(r: *Records, site: Site, called: bool, offset: u32, file: ?u128) !?S {
            const f = r.f;
            const at = try Locations.in(f.k.db.crates.unkept[site.crate], site, called);
            const where = at.text.noted(at.byte);
            const place: Place = .{
                .file = nameOf(site.crate, at.text.file),
                .line = where.line,
                .column = where.column,
            };
            if (file) |name| if (name != place.file) return "a caller location is in another file";
            const there = try r.by_place.getOrPut(f.queue.scratch, place);
            if (there.found_existing and there.value_ptr.* != offset) return "two caller locations are one now";
            there.value_ptr.* = offset;
            const other = try r.by_offset.getOrPut(f.queue.scratch, offset);
            if (other.found_existing) {
                return if (meta.eql(other.value_ptr.*, place)) null else "one caller location is two now";
            }
            other.value_ptr.* = place;
            try f.patches.append(f.a, .{ .offset = offset, .line = where.line, .column = where.column });
            return null;
        }
    };

    /// The program is walked after all.
    fn forget(f: *Follow) void {
        f.queue.out.module = .{ .word = f.queue.out.module.word };
        f.k.restart();
    }

    /// The first file is written again, so `Kept.used` gets what the program has from there. It then has all.
    fn take(f: *Follow, p: *const Program) !?S {
        const k = f.k;
        var functions: ArrayList(u32) = .empty;
        for (f.from, 0..) |from, i| if (from.kind == .first) try functions.append(f.queue.scratch, @intCast(i));
        const list = try k.used.addManyAsSlice(k.a, functions.items.len);
        var t: Taking = .{ .f = f, .p = p, .functions = functions.items, .list = list };
        k.team.few(math.divCeil(usize, list.len, k.at_once) catch unreachable, &t, Taking.some);
        switch (t.wrong.load(.monotonic)) {
            0 => {},
            Taking.gone => return "the code of a function in the file is damaged",
            else => |n| return @as(A.Error, @errorCast(@errorFromInt(n))),
        }
        for (list) |x| try k.summaries.put(k.a, x.key, x.record.result.code.?.summary);
        return null;
    }

    const Taking = struct {
        f: *const Follow,
        p: *const Program,
        functions: []const u32,
        list: []Kept.Used,
        wrong: std.atomic.Value(u16) = .init(0),

        const gone = math.maxInt(u16);

        fn some(t: *Taking, lane: usize, i: usize) void {
            const at = i * t.f.k.at_once;
            const end = @min(t.list.len, at + t.f.k.at_once);
            for (t.functions[at..end], t.list[at..end]) |function, *to| {
                const x = t.one(&t.f.k.sides[lane], function) catch |err|
                    return t.wrong.store(@intFromError(err), .monotonic);
                to.* = x orelse return t.wrong.store(gone, .monotonic);
            }
        }

        fn one(t: *Taking, side: *Kept.Side, function: u32) A.Error!?Kept.Used {
            const k = t.f.k;
            const held: Held = .{ .file = 0, .row = @intCast(t.f.from[function].at) };
            const old = try k.old(side, held) orelse return null;
            const r = old.record orelse return null;
            return .{
                .name = t.p.called[function],
                .key = old.key,
                .record = r,
                .from = .{ .held = held },
                // Before `finish` gives the code those that the program has.
                .numbers = try t.f.numbersOf(k.a, function, &r.result.code.?),
                .function = function,
                .stays = t.f.movedOf(function).len == 0,
            };
        }
    };

    /// The program links one of `others`, with the numbers that it had.
    fn link(f: *Follow, x: *Other) !void {
        const k = f.k;
        const code = &x.made.?.record.result.code.?;
        std.debug.assert(!x.lost);
        var it = if (x.made.?.from.? == .held) code.function else try record.link(f.a, code, x.numbers);
        if (x.made.?.from.? == .held) {
            try record.part(f.a, &it);
            _ = record.number(&it, code.sites, x.numbers);
        }
        std.debug.assert(f.from[x.function].kind == .again and f.from[x.function].at == f.again.items.len);
        try f.again.append(f.a, it);
        try Kept.use(k, x.function, x.key, x.made.?.record, x.made.?.from.?, x.numbers);
        try k.summaries.put(k.a, x.key, x.summary);
    }

    /// Gives the queue the program `p`. Else why not, and what it has then is of no use.
    fn finish(f: *Follow, p: *const Program) !?S {
        const k = f.k;
        const a = f.a;
        const out = f.queue.out;
        if (f.moved.left(p)) return nameless;
        out.module = .{ .word = out.module.word };
        const map = if (p.map) |*m| m else null;
        if (map) |m| {
            m.data(a, f.queue.scratch, &p.module, p.notes.notes.pieces, p.threads_end, &out.module) catch |err|
                return if (err == error.Gone) nameless else err;
        } else {
            inline for (comptime meta.fieldNames(Data)) |name| {
                @field(out.module, name) = try copy(a, @field(p.module, name));
            }
            for (out.module.extern_syms.items, 0..) |name, i| try out.module.extern_sym_map.put(a, name, @intCast(i));
        }
        const lines = out.module.globals.items;
        for (f.patches.items) |x| {
            const at = if (map) |m| m.numbers.globals.within(x.offset) orelse continue else x.offset;
            mem.writeInt(u32, lines[at + p.at[0] ..][0..4], x.line, .little);
            mem.writeInt(u32, lines[at + p.at[1] ..][0..4], x.column, .little);
        }
        const whole = k.many();
        if (whole) if (try f.take(p)) |why| return why;
        const used = try a.alloc(u8, Kept.setSize(k.counts[0]));
        @memset(used, 0);
        const functions = &out.module.functions;
        const count = if (map) |m| m.askers.len else f.from.len;
        try functions.resize(a, count);
        for (f.from, 0..) |from, i| switch (from.kind) {
            .gone => {},
            .first => used[from.at / 8] |= @as(u8, @intFromBool(!whole)) << @intCast(from.at % 8),
            .rest, .again => {
                const to = &functions.items[p.there(i).?];
                to.* = if (from.kind == .rest) try copy(a, p.rest[from.at]) else f.again.items[from.at];
                if (map) |m| {
                    if (to.machine) |x| {
                        to.machine = m.machine(a, x) catch |err| return if (err == error.Gone) nameless else err;
                    }
                }
            },
        };
        // The numbers that last. The program that has them can go before the machine code is made.
        const standing = try a.alloc(u32, f.from.len);
        @memset(standing, no_row);
        var all: Each = .{ .f = f, .p = p, .standing = standing };
        f.pool.parallelFor(f.from.len, &all, Each.one);
        switch (all.wrong.load(.monotonic)) {
            .nothing => {},
            .names => return nameless,
            .code => return "the code of a function in the file is damaged",
        }
        k.followed = used;
        k.standing = .{ .rows = standing, .numbers = if (map) |m| try copy(a, &m.numbers) else null };
        k.numbers = p.id;
        k.root = p.root;
        k.positions = p.positions;
        if (!p.valued) k.callers = p.files_of_sites;
        out.owners = try ownersOf(a, p, count);
        out.entry = p.there(p.entry) orelse return nameless;
        out.spans = try spansOf(a, map, p.spans);
        out.threads = try threadsOf(a, map, out.module.threads, p.threads);
        out.begins = p.begins;
        out.apart = true;
        return null;
    }

    const nameless = "a part of the program names one that is gone";

    const Each = struct {
        f: *const Follow,
        p: *const Program,
        standing: []u32,
        wrong: std.atomic.Value(enum(u8) { nothing, names, code }) = .init(.nothing),

        fn one(e: *Each, i: usize, _: *work.WorkerCtx) void {
            const f = e.f;
            const from = f.from[i];
            if (from.kind == .gone) return;
            const n = e.p.there(i) orelse return;
            const to = &f.queue.out.module.functions.items[n];
            var other = from.kind != .first;
            if (from.kind == .first) {
                to.* = f.k.function(.{ .file = 0, .row = @intCast(from.at) }) orelse
                    return e.wrong.store(.code, .monotonic);
                for (f.movedOf(@intCast(i))) |x| {
                    const own = record.numberAt(to, x.at);
                    if (own.* == x.to) continue;
                    own.* = x.to;
                    other = true;
                }
            }
            if (from.kind != .rest) {
                to.attrs = e.p.attrs[i].attrs;
                to.system_heap = e.p.attrs[i].heap;
            }
            if (e.p.map) |*m| {
                m.body(to) catch return e.wrong.store(.names, .monotonic);
            }
            if (!other) e.standing[i] = @intCast(from.at);
            if (from.kind == .rest and e.p.rows[i] > last_instance) e.standing[i] = e.p.rows[i];
        }
    };
};

/// What each function was made from. Code that no item stands for is named by its number.
fn ownersOf(a: A, p: *const Program, count: usize) ![]const Def {
    const m = if (p.map) |*x| x else return copy(a, p.owners);
    const out = try a.alloc(Def, count);
    @memset(out, .none);
    for (p.owners, 0..) |d, i| {
        if (m.numbers.functions[i] != renumber.gone) {
            const to = m.numbers.functions[i];
            out[to] = if (d.isMade() and d != Def.none and d.index != 0) try .init(.made, to + 1) else d;
        }
    }
    // The program's entry comes last, and is made from nothing.
    return if (count != 0 and out[count - 1] == Def.none) out[0 .. count - 1] else out;
}

fn spansOf(a: A, map: ?*const Map, all: @FieldType(mono.Product, "spans")) !@FieldType(mono.Product, "spans") {
    const m = map orelse return copy(a, all);
    const out = try a.alloc(@typeInfo(@TypeOf(all)).pointer.child, all.len);
    var n: usize = 0;
    for (all) |x| {
        out[n] = x;
        out[n].at = (if (x.global) m.numbers.globals else m.numbers.rodata).within(x.at) orelse continue;
        n += 1;
    }
    return out[0..n];
}

/// The thread-locals go by their numbers.
fn threadsOf(
    a: A,
    map: ?*const Map,
    block: ssa.Threads,
    all: @FieldType(mono.Product, "threads"),
) !@FieldType(mono.Product, "threads") {
    const m = map orelse return copy(a, all);
    const order = try Map.order(a, m.numbers.threads);
    if (all.len == 0) return &.{};
    const out = try a.alloc(@typeInfo(@TypeOf(all)).pointer.child, order.len);
    for (out, order, block.offsets[0..order.len]) |*to, i, offset| {
        to.* = all[i];
        to.at = block.at + offset;
    }
    return out;
}

/// `v` with all that it points to. The file that `Program` is in can be closed before the program is done.
pub fn copy(a: A, v: anytype) A.Error!@TypeOf(v) {
    const V = @TypeOf(v);
    switch (@typeInfo(V)) {
        .pointer => |p| {
            if (p.size == .one) {
                const out = try a.create(p.child);
                out.* = try copy(a, v.*);
                return out;
            }
            const out = try a.alloc(p.child, v.len);
            if (comptime @import("../store/dense.zig").dense(p.child)) {
                @memcpy(out, v);
            } else for (out, v) |*to, x| {
                to.* = try copy(a, x);
            }
            return out;
        },
        .optional => return if (v) |x| try copy(a, x) else null,
        .@"struct" => |s| {
            if (s.layout == .@"packed") return v;
            if (comptime @hasDecl(V, "Field") and @hasDecl(V, "Slice")) return v.clone(a);
            if (comptime @hasField(V, "items") and @hasField(V, "capacity")) {
                return .fromOwnedSlice(try copy(a, v.items));
            }
            var out: V = undefined;
            inline for (comptime meta.fieldNames(V)) |name| @field(out, name) = try copy(a, @field(v, name));
            return out;
        },
        .@"union" => return switch (v) {
            inline else => |x, tag| @unionInit(V, @tagName(tag), try copy(a, x)),
        },
        else => return v,
    }
}

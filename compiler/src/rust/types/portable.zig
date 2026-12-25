//! Checked bodies and graphs of one crate as bytes that every program can read. A program numbers its crates, terms and
//! symbols as it meets them, so a record has numbers of its own, by the order in which it met them, and tables that say
//! what they are. `Writer` makes a record of what a program found out, `Record` reads one in place.
//! Two programs that found out the same about a crate make the same bytes.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("ty.zig");
const squeeze = @import("../../fast/squeeze.zig");
const IdMap = @import("../map.zig").Map;
const Symbols = @import("../symbols.zig").Symbols;
const Def = ids.Def;
const Symbol = ids.Symbol;
const Term = ty.Term;
const Arg = ty.Arg;
const Kind = ty.Kind;
const A = std.mem.Allocator;
const blocks = @import("../../fast/blocks.zig");
const Team = @import("../../fast/team.zig").Team;
pub const Sum = std.hash.Wyhash;
const ArrayList = std.ArrayList;
const atomic = std.atomic;
const math = std.math;
const mem = std.mem;

fn numbered(comptime T: type) bool {
    return T == Term or T == Arg or T == Def or T == Symbol;
}

/// A crate has one file for what each stage finds out, so that a change to a later one keeps those of the earlier.
pub const Part = enum(u2) { checked, graph, contracts };
pub const Records = [std.enums.values(Part).len]?*Record;
/// `asked` is one row at item 0.
pub const Topic = enum(u32) { checked, graph, graph_in_const, asked, instance, names, contracts };
/// Stands for all of a program's own crates, where definitions go by names that an edit elsewhere leaves alone.
pub const own_key: Key = @splat(0xff);
const own_crate = math.maxInt(u11);
/// The definitions of a program's own crates, which are those from `below` on, with a name for each.
pub const Own = struct {
    offsets: []const usize,
    below: usize,
    names: []const u128,

    fn position(o: Own, d: Def) ?usize {
        if (d.isMade() or d == Def.none or d.crate >= o.offsets.len) return null;
        const at = o.offsets[d.crate] + d.index;
        return if (at < o.below) null else at - o.below;
    }
};
/// Where the bytes of one answer are. Sorted by `item`, then by `topic`.
pub const Row = extern struct {
    item: u32,
    topic: Topic,
    /// Counts from the start of the bodies.
    at: u64,
    len: u32,
    /// Bytes at the start that are read once. A graph's columns follow and are read by each instance.
    front: u32,
    sum: u64,

    fn before(_: void, x: Row, y: Row) bool {
        return order(.{ x.item, x.topic }, y) == .lt;
    }

    fn order(key: struct { u32, Topic }, y: Row) math.Order {
        const items = math.order(key[0], y.item);
        return if (items != .eq) items else math.order(@backingInt(key[1]), @backingInt(y.topic));
    }
};

/// Names a crate in every program: `verdicts.zig` gives a crate the key of all that it is made from.
pub const Key = [32]u8;
const magic: u64 = 0x32797064_6f625a42;
pub const Header = extern struct {
    /// Of all that follows, up to the bodies.
    sum: u64 = 0,
    magic: u64 = magic,
    key: Key,
    /// Of the sources of the stages whose answers `asked` holds.
    above: Key,
    crates: u32,
    symbols: u32,
    terms: u32,
    rows: u32,
    text: u32,
    term_bytes: u32,
    bodies: u64,

    pub fn plan(h: *const Header) [7]usize {
        // The keys, the ends of the symbols and their text, the ends of the terms and their bytes, the rows, the
        // bodies.
        const sizes = [_]usize{
            @as(usize, h.crates) * @sizeOf(Key), @as(usize, h.symbols) * 4,
            h.text,                              @as(usize, h.terms) * 4,
            h.term_bytes,                        @as(usize, h.rows) * @sizeOf(Row),
        };
        var at: [7]usize = undefined;
        at[0] = @sizeOf(Header);
        for (sizes, 0..) |size, i| at[i + 1] = mem.alignForward(usize, at[i] + size, 8);
        return at;
    }
};

pub const Writer = struct {
    /// Freed all at once.
    a: A,
    ts: ty.Types,
    text: *const Symbols,
    crates: ArrayList(u11) = .empty,
    crate_of: IdMap(u32, u32) = .empty,
    symbols: ArrayList(Symbol) = .empty,
    symbol_of: IdMap(Symbol, u32) = .empty,
    term_ends: ArrayList(u32) = .empty,
    term_bytes: ArrayList(u8) = .empty,
    term_of: IdMap(Term, u32) = .empty,
    rows: ArrayList(Row) = .empty,
    bodies: ArrayList(u8) = .empty,
    above: Key = @splat(0),
    /// Names the definitions of the program's own crates. The caller writes `own_names` as a row, and
    /// `own_positions`, where they stand now, for whoever looks for them.
    own: ?Own = null,
    own_names: ArrayList(u128) = .empty,
    own_positions: ArrayList(u32) = .empty,
    own_of: IdMap(u32, u32) = .empty,
    /// In the order of their numbers.
    terms: ArrayList(Term) = .empty,
    /// Has a number for all that this one writes, and nobody adds to it meanwhile. The rows of this one are a part of
    /// its file: see `join`.
    given: ?*const Writer = null,
    /// How many bytes of bodies the caller has that come before those in `bodies`.
    apart: u64 = 0,
    /// `squeeze` asks for numbers where nothing can fail.
    failed: ?error{ OutOfMemory, GapMadeItem, TooManyDefinitions } = null,

    pub const Bytes = squeeze.WriterBy(*Writer);
    pub const Error = error{ OutOfMemory, GapMadeItem, TooManyDefinitions, GapBodySize, TornRecord };

    pub fn moves(comptime V: type) bool {
        return numbered(V);
    }

    pub fn out(w: *Writer, comptime V: type, v: V) V {
        return w.number(V, v) catch |err| {
            w.failed = err;
            return v;
        };
    }

    fn number(w: *Writer, comptime V: type, v: V) !V {
        if (V == Term) return w.term(v);
        if (V == Arg) return .of(v.sort, try w.term(v.term()));
        if (V == Def) {
            if (v == Def.none) return v;
            if (v.isMade()) return error.GapMadeItem;
            const mine = if (w.own) |own| own.position(v) else null;
            const n = try w.crate(if (mine != null) own_crate else v.crate);
            const index = if (mine) |at|
                math.cast(@FieldType(Def, "index"), try w.definition(@intCast(at))) orelse
                    return error.TooManyDefinitions
            else
                v.index;
            return .init(@fromBackingInt(n), index);
        }
        return if (v == .empty) v else w.symbol(v);
    }

    fn crate(w: *Writer, c: u11) A.Error!u32 {
        if (w.given) |g| return g.crate_of.get(c).?;
        const slot = try w.crate_of.getOrPut(w.a, c);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(w.crates.items.len);
            try w.crates.append(w.a, c);
        }
        return slot.value_ptr.*;
    }

    /// The number of the program's own definition at position `at`.
    fn definition(w: *Writer, at: u32) A.Error!u32 {
        if (w.given) |g| return g.own_of.get(at).?;
        const slot = try w.own_of.getOrPut(w.a, at);
        if (!slot.found_existing) {
            slot.value_ptr.* = @intCast(w.own_names.items.len);
            try w.own_names.append(w.a, w.own.?.names[at]);
            try w.own_positions.append(w.a, at);
        }
        return slot.value_ptr.*;
    }

    fn symbol(w: *Writer, x: Symbol) A.Error!Symbol {
        if (w.given) |g| return @fromBackingInt(g.symbol_of.get(x).?);
        const slot = try w.symbol_of.getOrPut(w.a, x);
        if (!slot.found_existing) {
            try w.symbols.append(w.a, x);
            slot.value_ptr.* = @intCast(w.symbols.items.len);
        }
        return @fromBackingInt(slot.value_ptr.*);
    }

    /// Numbers all that `x` has, in its order. After the writers of all parts of a list, in the order of the list, each
    /// thing has the number that one writer of the whole list gives it.
    pub fn take(w: *Writer, x: *const Writer) !void {
        for (x.crates.items) |c| _ = try w.crate(c);
        for (x.own_positions.items) |at| _ = try w.definition(at);
        for (x.symbols.items) |s| _ = try w.symbol(s);
        for (x.terms.items) |t| _ = try w.term(t);
    }

    /// Puts `rows` behind those that are there. A writer that has the numbers of this one wrote them, with `len` bytes
    /// of bodies, which stay with the caller. `settle` comes after.
    pub fn join(w: *Writer, rows: []const Row, len: usize) !void {
        std.debug.assert(w.bodies.items.len == 0);
        try w.rows.ensureUnusedCapacity(w.a, rows.len);
        for (rows) |from| {
            var to = from;
            to.at += w.apart;
            w.rows.appendAssumeCapacity(to);
        }
        w.apart += len;
    }

    /// Gives rows that were joined the sums of their bytes. The first starts where `bodies` do.
    pub fn settle(rows: []Row, bodies: []const u8) void {
        if (rows.len == 0) return;
        const first = rows[0].at;
        for (rows) |*x| x.sum = Sum.hash(x.at, bodies[@intCast(x.at - first)..][0..x.len]);
    }

    fn term(w: *Writer, t: Term) error{ OutOfMemory, GapMadeItem, TooManyDefinitions }!Term {
        if (ty.isKnown(t)) return t;
        std.debug.assert(!t.isLocal());
        if (w.given) |g| return @fromBackingInt(g.term_of.get(t).?);
        if (w.term_of.get(t)) |n| return @fromBackingInt(n);
        const kind = w.ts.get(t);
        // The parts come first, so that a reader ends, and so that nothing is added while this one is written.
        switch (kind) {
            .list => |items| for (items) |x| {
                _ = try w.term(x.term());
            },
            inline else => |x| if (@typeInfo(@TypeOf(x)) == .@"struct")
                inline for (comptime std.meta.fieldNames(@TypeOf(x))) |name| {
                    const F = @FieldType(@TypeOf(x), name);
                    if (F == Term) _ = try w.term(@field(x, name));
                    if (F == Arg) _ = try w.term(@field(x, name).term());
                },
        }
        var b: Bytes = .{ .by = w, .a = w.a, .bytes = w.term_bytes };
        const at = b.bytes.items.len;
        try b.one(Kind, &kind);
        w.term_bytes = b.bytes;
        // A term with a number, whose bytes name nothing, would pass in the next body that has it.
        if (w.failed) |err| {
            w.term_bytes.shrinkRetainingCapacity(at);
            return err;
        }
        try w.term_ends.append(w.a, math.cast(u32, w.term_bytes.items.len) orelse return error.OutOfMemory);
        const n: u32 = @intCast(ty.known_terms + w.term_ends.items.len - 1);
        try w.term_of.put(w.a, t, n);
        try w.terms.append(w.a, t);
        const mine: Term = @fromBackingInt(n);
        if (mine.isLocal()) return error.OutOfMemory;
        return mine;
    }

    /// `a` is where the bytes grow.
    pub fn bytes(w: *Writer, a: A) Bytes {
        return .{ .by = w, .a = a };
    }

    /// The next row starts at a multiple of `n`, which divides 8.
    pub fn alignTo(w: *Writer, n: usize) !void {
        try w.bodies.appendNTimes(w.a, 0, mem.alignForward(usize, w.bodies.items.len, n) - w.bodies.items.len);
    }

    /// Keeps the answer that `parts` hold. The first of them is read once, and the others by each instance.
    pub fn row(w: *Writer, item: u32, topic: Topic, parts: []const []const u8) !void {
        if (w.failed) |err| return err;
        const at = w.bodies.items.len;
        for (parts) |x| try w.bodies.appendSlice(w.a, x);
        const all = w.bodies.items[at..];
        // One that writes a part does not know where it goes.
        try w.rows.append(w.a, .{
            .item = item,
            .topic = topic,
            .at = w.apart + at,
            .len = math.cast(u32, all.len) orelse return error.GapBodySize,
            .front = @intCast(parts[0].len),
            .sum = if (w.given == null) Sum.hash(w.apart + at, all) else 0,
        });
    }

    /// The whole file. `keys` names each crate of the program, by its number there.
    pub fn finish(w: *Writer, key: Key, keys: []const Key) ![]align(8) const u8 {
        std.debug.assert(w.apart == 0);
        const front = try w.start(key, keys, .{});
        const all = try w.a.alignedAlloc(u8, .@"8", front.len + w.bodies.items.len);
        @memcpy(all[0..front.len], front);
        @memcpy(all[front.len..], w.bodies.items);
        return all;
    }

    /// How long `start` is once there are `rows` rows, which name nothing new.
    pub fn room(w: *const Writer, rows: usize) error{GapBodySize}!usize {
        var text: usize = 0;
        for (w.symbols.items) |x| text += w.text.get(x).len;
        const head: Header = .{
            .key = undefined,
            .above = undefined,
            .crates = @intCast(w.crates.items.len),
            .symbols = @intCast(w.symbols.items.len),
            .terms = @intCast(w.term_ends.items.len),
            .rows = @intCast(rows),
            .text = math.cast(u32, text) orelse return error.GapBodySize,
            .term_bytes = @intCast(w.term_bytes.items.len),
            .bodies = 0,
        };
        return head.plan()[6];
    }

    /// What comes before the bodies.
    pub fn start(w: *Writer, key: Key, keys: []const Key, team: Team) ![]align(8) const u8 {
        mem.sortUnstable(Row, w.rows.items, {}, Row.before);
        const crates = try w.a.alloc(Key, w.crates.items.len);
        for (w.crates.items, crates) |n, *to| to.* = if (w.own != null and n == own_crate) own_key else keys[n];
        var text: ArrayList(u8) = .empty;
        const ends = try w.a.alloc(u32, w.symbols.items.len);
        for (w.symbols.items, ends) |x, *end| {
            try text.appendSlice(w.a, w.text.get(x));
            end.* = math.cast(u32, text.items.len) orelse return error.GapBodySize;
        }
        var head: Header = .{
            .key = key,
            .above = w.above,
            .crates = @intCast(crates.len),
            .symbols = @intCast(ends.len),
            .terms = @intCast(w.term_ends.items.len),
            .rows = @intCast(w.rows.items.len),
            .text = @intCast(text.items.len),
            .term_bytes = @intCast(w.term_bytes.items.len),
            .bodies = w.apart + w.bodies.items.len,
        };
        const at = head.plan();
        const all = try w.a.alignedAlloc(u8, .@"8", at[6]);
        @memset(all, 0);
        const parts = [_][]const u8{
            mem.sliceAsBytes(crates), mem.sliceAsBytes(ends),
            text.items,               mem.sliceAsBytes(w.term_ends.items),
            w.term_bytes.items,       mem.sliceAsBytes(w.rows.items),
        };
        for (parts, at[0..parts.len]) |x, first| @memcpy(all[first..][0..x.len], x);
        @memcpy(all[0..@sizeOf(Header)], mem.asBytes(&head));
        head.sum = blocks.sum(team, all[8..at[6]]);
        @memcpy(all[0..8], mem.asBytes(&head.sum));
        return all;
    }
};

/// A file of `Writer.finish`, read in place, with the numbers of one program. Many threads read it.
pub const Record = struct {
    ts: ty.Types,
    text: *Symbols,
    head: *const Header,
    crates: []const u11,
    symbol_ends: []const u32,
    symbol_text: []const u8,
    term_ends: []const u32,
    term_bytes: []const u8,
    rows: []const Row,
    bodies: []const u8,
    /// The numbers in the program, one more, or 0 where nobody asked. Threads that ask at once find the same.
    symbols: []atomic.Value(u32),
    terms: []atomic.Value(u32),
    /// What `own_names` of the writer are in this program. A name that is gone is `Def.none`.
    own: ?[]const Def = null,
    /// Answers that could not be read and were made again.
    missed: atomic.Value(u32) = .init(0),

    pub const Error = ty.Error || error{ TornRecord, OutOfStep };
    /// One reader of a record. Nobody else learns that it failed.
    pub const Reading = struct {
        of: *Record,
        /// `squeeze` asks for numbers where nothing can fail.
        failed: ?Error = null,

        const Bytes = squeeze.ReaderBy(*Reading);

        pub fn moves(comptime V: type) bool {
            return numbered(V);
        }

        pub fn in(r: *Reading, comptime V: type, v: V) V {
            return r.of.number(V, v) catch |err| {
                r.failed = err;
                return if (V == Term) .err else if (V == Arg) .of(.ty, .err) else if (V == Def) .none else .empty;
            };
        }

        /// After each read of a `Bytes`.
        pub fn sound(r: *const Reading) Error!void {
            if (r.failed) |err| return err;
        }

        pub fn reader(r: *Reading, bytes: []const u8) Bytes {
            return .{ .by = r, .bytes = bytes };
        }
    };

    /// `of` finds the crate with a key in the program. `bytes` outlives the record.
    pub fn open(
        a: A,
        bytes: []align(8) const u8,
        key: Key,
        ts: ty.Types,
        text: *Symbols,
        of: *const std.AutoHashMapUnmanaged(Key, u11),
        team: Team,
    ) (Error || error{ OtherRecord, MissingCrate })!*Record {
        if (bytes.len < @sizeOf(Header)) return error.TornRecord;
        const head: *const Header = @ptrCast(bytes.ptr);
        if (head.magic != magic) return error.TornRecord;
        const at = head.plan();
        if (at[6] > bytes.len or bytes.len - at[6] != head.bodies or head.sum != blocks.sum(team, bytes[8..at[6]])) {
            return error.TornRecord;
        }
        if (!mem.eql(u8, &head.key, &key)) return error.OtherRecord;
        const crates = try a.alloc(u11, head.crates);
        for (crates, 0..) |*to, i| {
            const name = bytes[at[0] + i * @sizeOf(Key) ..][0..@sizeOf(Key)];
            to.* = if (mem.eql(u8, name, &own_key)) own_crate else of.get(name.*) orelse return error.MissingCrate;
        }
        const r = try a.create(Record);
        r.* = .{
            .ts = .{ .global = ts.global },
            .text = text,
            .head = head,
            .crates = crates,
            .symbol_ends = @ptrCast(@alignCast(bytes[at[1]..][0 .. @as(usize, head.symbols) * 4])),
            .symbol_text = bytes[at[2]..][0..head.text],
            .term_ends = @ptrCast(@alignCast(bytes[at[3]..][0 .. @as(usize, head.terms) * 4])),
            .term_bytes = bytes[at[4]..][0..head.term_bytes],
            .rows = @ptrCast(@alignCast(bytes[at[5]..][0 .. @as(usize, head.rows) * @sizeOf(Row)])),
            .bodies = bytes[at[6]..],
            .symbols = try a.alloc(atomic.Value(u32), head.symbols),
            .terms = try a.alloc(atomic.Value(u32), head.terms),
        };
        @memset(r.symbols, .init(0));
        @memset(r.terms, .init(0));
        return r;
    }

    fn number(r: *Record, comptime V: type, v: V) Error!V {
        if (V == Term) return r.term(v);
        if (V == Arg) return .of(v.sort, try r.term(v.term()));
        if (V == Def) {
            if (v == Def.none) return v;
            if (v.crate >= r.crates.len) return error.TornRecord;
            if (r.own) |own| {
                if (r.crates[v.crate] == own_crate) {
                    if (v.index >= own.len or own[v.index] == Def.none) return error.TornRecord;
                    return own[v.index];
                }
            }
            return .{ .index = v.index, .crate = r.crates[v.crate] };
        }
        if (v == .empty) return v;
        const i = @backingInt(v) - 1;
        if (i >= r.symbols.len) return error.TornRecord;
        const known = r.symbols[i].load(.monotonic);
        if (known != 0) return @fromBackingInt(known - 1);
        const x = try r.text.intern(try slice(r.symbol_text, r.symbol_ends, i));
        r.symbols[i].store(@backingInt(x) + 1, .monotonic);
        return x;
    }

    fn slice(bytes: []const u8, ends: []const u32, i: usize) Error![]const u8 {
        const from = if (i == 0) 0 else ends[i - 1];
        if (from > ends[i] or ends[i] > bytes.len) return error.TornRecord;
        return bytes[from..ends[i]];
    }

    fn term(r: *Record, t: Term) Error!Term {
        if (ty.isKnown(t)) return t;
        const i = @backingInt(t) - ty.known_terms;
        if (i >= r.terms.len) return error.TornRecord;
        const known = r.terms[i].load(.monotonic);
        if (known != 0) return @fromBackingInt(known - 1);
        var buffer: [1024]u8 align(8) = undefined;
        var room: std.heap.BufferFirstAllocator = .init(&buffer, r.ts.allocator());
        const a = room.allocator();
        var reading: Reading = .{ .of = r };
        var b = reading.reader(try slice(r.term_bytes, r.term_ends, i));
        var kind = try b.one(a, Kind);
        try reading.sound();
        defer if (kind == .list) a.free(kind.list);
        if (kind == .dynamic) kind.dynamic.preds = try r.sorted(a, kind.dynamic.preds);
        const x = try r.ts.make(kind);
        r.terms[i].store(@backingInt(x) + 1, .monotonic);
        return x;
    }

    /// The traits of an object with its auto traits in the order of this program's numbers.
    fn sorted(r: *Record, a: A, list: ty.List) ty.Error!ty.List {
        const items = try a.dupe(Arg, r.ts.items(list));
        defer a.free(items);
        const from = for (items, 0..) |x, i| {
            if (r.ts.tag(x.term()) == .exists_auto) break i;
        } else return list;
        mem.sortUnstable(Arg, items[from..], r.ts, struct {
            fn less(ts: ty.Types, x: Arg, y: Arg) bool {
                return ts.get(x.term()).exists_auto.trait.raw() < ts.get(y.term()).exists_auto.trait.raw();
            }
        }.less);
        return r.ts.list(items);
    }

    /// An answer that cannot be read is one that the file does not have.
    pub fn miss(r: *Record, comptime V: type, read: Error!V) ty.Error!V {
        return read catch |err| switch (err) {
            error.OutOfMemory, error.GapTermSpace => |e| e,
            error.TornRecord, error.OutOfStep => {
                _ = r.missed.fetchAdd(1, .monotonic);
                return null;
            },
        };
    }

    /// Reads a value that one `one` of `squeeze` wrote.
    pub fn one(r: *Record, a: A, comptime V: type, bytes: []const u8) Error!V {
        var rest = bytes;
        return r.next(a, V, &rest);
    }

    /// The same for one of several. `bytes` then starts after it.
    pub fn next(r: *Record, a: A, comptime V: type, bytes: *[]const u8) Error!V {
        var reading: Reading = .{ .of = r };
        var b = reading.reader(bytes.*);
        const v = try b.one(a, V);
        try reading.sound();
        bytes.* = b.bytes;
        return v;
    }

    pub const Found = struct { front: []const u8, rest: []const u8 };

    /// The bytes of an answer as `Writer.row` got them, or null where the file has none or a damaged one.
    pub fn find(r: *const Record, item: u32, topic: Topic) ?Found {
        const x = &r.rows[std.sort.binarySearch(Row, r.rows, .{ item, topic }, Row.order) orelse return null];
        if (x.at > r.bodies.len or x.len > r.bodies.len - x.at or x.front > x.len) return null;
        const bytes = r.bodies[x.at..][0..x.len];
        if (Sum.hash(x.at, bytes) != x.sum) return null;
        return .{ .front = bytes[0..x.front], .rest = bytes[x.front..] };
    }
};

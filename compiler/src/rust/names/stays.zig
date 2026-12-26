//! After an edit outside of bodies a crate is read again, and those above it stay as they are where nothing that they
//! took from it is new. That is what a name means in one of its modules, and what the definition behind a name says of
//! itself without a type: the text of a macro, its attributes, which of its parameters are constants, and whether a
//! constructor takes anything. `numbers.zig` keeps the number of each definition, so all else that a crate notes of one
//! below it stays right.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const tt = @import("tt.zig");
const imports = @import("imports.zig");
const known = @import("../symbols.zig").known;
const splice = @import("splice.zig");
const Attrs = @import("attrs.zig").Attrs;
const Crate = @import("crate.zig").Crate;
const Def = ids.Def;
const A = std.mem.Allocator;
const Map = @import("../map.zig").Map;
const ArrayList = std.ArrayList;
const meta = std.meta;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;

/// What the crates that were read again say else. A crate comes after all that it uses.
pub const Changes = struct {
    a: A,
    /// Definitions that say something else of themselves.
    touched: Map(Def, void) = .empty,
    /// By crate that was read again.
    crates: Map(ids.Crate, Names) = .empty,
    /// By crate that takes all names of a module where one means something else.
    takes: Map(ids.Crate, void) = .empty,

    const Names = Map(ids.Symbol, void);

    /// `old` is about to become `new`, and `above` are the crates that can use it. `error.NotSpliced` where more
    /// follows from the crate than from its names.
    pub fn add(x: *Changes, old: *const Crate, new: *const Crate, above: []const *const Crate) !void {
        try whole(old, new);
        for (1..@min(old.rows.len, new.rows.len)) |i| {
            const d: Def = .{ .crate = @intCast(@backingInt(new.options.id)), .index = @intCast(i) };
            // Of one that is gone no name is left.
            if (new.row(d).parent == Def.none or old.row(d).parent == Def.none) continue;
            if (!try alike(old, new, d)) try x.touched.put(x.a, d, {});
        }
        var names: Names = .empty;
        const all = hygienic(old) or hygienic(new);
        for ([_]*const Crate{ old, new }) |c| {
            var it = c.table.modules.iterator();
            while (it.next()) |m| {
                if (inBody(c, m.key_ptr.*)) continue;
                for (m.value_ptr.keys.items) |key| try x.compare(&names, .{ old, new }, key, all, above);
            }
        }
        try x.crates.put(x.a, new.options.id, names);
    }

    fn compare(
        x: *Changes,
        names: *Names,
        both: [2]*const Crate,
        key: imports.Key,
        all: bool,
        above: []const *const Crate,
    ) !void {
        const was, const is = .{ both[0].table.winner(key), both[1].table.winner(key) };
        if (was == null and is == null) return;
        // No other crate can ask for it.
        if (!all and !open(was) and !open(is)) return;
        if (meta.eql(was, is) and !x.touched.contains(is.?.def)) return;
        try names.put(x.a, key.name, {});
        for (above) |c| {
            if (x.takes.contains(c.options.id)) continue;
            for (both) |of| {
                if (c.table.takesFrom(&of.table, key)) {
                    try x.takes.put(x.a, c.options.id, {});
                    break;
                }
            }
        }
    }

    fn open(b: ?imports.Binding) bool {
        return if (b) |x| x.vis == .public else false;
    }

    /// Whether `c`, whose text is the same, says the same as when it is read now. `written` are the names in it.
    pub fn stays(x: *const Changes, c: *const Crate, written: splice.Written) bool {
        if (x.takes.contains(c.options.id)) return false;
        var it = x.crates.iterator();
        while (it.next()) |e| {
            const id = @backingInt(e.key_ptr.*);
            if (id >= c.foreign.items.len or c.foreign.items[id] == null) continue;
            var names = e.value_ptr.keyIterator();
            while (names.next()) |name| if (written.has(name.*)) return false;
        }
        return true;
    }
};

/// What the whole program follows from, or no crate looks up by a name.
fn whole(old: *const Crate, new: *const Crate) !void {
    if (new.faults().len != 0) return splice.no("a crate that is read again has a fault");
    if (old.procedural or new.procedural) return splice.no("something but a body changed in a crate of macros");
    inline for (.{ "obligations", "unchecked_lints", "quotes", "lost", "included" }) |name| {
        if (!meta.eql(@field(old, name), @field(new, name))) {
            return splice.no("a crate has another property as a whole");
        }
    }
    inline for (.{ "langs", "diagnostics", "given_traits", "loaded", "remembers" }) |name| {
        const T = @FieldType(Crate, name);
        if (!same(T, @field(old, name), @field(new, name))) {
            return splice.no("a crate has other items that are found without a name");
        }
    }
    if (!same(Attrs, old.metadata.items[0].*, new.metadata.items[0].*)) {
        return splice.no("the attributes of a crate changed");
    }
    if (new.enables(try new.symbols.intern("staged_api"))) return splice.no("a crate says what is unstable in it");
    if (!meta.eql(old.table.prelude, new.table.prelude) or
        new.table.prelude != null and new.table.prelude.?.owner() == new.options.id)
        return splice.no("a crate has a prelude of its own");
}

/// Whether a macro here looks for names where it stands. Another crate then asks for what this one keeps to itself.
fn hygienic(c: *const Crate) bool {
    for (c.rows.items(.kind), 0..) |kind, i| {
        if (kind != .macro) continue;
        const d: Def = .{ .crate = @intCast(@backingInt(c.options.id)), .index = @intCast(i) };
        if (@import("builtin/scope.zig").transparency(c, d) == .@"opaque") return true;
    }
    return false;
}

/// Whether the module is in a body, where no other crate finds it.
fn inBody(c: *const Crate, module: Def) bool {
    var d = module;
    while (d != Def.none and d != c.table.root) : (d = c.column(d, .parent)) {
        if (c.column(d, .kind) == .module and c.column(d, .name) == .empty) return true;
    }
    return false;
}

/// Whether both say the same of `d` to who finds it by a name.
fn alike(old: *const Crate, new: *const Crate, d: Def) !bool {
    const was, const is = .{ old.row(d), new.row(d) };
    if (was.kind != is.kind or meta.activeTag(was.const_context) != meta.activeTag(is.const_context)) return false;
    if (old.table.sealed_ctors.contains(d) != new.table.sealed_ctors.contains(d)) return false;
    if (old.table.sorts.get(d) != new.table.sorts.get(d)) return false;
    const x, const y = .{ old.metadata.items[d.index], new.metadata.items[d.index] };
    if (x != y and !same(Attrs, x.*, y.*)) return false;
    return switch (is.kind) {
        .macro => macros(old, new, was.place, is.place),
        else => headers(old, new, was.place, is.place),
    };
}

fn macros(old: *const Crate, new: *const Crate, p: defs.Place, q: defs.Place) bool {
    const x, const y = .{ old.ast(p.buffer).get(p.node), new.ast(q.buffer).get(q.node) };
    if (meta.activeTag(x) != meta.activeTag(y)) return false;
    return switch (x) {
        inline .item_macro_rules, .item_macro => |m, tag| {
            const n = @field(y, @tagName(tag));
            const from, const to = .{ m.body, n.body };
            const len = @backingInt(from.end) - @backingInt(from.start);
            if (len != @backingInt(to.end) - @backingInt(to.start)) return false;
            const v, const w = .{ old.view(p.buffer), new.view(q.buffer) };
            for (0..len) |i| {
                if (!token(
                    old,
                    new,
                    v,
                    w,
                    @intCast(@backingInt(from.start) + i),
                    @intCast(@backingInt(to.start) + i),
                )) {
                    return false;
                }
            }
            return true;
        },
        // A function that is one.
        else => true,
    };
}

fn token(old: *const Crate, new: *const Crate, v: tt.View, w: tt.View, i: u32, j: u32) bool {
    const tag = v.tokens.tags[i];
    if (tag != w.tokens.tags[j] or v.tokens.text.at(i) != w.tokens.text.at(j)) return false;
    if (tag != .eof and splice.isDoc(tag) and v.tokens.text.at(i) == .empty) return false;
    if ((v.tokens.origin == .file) != (w.tokens.origin == .file)) return false;
    if (v.tokens.origin == .file) return v.tokens.edition == w.tokens.edition and v.adjacent(i) == w.adjacent(j);
    const x, const y = .{ v.tokens.origin.at(i), w.tokens.origin.at(j) };
    inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
        // Where it stood says nothing in another crate.
        if (comptime mem.eql(u8, name, "span") or mem.eql(u8, name, "context")) continue;
        if (@field(x, name) != @field(y, name)) return false;
    }
    return marked(old, new, x.context, y.context);
}

/// Whether the same macros wrote both.
fn marked(old: *const Crate, new: *const Crate, x: ids.Context, y: ids.Context) bool {
    var p, var q = .{ x, y };
    while (p != .root and q != .root) {
        const m, const n = .{ old.contexts.items[@backingInt(p) - 1], new.contexts.items[@backingInt(q) - 1] };
        if (m.macro != n.macro) return false;
        p, q = .{ m.written, n.written };
    }
    return p == q;
}

/// What of a declaration a path to it depends on.
fn headers(old: *const Crate, new: *const Crate, p: defs.Place, q: defs.Place) bool {
    if (p.node == .none or q.node == .none) return p.node == q.node;
    const x, const y = .{ old.ast(p.buffer).get(p.node), new.ast(q.buffer).get(q.node) };
    if (meta.activeTag(x) != meta.activeTag(y)) return false;
    return switch (x) {
        inline else => |m, tag| {
            const n = @field(y, @tagName(tag));
            // Such a function asks for the source of what it is given.
            if (tag == .item_fn and (m.flags.code_params or n.flags.code_params)) return false;
            if (@hasField(@TypeOf(m), "data")) {
                const s, const t = .{ old.ast(p.buffer), new.ast(q.buffer) };
                if ((s.tag(m.data) == .data_unit) != (t.tag(n.data) == .data_unit)) return false;
            }
            if (!@hasField(@TypeOf(m), "generics")) return true;
            return parameters(old, new, .{
                .buffer = p.buffer,
                .node = m.generics,
            }, .{ .buffer = q.buffer, .node = n.generics });
        },
    };
}

fn parameters(old: *const Crate, new: *const Crate, p: defs.Place, q: defs.Place) bool {
    const s, const t = .{ old.ast(p.buffer), new.ast(q.buffer) };
    const none = .{ p.node == .none or s.tag(p.node) != .generics, q.node == .none or t.tag(q.node) != .generics };
    if (none[0] or none[1]) return none[0] and none[1];
    const x, const y = .{ s.list(s.as(.generics, p.node).params), t.list(t.as(.generics, q.node).params) };
    if (x.len != y.len) return false;
    for (x, y) |m, n| {
        if (s.tag(m) != t.tag(n)) return false;
        if (old.active(.{ .buffer = p.buffer, .node = m }) != new.active(.{ .buffer = q.buffer, .node = n })) {
            return false;
        }
        if (s.tag(m) != .param_const) continue;
        const names = .{
            old.symbol(p, s.as(.param_const, m).name),
            new.symbol(q, t.as(.param_const, n).name),
        };
        if (names[0] != names[1]) return false;
    }
    return true;
}

/// What only says where something stands, is asked for once there are types, or is in a crate of macros.
const apart = .{ "places", "asked", "procedural" };

/// Whether two values say the same, wherever they lie.
pub fn same(comptime T: type, x: T, y: T) bool {
    @setEvalBranchQuota(100_000);
    if (T == A) return true;
    if (comptime decl(T, "KV") and @hasField(T, "metadata")) {
        if (x.count() != y.count()) return false;
        var it = x.iterator();
        while (it.next()) |e| {
            if (!same(@FieldType(T.KV, "value"), e.value_ptr.*, y.get(e.key_ptr.*) orelse return false)) return false;
        }
        return true;
    }
    if (comptime decl(T, "Slice") and @hasField(T, "items") and @hasField(T, "capacity")) {
        return same(@TypeOf(x.items), x.items, y.items);
    }
    switch (@typeInfo(T)) {
        .pointer => |p| switch (p.size) {
            .slice => {
                if (x.len != y.len) return false;
                for (x, y) |m, n| if (!same(p.child, m, n)) return false;
                return true;
            },
            .one => {
                // A crate or a function is itself.
                const child = @typeInfo(p.child);
                if (p.child == Crate or child == .@"fn" or child == .@"opaque") return x == y;
                return x == y or same(p.child, x.*, y.*);
            },
            else => @compileError("nobody knows how many are in " ++ @typeName(T)),
        },
        .optional => |o| {
            if (x == null or y == null) return x == null and y == null;
            return same(o.child, x.?, y.?);
        },
        .array => |o| {
            for (x, y) |m, n| if (!same(o.child, m, n)) return false;
            return true;
        },
        .@"struct" => |s| {
            inline for (s.field_names, s.field_types) |name, F| {
                if (comptime T == Attrs and among(name)) continue;
                if (!same(F, @field(x, name), @field(y, name))) return false;
            }
            return true;
        },
        .@"union" => {
            if (meta.activeTag(x) != meta.activeTag(y)) return false;
            return switch (x) {
                inline else => |m, tag| same(@TypeOf(m), m, @field(y, @tagName(tag))),
            };
        },
        else => return meta.eql(x, y),
    }
}

fn among(comptime name: []const u8) bool {
    for (apart) |x| if (mem.eql(u8, x, name)) return true;
    return false;
}

fn decl(comptime T: type, comptime name: []const u8) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, name),
        else => false,
    };
}

/// What a crate has once it is complete, but for what `alike` compares one by one or nobody asks for.
const compared = .{
    "langs",     "diagnostics", "given_traits", "tests",    "cases",       "outputs", "edges",
    "traits",    "foreign",     "loaded",       "stops",    "ends",        "sites",   "contexts",
    "remembers", "total",       "stands",       "resolved", "found_paths", "quotes",  "procedural",
    "harness",   "remembers",   "obligations",
};

const Sample = struct {
    const t = std.testing;
    threadlocal var text: []const u8 = "";

    fn read(_: A, _: []const u8) anyerror![]const u8 {
        return text;
    }

    /// What can be in the crate below or not, and what in another form.
    const low = [_][2][]const u8{
        .{ "pub fn one() -> u8 { 1 }", "" },
        .{ "", "pub fn two() -> u8 { 2 }" },
        .{ "", "fn hidden() {}" },
        .{
            "pub mod part { pub struct P { pub a: u8 } pub fn go() {} }",
            "pub mod part { pub fn go() {} pub struct P { pub a: u8 } }",
        },
        .{
            "pub mod all { pub use super::part::*; pub struct Q; }",
            "pub mod all { pub use super::part::P; pub struct Q; }",
        },
        .{ "", "pub mod other { pub struct P; pub struct Late; }" },
        .{ "pub enum E { A, B(u8) }", "pub enum E { A, B(u8), C { x: u8 } }" },
        .{
            "#[macro_export] macro_rules! make { ($n:ident) => { pub fn $n() -> u8 { $crate::one() } } }",
            "#[macro_export] macro_rules! make { ($n:ident) => { pub fn $n() -> u8 { 1 } } }",
        },
        .{ "pub trait T { fn f(&self); }", "pub trait T { fn f(&self); fn g(&self) {} }" },
        .{ "pub struct G<X, const N: u8>(X);", "pub struct G<X, const M: u8>(X);" },
        .{ "pub struct Unit;", "pub struct Unit { x: u8 }" },
        .{ "pub fn body() -> u8 { 1 }", "pub fn body() -> u8 { let x = 1; x }" },
        .{ "", "use self::part::go as start;" },
    };
    /// Crates above it.
    const high = [_][]const u8{
        "use low::part::P; pub fn a(p: P) -> u8 { p.a }",
        "use low::all::*; pub fn b(_: Q) {}",
        "low::make!(made); pub fn c() -> u8 { made() }",
        "use low::{E, T as Trait}; pub fn d(e: E) { match e { E::A => {} E::B(_) => {} _ => {} } }",
        "pub fn e() -> u8 { low::body() }",
        "use low::G; pub fn f(_: G<u8, 2>) {} pub struct N;",
        "pub use low::*; pub struct Late;",
        "pub struct Alone; impl Alone { pub fn one(&self) {} }",
        "use low::Unit; pub fn g() { let _x = Unit; }",
    };

    fn crate(a: A, symbols: anytype, name: []const u8, id: u32, low_: ?*const Crate, like: ?*const Crate) !*Crate {
        const c = try a.create(Crate);
        c.* = try @import("crate.zig").build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(id),
            .name = name,
            .file = "lib.rs",
            .read = read,
            .edition = .rust2021,
            .again = true,
            .deps = if (low_) |x| &.{.{ .name = "low", .crate = x }} else &.{},
            .like = like,
        });
        return c;
    }

    fn lower(a: A, forms: [low.len]bool) ![]const u8 {
        var out: ArrayList(u8) = .empty;
        for (low, forms) |x, other| try out.appendSlice(a, x[@intFromBool(other)]);
        return out.items;
    }

    fn expectSame(old: *const Crate, new: *const Crate) !void {
        try t.expectEqual(old.rows.len, new.rows.len);
        for (0..new.rows.len) |i| {
            const d: Def = .{ .crate = @intCast(@backingInt(new.options.id)), .index = @intCast(i) };
            try t.expectEqualDeep(old.row(d), new.row(d));
            try t.expect(same(Attrs, old.metadata.items[i].*, new.metadata.items[i].*));
        }
        try t.expectEqual(old.sources().len, new.sources().len);
        for (old.sources(), new.sources()) |x, y| {
            try t.expectEqualSlices(@TypeOf(x.tokens.tags[0]), x.tokens.tags, y.tokens.tags);
            for (0..x.tokens.tags.len) |i| try t.expectEqual(x.tokens.text.at(i), y.tokens.text.at(i));
        }
        try t.expect(same(@TypeOf(old.owners.results), old.owners.results, new.owners.results));
        inline for (compared) |name| {
            errdefer debug.print("{s}\n", .{name});
            try t.expect(same(@FieldType(Crate, name), @field(old, name), @field(new, name)));
        }
        var it = new.table.modules.iterator();
        while (it.next()) |m| {
            for (m.value_ptr.keys.items) |key| {
                try t.expectEqualDeep(old.table.winner(key), new.table.winner(key));
            }
        }
    }
};

test "rust.names a crate that stays says the same as one that is read over what is new below it" {
    const t = std.testing;
    var prng: std.Random.DefaultPrng = .init(0x5a17);
    const random = prng.random();
    var kept: [Sample.high.len][2]usize = @splat(@splat(0));
    for (0..150) |_| {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(@import("../symbols.zig").Symbols);
        try symbols.init(a);
        var forms: [Sample.low.len]bool = undefined;
        for (&forms) |*x| x.* = random.boolean();
        Sample.text = try Sample.lower(a, forms);
        const low = try Sample.crate(a, symbols, "low", 0, null, null);
        var above: [Sample.high.len]*const Crate = undefined;
        for (Sample.high, &above, 1..) |text, *c, id| {
            Sample.text = text;
            c.* = try Sample.crate(a, symbols, "high", @intCast(id), low, null);
        }
        const i = random.uintLessThan(usize, forms.len);
        forms[i] = !forms[i];
        Sample.text = try Sample.lower(a, forms);
        const new = try Sample.crate(a, symbols, "low", 0, null, low);
        var changes: Changes = .{ .a = a };
        errdefer debug.print("{s}\n{s}\n", .{ splice.refusal, Sample.text });
        try changes.add(low, new, &above);
        low.* = new.*;
        for (Sample.high, above, &kept, 1..) |text, old, *n, id| {
            Sample.text = text;
            const fresh = try Sample.crate(a, symbols, "high", @intCast(id), low, null);
            const stays = changes.stays(old, try .of(a, old));
            n[@intFromBool(stays)] += 1;
            errdefer debug.print("{d} of {s}\nover {s}\n", .{ i, text, Sample.low[i][0] });
            if (stays) try Sample.expectSame(old, fresh);
        }
    }
    // Two of them name nothing that is ever another thing.
    for (kept, 0..) |n, i| {
        errdefer debug.print("{d}: {any}\n", .{ i, n });
        try t.expectEqual(i == 3 or i == 4, n[0] == 0);
        try t.expect(n[1] > 60);
    }
}

test "rust.names a crate that stays keeps its imports after an edit below it" {
    const t = std.testing;
    const S = []const u8;
    const glob = "pub use low::*;";
    const one = "pub fn one() {}";
    const two = one ++ " pub fn two() {}";
    const named = "pub use low::one;";
    const make = "macro_rules! make { () => { pub fn ";
    const exported = "#[macro_export] " ++ make;
    const call = "low::make!();";
    for ([_]struct { S, S, S, bool }{
        .{ one, "pub fn one<T>() {}", named, false },
        .{ "pub fn one<T>() {}", "pub fn one<T,U>() {}", named, false },
        .{ "pub fn one<T>() {}", "pub fn one<#[cfg(any())] T>() {}", named, false },
        .{ exported ++ "one() {} } }", exported ++ "one() {} } ; () => {} }", call, false },
        .{ exported ++ "one() {} } }", exported ++ "one () {} } }", call, false },
        // A glob gains or loses a name even when the importer never spells it.
        .{ one, two, glob, false },
        .{ two, one, glob, false },
        .{ one, two, named, true },
        .{ one, one ++ " fn two() {}", "pub use low::one; fn two() {}", true },
        .{ one, "pub fn one() { pub fn two() {} }", "pub use low::one; fn two() {}", true },
        .{ "pub fn one<T>() {}", "pub fn one<const T:usize>() {}", named, false },
        .{ "pub struct One;", "pub struct One(pub u8);", "pub use low::One;", false },
        .{ exported ++ "one() {} } }", exported ++ "two() {} } }", call, false },
        .{
            exported ++ "one() {} } }",
            "#[macro_export(local_inner_macros)] " ++ make ++ "one() {} } }",
            call,
            false,
        },
    }) |row| {
        const before, const after, const above, const stays = row;
        errdefer debug.print("{s} -> {s} under {s}\n", .{ before, after, above });
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(@import("../symbols.zig").Symbols);
        try symbols.init(a);
        Sample.text = before;
        const old = try Sample.crate(a, symbols, "low", 0, null, null);
        Sample.text = above;
        const high = try Sample.crate(a, symbols, "high", 1, old, null);
        Sample.text = after;
        const new = try Sample.crate(a, symbols, "low", 0, null, old);
        var changes: Changes = .{ .a = a };
        try t.expectEqual(0, old.faults().len);
        try t.expectEqual(0, high.faults().len);
        try changes.add(old, new, &.{high});
        old.* = new.*;
        try t.expectEqual(stays, changes.stays(high, try .of(a, high)));
        Sample.text = above;
        const fresh = try Sample.crate(a, symbols, "high", 1, old, null);
        try t.expectEqual(0, fresh.faults().len);
        if (stays) try Sample.expectSame(high, fresh);
    }
}

test "rust.names imports depend on constructor access and the kind of a macro" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    Sample.text = "pub struct One; #[macro_export] macro_rules! make { () => {} }";
    const old = try Sample.crate(a, symbols, "low", 0, null, null);
    const new = try Sample.crate(a, symbols, "low", 0, null, old);
    // Hold the tokens and attributes fixed to test what the import table contributes on its own.
    var checked: usize = 0;
    for (old.rows.items(.kind), 0..) |kind, i| {
        const d: Def = .{ .crate = 0, .index = @intCast(i) };
        switch (kind) {
            .constructor => try new.table.sealed_ctors.put(a, d, {}),
            .macro => try new.table.sorts.put(a, d, .both),
            else => continue,
        }
        try t.expectEqual(false, try alike(old, new, d));
        checked += 1;
    }
    try t.expectEqual(2, checked);
}

test "rust.names a change to the whole crate cannot stay local to its names" {
    const t = std.testing;
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    Sample.text = "pub fn one() {}";
    const old = try Sample.crate(a, symbols, "low", 0, null, null);
    try whole(old, old);
    // Keep the name table fixed while varying one property at a time.
    inline for (.{ "obligations", "unchecked_lints", "quotes", "lost", "procedural" }) |name| {
        var new = old.*;
        @field(new, name) = true;
        try t.expectError(error.NotSpliced, whole(old, &new));
        try t.expectError(error.NotSpliced, whole(&new, old));
    }
    var changed = old.*;
    changed.included[0] ^= 1;
    try t.expectError(error.NotSpliced, whole(old, &changed));
    changed = old.*;
    changed.table.prelude = old.table.root;
    try t.expectError(error.NotSpliced, whole(old, &changed));
    try t.expectError(error.NotSpliced, whole(&changed, old));
    try t.expectError(error.NotSpliced, whole(&changed, &changed));
    inline for (.{ "langs", "diagnostics", "given_traits", "loaded", "remembers" }) |name| {
        var new = old.*;
        const list = &@field(new, name);
        list.* = try list.clone(a);
        try list.append(a, mem.zeroes(@TypeOf(list.items[0])));
        try t.expectError(error.NotSpliced, whole(old, &new));
    }
    for ([_][]const u8{ "pub use unknown::one;", "#![no_std] pub fn one() {}" }) |text| {
        errdefer debug.print("{s}\n", .{text});
        Sample.text = text;
        const new = try Sample.crate(a, symbols, "low", 0, null, old);
        try t.expectError(error.NotSpliced, whole(old, new));
    }
    Sample.text = "#![feature(staged_api)]";
    const staged = try Sample.crate(a, symbols, "low", 0, null, null);
    try t.expectEqual(0, staged.faults().len);
    try t.expectError(error.NotSpliced, whole(staged, staged));
}

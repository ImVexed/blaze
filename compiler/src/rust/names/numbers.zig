//! After an edit outside of bodies a crate is read again as a whole. Here its definitions take the numbers that they
//! had, so what others noted about them stays right: the crates above it, the index of impls, the digests and the last
//! program. New ones come behind all others. The number of one that is gone stays empty.
//!
//! A definition is the same one if its parent is, and it has the same kind and name there. An impl has no name, so what
//! stands before its brace is it, and those that agree in everything are told apart by their order. A wrong guess is no
//! fault, because all that a definition says is compared after this: it only makes more work.
const std = @import("std");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const Attrs = @import("attrs.zig").Attrs;
const Crate = @import("crate.zig").Crate;
const Def = ids.Def;
const A = std.mem.Allocator;
const mem = std.mem;
const AutoHashMapUnmanaged = std.AutoHashMapUnmanaged;

/// By the number that the walk gave to each definition of a crate, the one that it takes.
pub const Numbers = struct {
    to: []const u32,
    /// Of the crate then, with the empty ones.
    len: u32,

    /// `new` is the crate `old` after an edit, and has the numbers of its walk.
    pub fn of(a: A, old: *const Crate, new: *const Crate) !Numbers {
        const to = try a.alloc(u32, new.rows.len);
        @memset(to, none);
        to[0] = 0;
        var next: u32 = @intCast(old.rows.len);
        var known: AutoHashMapUnmanaged(Called, u32) = .empty;
        defer known.deinit(a);
        var seen: AutoHashMapUnmanaged(Called, u32) = .empty;
        defer seen.deinit(a);
        // A parent comes before what lies in it.
        for (0..new.rows.len) |i| {
            const d: Def = .{ .crate = @intCast(@backingInt(new.options.id)), .index = @intCast(i) };
            if (to[i] == none) {
                to[i] = next;
                next += 1;
            }
            const inside = new.children(d);
            if (inside.len == 0 or to[i] >= old.rows.len) continue;
            known.clearRetainingCapacity();
            seen.clearRetainingCapacity();
            for (old.children(.{ .crate = d.crate, .index = @intCast(to[i]) })) |x| {
                var called: Called = .of(old, x);
                try numbered(a, &seen, &called);
                try known.put(a, called, x.index);
            }
            seen.clearRetainingCapacity();
            for (inside) |x| {
                var called: Called = .of(new, x);
                try numbered(a, &seen, &called);
                if (known.get(called)) |index| to[x.index] = index;
            }
        }
        return .{ .to = to, .len = next };
    }

    const none = std.math.maxInt(u32);

    fn numbered(a: A, seen: *AutoHashMapUnmanaged(Called, u32), called: *Called) !void {
        const before = try seen.getOrPutValue(a, called.*, 0);
        called.before = before.value_ptr.*;
        before.value_ptr.* += 1;
    }

    fn def(n: Numbers, crate: u11, d: Def) Def {
        if (d.crate != crate or d == Def.none) return d;
        return .{ .crate = crate, .index = @intCast(n.to[d.index]) };
    }
};

/// What a definition is called where it lies.
const Called = struct {
    kind: defs.Kind,
    name: ids.Symbol,
    header: u64 = 0,
    /// How many before it are called the same.
    before: u32 = 0,

    fn of(c: *const Crate, d: Def) Called {
        const row = c.row(d);
        var out: Called = .{ .kind = row.kind, .name = row.name };
        if (row.kind == .impl) {
            const v = c.view(row.place.buffer);
            const t = c.ast(row.place.buffer);
            var h: std.hash.Wyhash = .init(0);
            var i = @backingInt(t.token(row.place.node));
            while (v.tokens.tags[i] != .l_brace and v.tokens.tags[i] != .eof) : (i += 1) {
                h.update(mem.asBytes(&[2]u32{ @backingInt(v.tokens.tags[i]), @backingInt(v.tokens.text.at(i)) }));
            }
            out.header = h.final();
        }
        return out;
    }
};

/// The fields of a crate that name no definition before it is settled, or are handled one by one.
const others = .{
    "rows",     "metadata", "sites",   "ranges",    "owners",
    "matchers", "macros",   "unkeyed", "discovery", "found_paths",
};
/// Those that only live until the crate is settled, which copies what stays.
const short = .{ "table", "params", "history" };

/// Gives the definitions of `c`, which is read and not settled, other numbers.
pub fn take(c: *Crate, n: Numbers) !void {
    const crate: u11 = @intCast(@backingInt(c.options.id));
    const plain: defs.Row = .{
        .kind = .use,
        .parent = .none,
        .name = .empty,
        .place = c.rows.get(0).place,
        .vis = .public,
    };
    var rows: @TypeOf(c.rows) = .empty;
    try rows.resize(c.work, n.len);
    const metadata = try c.work.alloc(*Attrs, n.len);
    const sites = try c.work.alloc(Crate.Snapshot, n.len);
    const ranges = try c.a.alloc(@TypeOf(c.ranges[0]), n.len);
    for (0..n.len) |i| rows.set(i, plain);
    @memset(metadata, @constCast(&Crate.plain));
    @memset(sites, .{});
    @memset(ranges, .{});
    const keep: Numbering = .{ .n = n, .crate = crate, .a = c.a };
    for (n.to, 0..) |to, i| {
        rows.set(to, try keep.of(defs.Row, c.rows.get(i)));
        metadata[to] = c.metadata.items[i];
        sites[to] = c.sites.items[i];
        ranges[to] = c.ranges[i];
    }
    c.rows = rows;
    c.metadata = .fromOwnedSlice(metadata);
    c.sites = .fromOwnedSlice(sites);
    c.ranges = ranges;
    for (c.owners.buffers.items) |slots| {
        for (slots) |*slot| {
            slot.owner = n.def(crate, slot.owner);
        }
    }
    for (c.owners.results.items) |*x| x.* = try keep.of(defs.Partial, x.*);
    c.matchers = .empty;
    c.macros = .{};
    const brief: Numbering = .{ .n = n, .crate = crate, .a = c.work };
    @setEvalBranchQuota(100_000);
    inline for (comptime std.meta.fieldNames(Crate)) |name| {
        if (comptime among(name, others) or among(name, Crate.unsaved)) continue;
        const F = @FieldType(Crate, name);
        if (comptime !holds(F)) continue;
        @field(c, name) = try (if (comptime among(name, short)) brief else keep).of(F, @field(c, name));
    }
    c.builtins.checked = n.len;
}

fn among(comptime name: []const u8, comptime list: anytype) bool {
    for (list) |x| if (mem.eql(u8, x, name)) return true;
    return false;
}

/// Copies, by their type, of values that name definitions, so one that several share is not changed twice.
const Numbering = struct {
    n: Numbers,
    crate: u11,
    a: A,

    fn of(r: Numbering, comptime T: type, x: T) A.Error!T {
        if (comptime !holds(T)) return x;
        if (T == Def) return r.n.def(r.crate, x);
        if (comptime container(T, "KV") and @hasField(T, "metadata")) {
            var out: T = .empty;
            try out.ensureTotalCapacity(r.a, x.count());
            var it = x.iterator();
            while (it.next()) |e| out.putAssumeCapacity(
                try r.of(@FieldType(T.KV, "key"), e.key_ptr.*),
                try r.of(@FieldType(T.KV, "value"), e.value_ptr.*),
            );
            return out;
        }
        if (comptime container(T, "Slice") and @hasField(T, "items") and @hasField(T, "capacity")) {
            return .fromOwnedSlice(@constCast(try r.of(@TypeOf(x.items), x.items)));
        }
        var out = x;
        switch (@typeInfo(T)) {
            .pointer => |p| {
                comptime std.debug.assert(p.size == .slice);
                const to = try r.a.alloc(p.child, x.len);
                for (to, x) |*y, z| y.* = try r.of(p.child, z);
                return to;
            },
            .optional => if (out) |*y| {
                y.* = try r.of(@TypeOf(y.*), y.*);
            },
            .array => for (&out) |*y| {
                y.* = try r.of(@TypeOf(y.*), y.*);
            },
            .@"struct" => |s| inline for (s.field_names, s.field_types) |name, F| {
                if (comptime holds(F)) @field(out, name) = try r.of(F, @field(x, name));
            },
            .@"union" => switch (out) {
                inline else => |*y| if (comptime holds(@TypeOf(y.*))) {
                    y.* = try r.of(@TypeOf(y.*), y.*);
                },
            },
            else => comptime unreachable,
        }
        return out;
    }
};

fn container(comptime T: type, comptime name: []const u8) bool {
    return switch (@typeInfo(T)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => @hasDecl(T, name),
        else => false,
    };
}

/// What a crate points to and does not have for itself alone.
const elsewhere = .{ Crate, @import("imports.zig").Table, @import("../symbols.zig").Symbols };

/// Whether a value can name a definition.
fn holds(comptime T: type) bool {
    @setEvalBranchQuota(100_000);
    if (T == Def) return true;
    if (T == A) return false;
    if (container(T, "KV") and @hasField(T, "metadata")) {
        return holds(@FieldType(T.KV, "key")) or holds(@FieldType(T.KV, "value"));
    }
    return switch (@typeInfo(T)) {
        .pointer => |p| switch (p.size) {
            .slice => holds(p.child),
            .one => {
                for (elsewhere) |Other| if (p.child == Other) return false;
                const other = @typeInfo(p.child) == .@"fn" or @typeInfo(p.child) == .@"opaque";
                if (!other and holds(p.child)) @compileError("nobody would give " ++ @typeName(T) ++ " its numbers");
                return false;
            },
            else => false,
        },
        .optional => |x| holds(x.child),
        .array => |x| holds(x.child),
        .@"struct" => |s| for (s.field_types, s.field_attrs) |F, attrs| {
            if (!attrs.@"comptime" and holds(F)) break true;
        } else false,
        .@"union" => |u| for (u.field_types) |F| {
            if (holds(F)) break true;
        } else false,
        else => false,
    };
}

test "rust.names a crate that is read again has the numbers of the old one and says what a new one says" {
    const t = std.testing;
    const Symbols = @import("../symbols.zig").Symbols;
    const crate = @import("crate.zig");
    const before =
        \\pub mod low { pub struct S { pub a: u8, b: u8 } pub trait T { fn f(&self); const C: u8; } impl T for S { fn f(&self) {} const C: u8 = 1; } impl S { pub fn new() {} } impl S { pub fn old() {} } }
        \\pub use low::*; macro_rules! make { ($n:ident) => { pub fn $n() -> u8 { let f = |x: u8| x; f(1) } } } make!(one); make!(two);
        \\pub enum E { A(u8), B { x: u8 } } pub fn go<X: T>(x: X) { use low::S as Other; enum In { P } let _y = In::P; let _z: Other; x.f() } static K: u8 = 1; pub(crate) const Q: [u8; { 1 + 1 }] = [0; 2];
    ;
    const Case = struct { from: []const u8, to: []const u8 };
    for ([_]Case{
        .{ .from = "", .to = "" },
        .{ .from = "pub a: u8, ", .to = "pub a: u8, pub(in crate::low) more: u8, " },
        .{ .from = "fn f(&self);", .to = "fn g(&self) {} fn f(&self);" },
        .{
            .from = "pub use low::*;",
            .to = "pub mod other { pub struct S; pub use super::low::T; } pub use low::{S, T};",
        },
        .{ .from = "make!(one);", .to = "make!(three); make!(one);" },
        .{ .from = "A(u8), ", .to = "" },
        .{ .from = "impl S { pub fn new() {} }", .to = "" },
        .{ .from = "impl T for S", .to = "impl<'a> T for &'a S { fn f(&self) {} const C: u8 = 2; } impl T for S" },
        .{ .from = "static K: u8 = 1;", .to = "" },
        .{ .from = "enum In { P }", .to = "struct New { p: u8 } enum In { O, P }" },
    }) |case| {
        const Source = struct {
            threadlocal var text: []const u8 = "";

            fn read(_: A, _: []const u8) anyerror![]const u8 {
                return text;
            }
        };
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(Symbols);
        try symbols.init(a);
        var options: crate.Options = .{
            .symbols = symbols,
            .id = @fromBackingInt(3),
            .name = "sample",
            .file = "lib.rs",
            .read = Source.read,
            .edition = .rust2021,
            .again = true,
        };
        Source.text = before;
        const old = try crate.build(a, options);
        Source.text = try mem.replaceOwned(u8, a, before, case.from, case.to);
        if (case.from.len == 0) Source.text = before;
        const new = try crate.build(a, options);
        options.like = &old;
        const again = try crate.build(a, options);
        for ([_]*const Crate{ &old, &new, &again }) |c| try t.expectEqual(0, c.faults().len);
        const n: Numbers = try .of(a, &old, &new);
        const same: Numbering = .{ .n = n, .crate = 3, .a = a };
        try t.expectEqual(n.len, again.rows.len);
        if (case.from.len == 0) for (n.to, 0..) |to, i| try t.expectEqual(i, to);
        var taken: AutoHashMapUnmanaged(u32, void) = .empty;
        for (n.to, 0..) |to, i| {
            try t.expect(!(try taken.getOrPut(a, to)).found_existing);
            const d: Def = .{ .crate = 3, .index = @intCast(i) };
            const now = same.n.def(3, d);
            try t.expectEqualDeep(try same.of(defs.Row, new.row(d)), again.row(now));
            try t.expectEqualDeep(try same.of([]const Def, new.children(d)), again.children(now));
            try t.expectEqualSlices(defs.Place, new.attrs(d), again.attrs(now));
            try t.expectEqual(new.scope(d).index == i, again.scope(now) == now);
            if (new.traits.get(d)) |list| {
                try t.expectEqualDeep(try same.of([]const Def, list), again.traits.get(now).?);
            } else {
                try t.expectEqual(null, again.traits.get(now));
            }
            if (to >= old.rows.len) continue;
            // One that both have is called the same, up to the crate.
            var x, var y = .{ now, now };
            while (x != Def.none) : ({
                x = old.row(x).parent;
                y = again.row(y).parent;
            }) {
                try t.expectEqual(old.row(x).kind, again.row(y).kind);
                try t.expectEqual(old.row(x).name, again.row(y).name);
            }
        }
        try t.expectEqual(new.sources().len, again.sources().len);
        for (new.sources(), 0..) |x, b| {
            for (0..x.tree.len()) |i| {
                const p: defs.Place = .{
                    .buffer = @fromBackingInt(@as(u32, @intCast(b))),
                    .node = @fromBackingInt(@as(u32, @intCast(i))),
                };
                try t.expectEqual(try same.of(?Def, new.owners.get(p)), again.owners.get(p));
                try t.expectEqualDeep(try same.of(?defs.Partial, new.owners.path(p)), again.owners.path(p));
            }
        }
        for ([_][]const u8{ "low", "S", "T", "one", "three", "E", "other", "K", "Q", "make", "nothing" }) |word| {
            const name = try symbols.intern(word);
            for (std.enums.values(defs.Namespace)) |ns| {
                for (n.to, 0..) |to, i| {
                    const module: Def = .{ .crate = 3, .index = @intCast(i) };
                    if (new.row(module).kind != .module) continue;
                    try t.expectEqualDeep(
                        try same.of(?defs.Res, new.lookup(module, ns, name)),
                        again.lookup(.{ .crate = 3, .index = @intCast(to) }, ns, name),
                    );
                }
            }
        }
        // Not a word of the test holds for a crate that has other definitions and the numbers of its walk.
        if (case.from.len != 0) try t.expect(n.len > old.rows.len or n.to.len < old.rows.len);
    }
}

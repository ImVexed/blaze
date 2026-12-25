//! The definitions of the last program in this one. An edit that adds a definition or takes one away moves the numbers
//! of those behind it, and what the last program says of its parts goes by these numbers.
const std = @import("std");
const ids = @import("ids.zig");
const facts_mod = @import("facts.zig");
const last = @import("last.zig");
const gone = @import("mono/renumber.zig").gone;
const Finder = @import("reuse.zig").Finder;
const Part = @import("types/reads.zig").Part;
const Crate = @import("names/crate.zig").Crate;
const Place = @import("names/defs.zig").Place;
const Facts = facts_mod.Facts;
const parts = facts_mod.parts;
const A = std.mem.Allocator;
const Def = ids.Def;
const ArrayList = std.ArrayList;
const mem = std.mem;

/// What a program says of its definitions to the next one. By position.
pub const Definitions = struct {
    names: []const u128,
    /// The digests of the declarations and of the bodies.
    shells: []const u128,
    bodies: []const u128,
    /// By own crate, the position of its first.
    starts: []const u32,
    /// Of those that a program has, or that rule others in it, although nobody asks for them.
    rooted: u128,

    pub fn of(a: A, backing: A, f: *const Facts) A.Error!Definitions {
        const shells = try a.alloc(u128, f.names.len);
        const bodies = try a.alloc(u128, f.names.len);
        for (shells, bodies, 0..) |*shell, *body, i| {
            shell.* = f.digests[i * parts + @backingInt(Part.shell)];
            body.* = f.digests[i * parts + @backingInt(Part.body)];
        }
        const starts = try a.alloc(u32, f.db.offsets.len - f.crates);
        for (starts, f.db.offsets[f.crates..]) |*to, at| to.* = @intCast(at - f.below);
        return .{
            .names = f.names,
            .shells = shells,
            .bodies = bodies,
            .starts = starts,
            .rooted = try rootedIn(backing, f),
        };
    }
};

pub fn rootedIn(a: A, f: *const Facts) A.Error!u128 {
    var arena: std.heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    const Root = struct {
        crate: u32,
        place: Place,
        said: [2]u128,

        fn earlier(_: void, x: @This(), y: @This()) bool {
            if (x.crate != y.crate) return x.crate < y.crate;
            const p, const q = .{ x.place, y.place };
            if (p.buffer != q.buffer) return @backingInt(p.buffer) < @backingInt(q.buffer);
            return @backingInt(p.node) < @backingInt(q.node);
        }
    };
    var all: ArrayList(Root) = .empty;
    for (f.db.crates.unkept[f.crates..], 0..) |c, n| {
        const start = f.db.offsets[f.crates + n] - f.below;
        for (0..c.rows.len) |i| {
            const at = start + i;
            const d = f.db.definitions[f.below + at];
            if (d == Def.none or !roots(c, d)) continue;
            try all.append(arena.allocator(), .{
                .crate = @intCast(n),
                .place = c.column(d, .place),
                .said = .{ f.names[at], f.digests[at * parts + @backingInt(Part.shell)] },
            });
        }
    }
    // Some come into the program in the order of their numbers, and some in that of the text.
    var h = std.crypto.hash.Blake3.init(.{});
    for (all.items) |*x| h.update(mem.sliceAsBytes(&x.said));
    mem.sort(Root, all.items, {}, Root.earlier);
    for (all.items) |*x| h.update(mem.sliceAsBytes(&x.said));
    var out: [16]u8 = undefined;
    h.final(&out);
    return @bitCast(out);
}

fn roots(c: *const Crate, d: Def) bool {
    const m = c.metadata.items[d.index];
    if (facts_mod.provides(c, d) or m.lang != null or m.link_section != null or m.asked.contains(.used)) return true;
    return switch (c.column(d, .kind)) {
        // Functions keep the rules of what they lie in, and do not say that they read them.
        .module, .impl, .trait => m.places.len != 0 or m.asked.count() != 0,
        else => false,
    };
}

/// Where the definitions of the last program are.
pub const Now = struct {
    f: *const Facts,
    then: *const Definitions,
    /// By position in the last program. Null where each has the position that it had.
    at: ?[]const u32,

    /// Null where the program has other crates.
    pub fn of(a: A, backing: A, then: *const Definitions, f: *const Facts) A.Error!?Now {
        if (then.starts.len != f.db.offsets.len - f.crates) return null;
        if (mem.eql(u128, then.names, f.names)) return .{ .f = f, .then = then, .at = null };
        var find: Finder = .{ .a = backing, .names = f.names };
        defer find.deinit();
        const at = try a.alloc(u32, then.names.len);
        // Those behind an added one all moved as far as the one before them.
        var by: i64 = 0;
        for (at, then.names, 0..) |*to, name, i| {
            to.* = Finder.gone;
            if (name == 0) continue;
            to.* = try find.of(name, std.math.cast(u32, @as(i64, @intCast(i)) + by) orelse Finder.gone);
            if (to.* != Finder.gone) by = @as(i64, to.*) - @as(i64, @intCast(i));
        }
        return .{ .f = f, .then = then, .at = at };
    }

    /// Null for one that is gone.
    pub fn definition(n: *const Now, d: Def) ?Def {
        const at = n.at orelse return d;
        if (d.isMade() or d.crate < n.f.crates) return d;
        const to = at[n.then.starts[d.crate - n.f.crates] + d.index];
        return if (to == Finder.gone) null else n.f.db.definitions[n.f.below + to];
    }

    /// By position, those that are new or have another declaration or body.
    pub fn edited(n: *const Now, a: A) A.Error!std.DynamicBitSetUnmanaged {
        var out: std.DynamicBitSetUnmanaged = try .initFull(a, n.f.names.len);
        for (n.then.names, n.then.shells, n.then.bodies, 0..) |name, shell, body, i| {
            const to = if (n.at) |at| at[i] else @as(u32, @intCast(i));
            if (name == 0 or to == Finder.gone) continue;
            const digests = n.f.digests[to * parts ..][0..parts];
            if (shell == digests[@backingInt(Part.shell)] and body == digests[@backingInt(Part.body)]) out.unset(to);
        }
        return out;
    }
};

/// The last program with the numbers of this one's definitions.
pub const Moved = struct {
    program: *const last.Program,
    /// The functions, the data and the caller locations of definitions that are gone. Nobody can ask for them, so a
    /// program that still has one of these is not followed.
    functions: []const u32 = &.{},
    spans: []const u32 = &.{},
    sites: []const u32 = &.{},
    threads: []const u32 = &.{},

    pub fn of(a: A, n: *const Now, l: *const last.Program) A.Error!Moved {
        if (n.at == null) return .{ .program = l };
        const p = try a.create(last.Program);
        p.* = l.*;
        var functions: ArrayList(u32) = .empty;
        const owners = try a.alloc(Def, l.owners.len);
        for (owners, l.owners, 0..) |*to, d, i| to.* = n.definition(d) orelse blk: {
            try functions.append(a, @intCast(i));
            break :blk .none;
        };
        p.owners = owners;
        var data: ArrayList(u32) = .empty;
        const spans = try a.dupe(std.meta.Child(@TypeOf(l.spans)), l.spans);
        for (spans, 0..) |*x, i| x.def = n.definition(x.def) orelse blk: {
            try data.append(a, @intCast(i));
            break :blk .none;
        };
        p.spans = spans;
        var locals: ArrayList(u32) = .empty;
        const threads = try a.dupe(std.meta.Child(@TypeOf(l.threads)), l.threads);
        for (threads, 0..) |*x, i| x.def = n.definition(x.def) orelse blk: {
            try locals.append(a, @intCast(i));
            break :blk .none;
        };
        p.threads = threads;
        var stale: ArrayList(u32) = .empty;
        var sites: ArrayList(last.Program.Spot) = try .initCapacity(a, l.sites.len);
        for (l.sites) |x| {
            var to = x;
            to.item = n.definition(x.item) orelse {
                try stale.append(a, x.offset);
                continue;
            };
            sites.appendAssumeCapacity(to);
        }
        p.sites = sites.items;
        var closures: ArrayList(last.Program.Closure) = try .initCapacity(a, l.closures.len);
        for (l.closures) |x| {
            const d = n.definition(x.def) orelse continue;
            closures.appendAssumeCapacity(.{ .def = d, .says = x.says });
        }
        p.closures = closures.items;
        return .{
            .program = p,
            .functions = functions.items,
            .spans = data.items,
            .sites = stale.items,
            .threads = locals.items,
        };
    }

    /// Whether `p`, which goes on from `program`, still has a part of a definition that is gone.
    pub fn left(m: *const Moved, p: *const last.Program) bool {
        const map = if (p.map) |*x| x else return m.functions.len + m.spans.len + m.threads.len != 0;
        for (m.functions) |i| {
            if (p.owners[i] == Def.none and map.numbers.functions[i] != gone) return true;
        }
        for (m.spans) |i| {
            const x = &p.spans[i];
            if ((if (x.global) map.numbers.globals else map.numbers.rodata).within(x.at) != null) return true;
        }
        for (m.threads) |i| if (map.numbers.threads[i] != gone) return true;
        return false;
    }
};

/// Whether a value of type `V` can hold the number of a definition, which `Moved` then has to know of.
pub fn holds(comptime V: type) bool {
    @setEvalBranchQuota(100_000);
    if (V == Def) return true;
    return switch (@typeInfo(V)) {
        .pointer => |p| p.child != anyopaque and holds(p.child),
        .optional => |o| holds(o.child),
        .array => |x| holds(x.child),
        .@"struct" => |s| for (s.field_types) |F| {
            if (holds(F)) break true;
        } else false,
        .@"union" => |u| for (u.field_types) |F| {
            if (holds(F)) break true;
        } else false,
        else => false,
    };
}

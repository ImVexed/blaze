//! What the definitions of a program's own crates say to others. The bodies of ordinary functions are not in it, and
//! neither is what stands in them, so a build that finds the same as the last one knows that only what functions do
//! changed. An instance that sees a closure is made again when the function around the closure is another one, and what
//! the program makes for itself has `Kept.says`.
const std = @import("std");
const ids = @import("ids.zig");
const facts_mod = @import("facts.zig");
const Part = @import("types/reads.zig").Part;
const Team = @import("../fast/team.zig").Team;
const Facts = facts_mod.Facts;
const parts = facts_mod.parts;
const Def = ids.Def;
const A = std.mem.Allocator;

/// Of one definition. The order of the definitions is not in it, for those that an edit adds come last, so all together
/// say the sum of these.
pub const Said = [2]u128;
pub const nothing: Said = @splat(0);

/// The item whose body can say something to other definitions about `d`. Null for an ordinary function: only its own
/// instances read what it does.
pub fn feeds(f: *const Facts, d: Def) ?Def {
    const c = f.db.crates.unkept[d.crate];
    const row = c.row(d);
    // What it stands for is in the body around it.
    if (row.kind == .opaque_type and row.parent != Def.none) return f.home(row.parent);
    if (row.kind == .fn_ or row.kind == .assoc_fn) {
        const p = row.place;
        if (p.node != .none and c.ast(p.buffer).tag(p.node) == .item_fn) {
            const fun = c.ast(p.buffer).as(.item_fn, p.node);
            // A method can inherit constness from a const trait impl.
            const method = row.kind == .assoc_fn and c.metadata.items[0].features.items.len != 0;
            if (!method and !fun.flags.is_const and !fun.flags.suspends() and
                !c.options.edition.isBlaze() and c.definesOpaque(p).len == 0 and
                (fun.ret == .none or !c.ast(p.buffer).inferred(fun.ret))) return null;
        }
    }
    return d;
}

fn one(f: *const Facts, i: usize) Said {
    const d = f.db.definitions[f.below + i];
    if (d == Def.none) return nothing;
    const digests = f.digests[i * parts ..][0..parts];
    const body = if (feeds(f, d)) |item| f.digests[f.position(item).? * parts + @backingInt(Part.body)] else 0;
    var all = [_]u128{
        f.names[i],                          digests[@backingInt(Part.shell)], digests[@backingInt(Part.scope)],
        digests[@backingInt(Part.children)], body,
    };
    const home = f.home(d);
    // Such a one has the digest of the part that it stands in.
    if (home != d and
        feeds(f, home) == null and
        all[1] == f.digests[f.position(home).? * parts + @backingInt(Part.body)])
    {
        all[1] = 0;
        all[4] = 0;
    }
    var out: Said = undefined;
    for (&out, 0..) |*to, seed| {
        const lo: u128 = std.hash.Wyhash.hash(seed * 2, std.mem.sliceAsBytes(&all));
        const hi: u128 = std.hash.Wyhash.hash(seed * 2 + 1, std.mem.sliceAsBytes(&all));
        to.* = hi << 64 | lo;
    }
    return out;
}

/// By position.
pub fn each(a: A, f: *const Facts, team: Team) A.Error![]Said {
    const Work = struct {
        f: *const Facts,
        out: []Said,

        fn of(w: *const @This(), _: usize, i: usize) void {
            w.out[i] = one(w.f, i);
        }
    };
    const out = try a.alloc(Said, f.names.len);
    team.each(out.len, @as(*const Work, &.{ .f = f, .out = out }), Work.of);
    return out;
}

/// Brings `list` up to date after an edit. `inside` got other bodies or are new, with all that lies in them, and `around`
/// got something that has a name.
pub fn renew(
    a: A,
    f: *const Facts,
    list: []Said,
    inside: []const []const Def,
    around: []const Def,
    gone: []const Def,
) A.Error!void {
    var all: std.ArrayList(Def) = .empty;
    defer all.deinit(a);
    for (inside) |these| {
        for (these) |d| {
            try all.append(a, d);
            try facts_mod.within(a, f.db.crates.unkept[d.crate], d, &all);
        }
    }
    try all.appendSlice(a, around);
    for (all.items) |d| {
        const i = f.position(d).?;
        list[i] = one(f, i);
    }
    for (gone) |d| list[f.position(d).?] = nothing;
}

pub fn sum(list: []const Said) [32]u8 {
    var out: Said = nothing;
    for (list) |x| {
        for (&out, x) |*to, y| {
            to.* +%= y;
        }
    }
    return @bitCast(out);
}

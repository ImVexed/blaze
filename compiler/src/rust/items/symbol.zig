//! The symbol by which declarations elsewhere and the compiler's own code find a function or static.
const ids = @import("../ids.zig");
const known = @import("../symbols.zig").known;
const Def = ids.Def;

pub const Symbol = struct { name: ids.Symbol, kind: enum { hook, internal, exported } };

/// What `d` defines, if it has a body. `c` is its crate.
pub fn of(c: anytype, d: Def) ?Symbol {
    const asked = c.askedOf(d);
    if (asked.contains(.panic_handler)) return .{ .name = known("panic_impl"), .kind = .hook };
    if (asked.contains(.rustc_std_internal_symbol)) return .{ .name = c.column(d, .name), .kind = .internal };
    return if (exported(c, d)) |name| .{ .name = name, .kind = .exported } else null;
}

/// The symbol that `#[export_name]` gives a definition, or `#[no_mangle]` leaves it.
pub fn exported(c: anytype, d: Def) ?ids.Symbol {
    return c.metadata.items[d.index].export_name orelse
        if (c.askedOf(d).contains(.no_mangle)) c.column(d, .name) else null;
}

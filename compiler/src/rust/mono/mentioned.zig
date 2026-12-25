//! The closures of the program's own crates that it reads the layout or the calls of for what it makes by itself, which
//! is in no record: tables, and functions that pass arguments on. `last.zig` compares them, because no function that
//! the program links has to say when a closure captures something else.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const T = ty.Term;

/// `suspends`: the program has a coroutine of it, whose layout is that of all it holds.
pub const Closure = struct { def: ids.Def, suspends: bool };

/// `made`: the numbers of the functions that are in no record.
pub fn of(queue: anytype, made: []const u32) ![]const Closure {
    var w: Walk(@TypeOf(queue.q)) = .{
        .q = queue.q,
        .ts = queue.ts,
        .a = queue.scratch,
        .below = if (queue.q.db.base) |b| @intCast(b.crates.unkept.len) else 0,
    };
    for (made) |i| _ = try w.visit(queue.jobs.items[i].key);
    var tables = queue.dispatch.vtables.tables.keyIterator();
    while (tables.next()) |key| {
        for ([_]T{ key.source, key.interface }) |t| {
            _ = try w.visit(t);
        }
    }
    // The numbers of types, which the tables are found by, are not the same in each run.
    w.found.sort(Order{ .of = w.found.keys() });
    const out = try queue.a.alloc(Closure, w.found.count());
    for (out, w.found.keys(), w.found.values()) |*to, def, suspends| to.* = .{ .def = def, .suspends = suspends };
    return out;
}

const Order = struct {
    of: []const ids.Def,

    pub fn lessThan(o: Order, i: usize, j: usize) bool {
        const x, const y = .{ o.of[i], o.of[j] };
        return if (x.crate != y.crate) x.crate < y.crate else x.index < y.index;
    }
};

fn Walk(comptime Q: type) type {
    return struct {
        q: Q,
        ts: ty.Types,
        a: std.mem.Allocator,
        below: u32,
        seen: std.AutoHashMapUnmanaged(T, void) = .empty,
        found: std.AutoArrayHashMapUnmanaged(ids.Def, bool) = .empty,

        pub fn visit(w: *@This(), t: T) anyerror!T {
            // A library's own types name nothing of the program.
            if (ty.isKnown(t) or ty.layerOf(t) != w.ts.global.own) return t;
            if ((try w.seen.getOrPut(w.a, t)).found_existing) return t;
            switch (w.ts.get(t)) {
                inline .closure, .coroutine, .coroutine_closure, .fn_def => |x, tag| if (!x.def.isMade() and
                    x.def.crate >= w.below)
                {
                    // The function of a closure has its name. Any other says in its declaration all that there is to
                    // see.
                    const kind = w.q.kind(x.def);
                    if (tag == .fn_def and (kind == .fn_ or kind == .assoc_fn or kind == .constructor)) {
                        return fold.mapChildren(w.ts, t, w);
                    }
                    const suspends = tag == .coroutine or tag == .coroutine_closure or kind != .closure;
                    const slot = try w.found.getOrPut(w.a, x.def);
                    slot.value_ptr.* = suspends or slot.found_existing and slot.value_ptr.*;
                    // A closure is as large as those that it captures.
                    if (!slot.found_existing and kind == .closure) {
                        _ = try fold.mapChildren(w.ts, (try w.q.callable(x.def)).captures, w);
                    }
                },
                else => {},
            }
            return fold.mapChildren(w.ts, t, w);
        }
    };
}

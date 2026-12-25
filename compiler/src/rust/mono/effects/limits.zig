//! Whether anybody limits what the functions of a program do. Where nobody does, no function can do too much.
const row = @import("../../effect.zig");
const Def = @import("../../ids.zig").Def;
const effects = @import("mod.zig");

pub fn any(queue: anytype) !bool {
    var limits: Limits = .{};
    defer limits.seen.deinit(queue.scratch);
    if (inData(queue)) return true;
    for (0..queue.jobs.items.len) |i| if (try limits.one(queue, i)) return true;
    return false;
}

/// Whether data has the address of a function that has to be pure.
pub fn inData(queue: anytype) bool {
    var images = queue.pool.pure.keyIterator();
    while (images.next()) |id| if (queue.pool.image(id.*).state == .placed) return true;
    return false;
}

pub const Limits = struct {
    /// Each instance of a function has the same declaration, but for those that the compiler makes itself.
    seen: @import("../../map.zig").Map(Def, bool) = .empty,

    /// Whether the function of a prepared job has one.
    pub fn one(l: *Limits, queue: anytype, i: usize) !bool {
        const job = queue.jobs.items[i];
        const how = queue.howOf(job);
        if (how.bounds != null or how.machine != null or how.shim != null) return false;
        const linked = if (queue.workOf(i).linked) |x| x.code.? else null;
        if (if (linked) |c| c.pure.len != 0 else false) return true;
        const own = if (linked) |c| !c.made else !queue.made.contains(job.key);
        const d = queue.ts.get(job.key).fn_def.def;
        if (own and
            linked == null and
            how.external == null and
            how.forward == null and
            try effects.asksPure(queue, i))
        {
            return true;
        }
        const read = try l.seen.getOrPut(queue.scratch, d);
        if (!read.found_existing) {
            read.value_ptr.* = false;
            if (!d.isMade() and queue.q.node(d) == .item_fn and queue.q.node(d).item_fn.flags.callback_limit) {
                return true;
            }
        }
        if (!own or read.value_ptr.*) return false;
        read.value_ptr.* = true;
        const said = try effects.declaration(queue.q, d, how.external != null);
        // What is known of an import is what it does. No row has an effect that is trusted not to be there.
        return if (how.external != null) said.seeds & ~said.allowed != 0 else said.allowed | said.trusted != row.all;
    }
};

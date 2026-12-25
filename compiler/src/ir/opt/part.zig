//! Some functions of a module as a module of their own, so that the steps of a build need not go through all of them.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const offers = @import("finished.zig").offers;
const A = std.mem.Allocator;

pub const Part = struct {
    /// First the functions that were asked for, in their order. Then what they call: with its body if that could end up
    /// in a caller, and otherwise only as whoever calls it sees it.
    module: ssa.Module,
    /// By function here, its number in the whole module.
    whole: std.ArrayList(u32),

    /// `a` is an arena. The part has the module's data, and lists of its own for all that the numbers of functions are
    /// in.
    pub fn of(a: A, m: *const ssa.Module, asked: []const u32) A.Error!Part {
        var part: Part = .{ .module = m.*, .whole = .empty };
        part.module.functions = .empty;
        part.module.entries = null;
        part.module.traces = null;
        var here: std.AutoHashMapUnmanaged(u32, u32) = .empty;
        for (asked) |id| try part.number(a, &here, id);
        var i: usize = 0;
        while (i < part.whole.items.len) : (i += 1) {
            const f = &m.functions.items[part.whole.items[i]];
            if (i >= asked.len and !offers(f)) {
                try part.module.functions.append(a, f.emptyBody());
                continue;
            }
            var own = f.*;
            own.insts = try f.insts.clone(a);
            for (own.insts.items(.op), own.insts.items(.aux)) |op, *id| switch (op) {
                .call, .fn_ptr => if (id.* < m.functions.items.len) {
                    try part.number(a, &here, id.*);
                    id.* = here.get(id.*).?;
                },
                else => {},
            };
            try part.module.functions.append(a, own);
        }
        return part;
    }

    fn number(part: *Part, a: A, here: *std.AutoHashMapUnmanaged(u32, u32), id: u32) A.Error!void {
        const slot = try here.getOrPut(a, id);
        if (slot.found_existing) return;
        slot.value_ptr.* = @intCast(part.whole.items.len);
        try part.whole.append(a, id);
    }

    /// Gives the functions that a function of this part names the numbers of the whole module.
    pub fn back(part: *const Part, f: *ssa.Function) void {
        for (f.insts.items(.op), f.insts.items(.aux)) |op, *id| switch (op) {
            .call, .fn_ptr => if (id.* < part.whole.items.len) {
                id.* = part.whole.items[id.*];
            },
            else => {},
        };
    }
};

//! What a program keeps of the queue that made it, whose memory goes when the walk is over. The code of the functions
//! lies elsewhere from the start: see `Queue.stays`.
const std = @import("std");
const mono = @import("mod.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const record = @import("record.zig");
const A = std.mem.Allocator;

/// Fields of the product that somebody gives before the walk, or that are for programs that keep the queue's memory,
/// and numbers.
const given = .{
    "function", "order",    "cell",          "roots",      "compare",    "kept",
    "target",   "cfg",      "cfg_flags",     "archives",   "loads",      "entry",
    "library",  "owners",   "inspect_roots", "arguments",  "test_child", "explain",
    "begins",   "standing", "chain",         "audit_caps", "audit_rows", "flow_site",
    "step",     "at",       "constant",      "bytes",
};
const taken = .{ "spans", "threads", "linked", "capabilities", "effects" };
const words = .{ "fault", "member" };
const Module = struct {
    const given = .{ "traces", "personality", "word", "rodata_alignment", "globals_alignment", "entries", "exports" };
    const lists = .{
        "vtable_entries", "rodata",      "globals", "data_pointers", "fixed", "sections",
        "extern_syms",    "definitions", "pieces",
    };
    /// Each in its own way.
    const others = .{ "functions", "threads", "extern_sym_map" };
};
comptime {
    @setEvalBranchQuota(20_000);
    all(mono.Product, given ++ taken ++ words ++ .{"module"});
    all(ssa.Module, Module.given ++ Module.lists ++ Module.others);
}

fn all(comptime V: type, comptime names: anytype) void {
    for (std.meta.fieldNames(V)) |field| {
        for (names) |name| {
            if (std.mem.eql(u8, name, field)) break;
        } else @compileError(@typeName(V) ++ "." ++ field ++ ": say here whether it is in the queue's memory");
    }
}

/// After the last that the queue does. Its memory can go then.
pub fn leave(queue: *mono.Queue) A.Error!void {
    const a = queue.stays;
    const out = queue.out;
    inline for (taken) |name| @field(out, name) = try record.copy(a, @field(out, name));
    try said(a, out);
    const m = &out.module;
    std.debug.assert(m.traces == null and m.entries == null and m.exports.len == 0);
    for (m.functions.items, 0..) |*f, i| {
        // The name of a record's code is the record's.
        if (i < queue.jobs.items.len and queue.workOf(i).linked != null) continue;
        f.name = try a.dupe(u8, f.name);
        f.machine = try record.copy(a, f.machine);
    }
    inline for (Module.lists) |name| @field(m, name) = .fromOwnedSlice(try record.copy(a, @field(m, name).items));
    m.threads = try record.copy(a, m.threads);
    m.extern_sym_map = .empty;
    try m.extern_sym_map.ensureTotalCapacity(a, @intCast(m.extern_syms.items.len));
    for (m.extern_syms.items, 0..) |name, i| m.extern_sym_map.putAssumeCapacity(name, @intCast(i));
}

/// The same for what a refused program says.
pub fn said(a: A, out: *mono.Product) A.Error!void {
    inline for (words) |name| @field(out, name) = try record.copy(a, @field(out, name));
}

const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const squeeze = @import("../fast/squeeze.zig");
const add = ssa.digest.add;
const tables = @import("unwind_tables.zig");
const Hash = std.crypto.hash.sha2.Sha256;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;

const Callees = @import("common.zig").Callees;
const Bodies = @import("bodies.zig").Bodies;
const pack = @import("pack.zig");
pub const Goal = pack.Goal;
pub const Options = pack.Options;
pub const TestFiles = pack.Files;

// The rest of Frame.saved is undefined.
pub const Frame = struct {
    base: u8,
    size: u32,
    saved: []const tables.Frame.Saved,

    pub fn of(f: *const ?tables.Frame) ?Frame {
        if (f.*) |*x| {
            return .{ .base = x.base, .size = x.size, .saved = x.saved[0..x.len] };
        }
        return null;
    }

    pub fn unpack(f: Frame) tables.Frame {
        var out: tables.Frame = .{ .base = f.base, .size = f.size };
        for (f.saved) |s| out.keep(s.reg, s.below);
        return out;
    }
};

/// Capture before relocation so moving a callee does not change its callers.
pub const Inventory = struct {
    pub const Function = struct { digest: S, name: S = "", size_bytes: u64 };
    a: A,
    functions: []Function = &.{},

    /// Stream borrowed native rows instead of retaining a size report.
    stream: ?struct { context: *anyopaque, emit: *const fn (*anyopaque, pack.Key, pack.Key, S) void } = null,

    fn collect(
        inv: *Inventory,
        p: *const pack.Store,
        m: *const ssa.Module,
        bodies: ?Bodies,
        results: anytype,
    ) A.Error!void {
        // A local pack can contain unrelated rows. Export from the build.
        if (inv.stream) |sink| {
            var seen: std.AutoHashMapUnmanaged(pack.Key, void) = .empty;
            var w: squeeze.Writer = .{ .by = {}, .a = p.a };
            for (p.keys[0..results.len], results) |maybe, *result| {
                const key = maybe orelse continue;
                if ((try seen.getOrPut(p.a, key)).found_existing) continue;
                w.bytes.clearRetainingCapacity();
                if (try Store.saveCode(&w, result)) sink.emit(sink.context, p.domain, key, w.bytes.items);
            }
            return;
        }
        inv.functions = try inv.a.alloc(Function, m.functions.items.len);
        var callees: Callees = .{};
        defer callees.deinit(p.a);
        const none: std.meta.Child(@TypeOf(results)) = .{ .frame = 0 };
        for (m.functions.items, inv.functions, 0..) |*f, *row, i| {
            const at = if (bodies) |b| b.group[i] else i;
            const result = if (at == Bodies.none) &none else &results[at];
            // Both backends have already checked every frame.
            const code = result.save(result.frame catch unreachable);
            if (f.machine == null) {
                try callees.read(p.a, f);
                std.debug.assert(code.rebind(callees));
            }
            const bytes = if (@hasField(@TypeOf(code), "words")) std.mem.sliceAsBytes(code.words) else code.bytes;
            var hash = Hash.init(.{});
            add(&hash, code);
            row.* = .{
                .digest = try inv.a.dupe(u8, &std.fmt.bytesToHex(hash.finalResult(), .lower)),
                .size_bytes = bytes.len,
            };
        }
    }
};

pub const Store = struct {
    inventory: ?*Inventory = null,
    pack: pack.Store,

    pub fn open(
        a: A,
        io: Io,
        home: S,
        options: Options,
        target: @import("executable.zig").Target,
        cpu: @import("../cpu_features.zig").CpuFeatures,
        m: *const ssa.Module,
    ) !Store {
        return .{ .pack = try .openPack(a, io, home, options, @tagName(target), cpu, m, null) };
    }

    /// Once per group of functions with final masks. Install verified
    /// replies before dispatch. The ordinary take path handles all hits.
    pub fn missing(s: *const Store, a: A, m: *const ssa.Module, order: []const usize, masks: ?[]const u32) !pack.Batch {
        std.debug.assert(m.functions.items.len == s.pack.keys.len);
        var batch: pack.Batch = .{ .domain = s.pack.domain };
        for (order) |i| {
            std.debug.assert(i < m.functions.items.len);
            var callees: Callees = .{};
            defer callees.deinit(a);
            try callees.read(a, &m.functions.items[i]);
            const key = s.keyOf(&m.functions.items[i], callees, masks) orelse continue;
            if (!s.pack.rows.contains(key)) try batch.want(a, key);
        }
        return batch;
    }

    /// Called by disjoint jobs after inlining, vectorization and publication
    /// of the exact callee masks seen by this allocation. Numbers in the SSA
    /// for direct calls are rebound before the merge resolves addresses.
    fn keyOf(s: *const Store, f: *const ssa.Function, callees: Callees, masks: ?[]const u32) ?pack.Key {
        if (f.machine != null) return null;
        var h = Hash.init(.{});
        var body = f.*;
        if (builtin.is_test and s.pack.options.omit_instructions) body.insts = .{};
        @import("bodies.zig").feed(&h, body, callees);
        if (masks) |table| {
            for (callees.list.items) |id| {
                if (id >= table.len) return null;
                add(&h, table[id]);
            }
        }
        return h.finalResult();
    }

    /// `i` is the place of `result` among those that `capture` gets.
    pub fn take(
        s: *Store,
        a: A,
        i: usize,
        f: *const ssa.Function,
        callees: Callees,
        masks: ?[]const u32,
        result: anytype,
    ) A.Error!bool {
        const key = s.keyOf(f, callees, masks) orelse return false;
        var r = s.pack.lookup(i, key) orelse return false;
        const T = std.meta.Child(@TypeOf(result));
        const x = r.one(a, T.Saved) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.OutOfStep => {
                s.pack.refuse(i);
                return false;
            },
        };
        if (!x.rebind(callees)) {
            s.pack.refuse(i);
            return false;
        }
        result.restore(x);
        return true;
    }

    /// After all checks and before addresses are written into the patches. Without `bodies`, one result for each
    /// function.
    pub fn capture(s: *Store, m: *const ssa.Module, bodies: ?Bodies, results: anytype) A.Error!void {
        if (s.inventory) |inv| try inv.collect(&s.pack, m, bodies, results);
        return s.pack.publish(results, if (bodies) |b| b.uses else null, saveCode);
    }

    fn saveCode(w: *squeeze.Writer, result: anytype) A.Error!bool {
        const saved = result.save(result.frame catch return false);
        try w.one(@TypeOf(saved), &saved);
        return true;
    }
};

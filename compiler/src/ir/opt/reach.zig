//! Takes out of a program what `Module.entries` cannot reach: functions, constants, statics, thread-locals and
//! imports. The front end asks for an instance once anything names it, and the optimizer then inlines most of them
//! away, so this runs after inlining too. It knows no name and no library: something stays only if an entry, or
//! something that stays, holds its address.
//!
//! A function that goes keeps its number and loses its body, so that every table by function stays right.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Module = ssa.Module;
const Piece = Module.Piece;
const Team = @import("../../fast/team.zig").Team;
const general = @import("../../fast/general.zig").general;
const ArrayList = std.ArrayList;
const heap = std.heap;
const math = std.math;
const mem = std.mem;
const sort = std.sort;

pub const What = enum {
    /// Bodies, and the addresses in data that nobody can read any more.
    functions,
    /// Also closes the gaps in the data, and leaves out imports that nothing names.
    all,
};

/// `m` owns the list of its functions. All else may belong to someone else, and is replaced instead of changed.
/// `a` is an arena.
pub fn run(a: A, team: Team, m: *Module, what: What) !void {
    const all = try stays(a, team, m, what, null) orelse return;
    const moves = all.moves orelse return;
    try moves.rename(a, team, m.functions.items);
}

/// The same, but the functions keep the places and the numbers that they name. Those that go still lose their bodies,
/// unless `names` says what they name. Null if everything stays.
pub fn stays(a: A, team: Team, m: *Module, what: What, names: ?Names) !?Stays {
    if (!@import("../passes.zig").runs(.reach)) return null;
    const entries = m.entries orelse return null;
    std.debug.assert(entries.len != 0);
    var temp = heap.ArenaAllocator.init(heap.smp_allocator);
    defer temp.deinit();
    var r: Reach = try .init(temp.allocator(), m);
    r.team = team;
    r.names = names;
    try r.walk(entries);
    if (names == null) {
        for (m.functions.items, r.functions) |*f, there| {
            if (!there and !f.absent()) {
                f.* = .{ .name = f.name };
            }
        }
    }
    const functions = try a.dupe(bool, r.functions);
    if (what == .functions or r.fixed) {
        try r.unlink(a);
        return .{ .functions = functions, .moves = null };
    }
    return .{ .functions = functions, .moves = try r.close(a) };
}

pub const Stays = struct {
    /// By function, whether something reaches it.
    functions: []const bool,
    /// Null if all that stays lies where it lay.
    moves: ?Moves,
};

/// What the functions of a program name, from someone who knows it without their bodies.
pub const Names = struct {
    of: *anyopaque,
    /// Calls `Walker.name` and `Walker.function` for all that function `id` names. False if that is not known.
    tell: *const fn (of: *anyopaque, id: u32, w: *Walker) Failure!bool,
    /// After this, it is known for these.
    learn: *const fn (of: *anyopaque, ids: []const u32) anyerror!void,
};

/// Where everything that stays lies now, by where it lay, and the new numbers of the imports and thread-locals.
pub const Moves = struct {
    constants: Area,
    globals: Area,
    imports: []const u32,
    threads: []const u32,

    pub const What = enum { constant, global, import, thread };

    pub fn of(x: *const Moves, what: Moves.What, old: u32) u32 {
        return switch (what) {
            .constant => moved(x.constants, old),
            .global => moved(x.globals, old),
            .import => x.imports[old],
            .thread => x.threads[old],
        };
    }

    fn moved(x: Area, at: u32) u32 {
        const i = x.find(at).?;
        std.debug.assert(x.there[i]);
        return x.to[i] + (at - x.pieces[i].at);
    }

    fn rename(x: *const Moves, a: A, team: Team, functions: []ssa.Function) !void {
        var made: ssa.jobs.Made(A.Error) = undefined;
        try made.init(a, team);
        defer made.deinit();
        const all: Rename = .{ .moves = x, .functions = functions, .made = &made };
        team.each(functions.len, &all, Rename.function);
        try made.failures.check();
    }
};

/// Constants or globals.
const Area = struct {
    global: bool,
    /// By place. None overlap.
    pieces: []const Piece,
    there: []bool,
    /// Where each piece comes to lie.
    to: []u32 = &.{},

    fn init(a: A, m: *const Module, global: bool) !Area {
        var list: ArrayList(Piece) = .empty;
        for (m.pieces.items) |p| if (p.global == global) try list.append(a, p);
        mem.sortUnstable(Piece, list.items, {}, struct {
            fn less(_: void, x: Piece, y: Piece) bool {
                return if (x.at != y.at) x.at < y.at else x.len < y.len;
            }
        }.less);
        var n: usize = 0;
        for (list.items) |p| {
            if (n != 0) {
                const last = &list.items[n - 1];
                // Two constants can share bytes.
                if (p.at < last.at + last.len or p.at == last.at) {
                    last.len = @max(last.len, p.at + p.len - last.at);
                    last.alignment = @max(last.alignment, p.alignment);
                    last.kept = last.kept or p.kept;
                    last.writable = last.writable or p.writable;
                    continue;
                }
            }
            list.items[n] = p;
            n += 1;
        }
        const there = try a.alloc(bool, n);
        @memset(there, false);
        return .{ .global = global, .pieces = list.items[0..n], .there = there };
    }

    fn dupe(x: Area, a: A) !Area {
        return .{
            .global = x.global,
            .pieces = try a.dupe(Piece, x.pieces),
            .there = try a.dupe(bool, x.there),
            .to = try a.dupe(u32, x.to),
        };
    }

    fn holds(x: Area, at: u32) ?u32 {
        const i = x.find(at) orelse return null;
        return if (at < x.pieces[i].at + x.pieces[i].len) i else null;
    }

    /// The piece that holds `at`, or else the one that ends there.
    fn find(x: Area, at: u32) ?u32 {
        const i = sort.upperBound(Piece, x.pieces, at, struct {
            fn order(place: u32, p: Piece) math.Order {
                return math.order(place, p.at);
            }
        }.order);
        if (i == 0) return null;
        const p = x.pieces[i - 1];
        return if (at <= p.at + p.len) @intCast(i - 1) else null;
    }
};

const Found = union(enum) { function: u32, constant: u32, global: u32 };

pub const Failure = error{ OutOfMemory, InvalidFunctionReference, InvalidSymbol, InvalidThreadLocal };

/// One worker, who marks what it reaches and keeps what it was the first to reach.
pub const Walker = struct {
    r: *Reach align(128),
    found: ArrayList(Found) = .empty,
    /// Functions of which `Reach.names` does not know what they name.
    unknown: ArrayList(u32) = .empty,
    failure: ?Failure = null,

    /// Whether nobody was here before.
    pub fn first(mark: *bool) bool {
        return !@atomicLoad(bool, mark, .monotonic) and !@atomicRmw(bool, mark, .Xchg, true, .monotonic);
    }

    fn fix(w: *Walker) void {
        @atomicStore(bool, &w.r.fixed, true, .monotonic);
    }

    pub fn function(w: *Walker, id: u32) Failure!void {
        if (id >= w.r.functions.len) return error.InvalidFunctionReference;
        if (first(&w.r.functions[id])) try w.found.append(general, .{ .function = id });
    }

    fn data(w: *Walker, global: bool, at: u32) Failure!void {
        const x = w.r.area(global);
        // The addresses outside all pieces stay in any case.
        const i = x.find(at) orelse return w.fix();
        if (first(&x.there[i])) try w.found.append(general, if (global) .{ .global = i } else .{ .constant = i });
    }

    /// The same for an address that does not say what it belongs to: also what ends there.
    fn around(w: *Walker, global: bool, at: u32) Failure!void {
        try w.data(global, at);
        const x = w.r.area(global);
        const i = x.find(at -| 1) orelse return;
        if (x.pieces[i].at + x.pieces[i].len == at) try w.data(global, x.pieces[i].at);
    }

    fn import(w: *Walker, sym: u32) Failure!void {
        if (sym >= w.r.imports.len) return error.InvalidSymbol;
        if (!first(&w.r.imports[sym])) return;
        // The program itself can define what it imports.
        for (w.r.m.definitions.items) |d| {
            if (d.sym == sym) switch (d.at) {
                .code => |c| try w.function(c.function),
                .global => |at| try w.around(true, at),
            };
        }
    }

    /// An instruction names it.
    pub fn name(w: *Walker, what: Moves.What, n: u32) Failure!void {
        return switch (what) {
            .constant, .global => w.data(what == .global, n),
            .import => w.import(n),
            .thread => w.thread(n),
        };
    }

    fn pointer(w: *Walker, p: ssa.DataPointer) Failure!void {
        switch (p.target) {
            .function => |id| try w.function(id),
            .external => |to| try w.import(to.sym),
            .rodata, .global => |at| if (p.object == ssa.NONE)
                try w.around(p.target == .global, at)
            else
                try w.data(p.target == .global, p.object),
        }
    }

    fn thread(w: *Walker, number: u32) Failure!void {
        const r = w.r;
        if (number >= r.threads.len) return error.InvalidThreadLocal;
        if (!first(&r.threads[number])) return;
        const start = r.m.threads.at + r.m.threads.offsets[number];
        for (r.pointersIn(start, start + r.m.threads.shapes[number].len)) |p| try w.pointer(p);
    }

    fn roots(w: *Walker, entries: []const ssa.FnId) Failure!void {
        const r = w.r;
        const m = r.m;
        for (entries) |id| try w.function(id);
        if (m.personality) |id| try w.function(id);
        for (r.constants.pieces) |p| if (p.kept) try w.data(false, p.at);
        for (r.globals.pieces) |p| if (p.kept) try w.data(true, p.at);
        for (m.data_pointers.items) |p| {
            if (r.globals.holds(p.at) == null and !Reach.threaded(m.threads, p.at)) {
                w.fix();
                try w.pointer(p);
            }
        }
        // By place, as they are made.
        const slots = m.vtable_entries.items;
        std.debug.assert(sort.isSorted(ssa.VtableEntry, slots, {}, struct {
            fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
                return x.rodata_offset < y.rodata_offset;
            }
        }.less));
        for (slots) |s| {
            if (r.constants.holds(s.rodata_offset) == null) {
                w.fix();
                try w.function(s.callee);
            }
        }
    }

    fn visit(w: *Walker, found: Found) Failure!void {
        const r = w.r;
        switch (found) {
            .function => |id| {
                const f = &r.m.functions.items[id];
                if (f.machine) |x| return w.machine(x);
                const names = r.names orelse return w.body(f);
                if (!f.absent() and !try names.tell(names.of, id, w)) try w.unknown.append(general, id);
            },
            .global => |i| {
                const p = r.globals.pieces[i];
                for (r.pointersIn(p.at, p.at + p.len)) |x| try w.pointer(x);
            },
            .constant => |i| {
                const p = r.constants.pieces[i];
                const slots = r.m.vtable_entries.items;
                const start = sort.lowerBound(ssa.VtableEntry, slots, p.at, struct {
                    fn order(at: u32, s: ssa.VtableEntry) math.Order {
                        return math.order(at, s.rodata_offset);
                    }
                }.order);
                for (slots[start..]) |s| {
                    if (s.rodata_offset >= p.at + p.len) break;
                    try w.function(s.callee);
                }
            },
        }
    }

    fn body(w: *Walker, f: *const ssa.Function) Failure!void {
        const lhs = f.insts.items(.lhs);
        const aux = f.insts.items(.aux);
        for (f.insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => try w.function(aux[i]),
            else => if (named(op)) |what| try w.name(what, lhs[i]),
        };
    }

    fn machine(w: *Walker, x: *const ssa.Machine) Failure!void {
        for (x.refs) |ref| switch (ref.kind) {
            .call, .function => |id| try w.function(id),
            .external => |sym| {
                try w.import(sym);
                w.fix();
            },
            .rodata, .global => |at| {
                try w.around(ref.kind == .global, at);
                w.fix();
            },
            // Its number and its distance stand in the bytes of the code.
            .thread => |t| {
                try w.thread(t.number);
                w.fix();
            },
        };
        for (x.fields) |field| {
            w.fix();
            switch (field.target) {
                .global => |at| try w.around(true, at),
                .symbol => |sym| try w.import(sym),
                .thread => |t| try w.thread(t.number),
                .code, .absolute, .tls_index => {},
            }
        }
    }
};

/// What the first operand of an instruction is a place or a number of.
pub fn named(op: ssa.Op) ?Moves.What {
    return switch (op) {
        .str_ptr => .constant,
        .global_addr => .global,
        .extern_addr => .import,
        .thread_addr => .thread,
        else => null,
    };
}

const Reach = struct {
    a: A,
    m: *Module,
    names: ?Names = null,
    functions: []bool,
    imports: []bool,
    threads: []bool,
    constants: Area,
    globals: Area,
    /// Something here holds a place that cannot change: compiled C, assembly, or an address in no piece.
    fixed: bool,
    team: Team = .{},

    fn init(a: A, m: *Module) !Reach {
        const r: Reach = .{
            .a = a,
            .m = m,
            .functions = try a.alloc(bool, m.functions.items.len),
            .imports = try a.alloc(bool, m.extern_syms.items.len),
            .threads = try a.alloc(bool, m.threads.offsets.len),
            .constants = try .init(a, m, false),
            .globals = try .init(a, m, true),
            // The program finds what is in a section by where the section starts and ends.
            .fixed = m.sections.items.len != 0,
        };
        @memset(r.functions, false);
        @memset(r.imports, false);
        @memset(r.threads, false);
        return r;
    }

    fn area(r: *Reach, global: bool) *Area {
        return if (global) &r.globals else &r.constants;
    }

    fn pointersIn(r: *const Reach, start: usize, end: usize) []const ssa.DataPointer {
        const list = r.m.data_pointers.items;
        const order = struct {
            fn order(at: usize, p: ssa.DataPointer) math.Order {
                return math.order(at, p.at);
            }
        }.order;
        const first = sort.lowerBound(ssa.DataPointer, list, start, order);
        return list[first..][0..sort.lowerBound(ssa.DataPointer, list[first..], end, order)];
    }

    /// Whether the thread-locals' first bytes are here.
    fn threaded(t: ssa.Threads, at: u32) bool {
        return t.offsets.len != 0 and at >= t.at;
    }

    fn walk(r: *Reach, entries: []const ssa.FnId) !void {
        const walkers = try r.a.alloc(Walker, r.team.size());
        @memset(walkers, .{ .r = r });
        defer for (walkers) |*w| {
            w.found.deinit(general);
            w.unknown.deinit(general);
        };
        try walkers[0].roots(entries);
        var work: ArrayList(Found) = .empty;
        // Ends, as each function and each piece comes in once.
        while (true) {
            work.clearRetainingCapacity();
            for (walkers) |*w| {
                try work.appendSlice(r.a, w.found.items);
                w.found.clearRetainingCapacity();
            }
            if (work.items.len == 0) {
                var unknown: ArrayList(u32) = .empty;
                for (walkers) |*w| {
                    try unknown.appendSlice(r.a, w.unknown.items);
                    w.unknown.clearRetainingCapacity();
                }
                if (unknown.items.len == 0) return;
                mem.sortUnstable(u32, unknown.items, {}, sort.asc(u32));
                try r.names.?.learn(r.names.?.of, unknown.items);
                for (unknown.items) |id| try work.append(r.a, .{ .function = id });
            }
            const Round = struct {
                walkers: []Walker,
                work: []const Found,

                fn visit(round: *const @This(), lane: usize, i: usize) void {
                    const w = &round.walkers[lane];
                    w.visit(round.work[i]) catch |err| {
                        w.failure = err;
                    };
                }
            };
            const round: Round = .{ .walkers = walkers, .work = work.items };
            // Few are done before a team has woken.
            const team: Team = if (work.items.len < 256) .{} else r.team;
            team.each(work.items.len, &round, Round.visit);
            for (walkers) |w| if (w.failure) |err| return err;
        }
    }

    fn slotStays(r: *const Reach, s: ssa.VtableEntry) bool {
        return if (r.constants.holds(s.rodata_offset)) |i| r.constants.there[i] else true;
    }

    /// `old` is where the thread-locals lay when `p` was made.
    fn pointerStays(r: *const Reach, old: ssa.Threads, p: ssa.DataPointer) bool {
        if (r.globals.holds(p.at)) |i| return r.globals.there[i];
        if (!threaded(old, p.at)) return true;
        return r.threads[local(old, p.at).?];
    }

    /// The thread-local whose first bytes hold `at`.
    fn local(t: ssa.Threads, at: u32) ?usize {
        for (t.offsets, t.shapes, 0..) |offset, shape, i| {
            const start = t.at + offset;
            if (at >= start and at < start + shape.len) return i;
        }
        return null;
    }

    /// The data stays where it is. Its addresses of functions that are gone become zeros.
    fn unlink(r: *Reach, a: A) !void {
        const m = r.m;
        var slots: std.ArrayListUnmanaged(ssa.VtableEntry) = try .initCapacity(a, m.vtable_entries.items.len);
        for (m.vtable_entries.items) |s| if (r.slotStays(s)) slots.appendAssumeCapacity(s);
        m.vtable_entries = slots;
        var pointers: std.ArrayListUnmanaged(ssa.DataPointer) = try .initCapacity(a, m.data_pointers.items.len);
        for (m.data_pointers.items) |p| if (r.pointerStays(m.threads, p)) pointers.appendAssumeCapacity(p);
        m.data_pointers = pointers;
    }

    /// What stays moves together. Neighbours that both stay keep their distance, because the end of one can be the
    /// start of the next and an address there does not say which of them it means.
    fn layout(r: *Reach, x: *Area) !u32 {
        x.to = try r.a.alloc(u32, x.pieces.len);
        var end: u32 = 0;
        var i: usize = 0;
        while (i < x.pieces.len) {
            if (!x.there[i]) {
                i += 1;
                continue;
            }
            var last = i;
            var alignment: u32 = 1;
            while (last < x.pieces.len and x.there[last]) : (last += 1) {
                alignment = @max(alignment, x.pieces[last].alignment);
            }
            // The first place behind `end` that lies as the old one did.
            const start = end + ((x.pieces[i].at -% end) & (alignment - 1));
            for (x.pieces[i..last], x.to[i..last]) |p, *to| to.* = start + (p.at - x.pieces[i].at);
            end = x.to[last - 1] + x.pieces[last - 1].len;
            i = last;
        }
        return end;
    }

    fn copy(r: *Reach, a: A, x: *Area, from: []const u8) !std.ArrayListUnmanaged(u8) {
        const out = try a.alloc(u8, try r.layout(x));
        @memset(out, 0);
        for (x.pieces, x.there, x.to) |p, there, to| if (there) @memcpy(out[to..][0..p.len], from[p.at..][0..p.len]);
        return .fromOwnedSlice(out);
    }

    fn numbers(a: A, there: []const bool) ![]u32 {
        const out = try a.alloc(u32, there.len);
        var n: u32 = 0;
        for (there, out) |yes, *to| {
            to.* = if (yes) n else ssa.NONE;
            n += @intFromBool(yes);
        }
        return out;
    }

    fn close(r: *Reach, a: A) !Moves {
        const m = r.m;
        const old = m.*;
        m.rodata = try r.copy(a, &r.constants, old.rodata.items);
        m.globals = try r.copy(a, &r.globals, old.globals.items);
        const syms = try numbers(a, r.imports);
        m.extern_syms = .empty;
        m.extern_sym_map = .empty;
        for (old.extern_syms.items, r.imports) |name, there| if (there) try m.extern_syms.append(a, name);
        const locals = try numbers(a, r.threads);
        var images: ArrayList(ssa.ThreadImage) = .empty;
        for (old.threads.offsets, old.threads.shapes, r.threads) |offset, shape, there| {
            if (there) {
                const bytes = try r.a.alloc(u8, shape.len);
                // What the globals do not hold starts as zeros.
                const from = old.globals.items[@min(old.globals.items.len, old.threads.at + offset)..];
                const n = @min(from.len, bytes.len);
                @memcpy(bytes[0..n], from[0..n]);
                @memset(bytes[n..], 0);
                try images.append(r.a, .{
                    .bytes = bytes,
                    .alignment = shape.alignment,
                    .linked = r.pointersIn(old.threads.at + offset, old.threads.at + offset + shape.len).len != 0,
                });
            }
        }
        m.threads = .{};
        try m.placeThreads(a, images.items);

        m.vtable_entries = .empty;
        for (old.vtable_entries.items) |s| {
            if (r.slotStays(s)) {
                try m.vtable_entries.append(a, .{
                    .rodata_offset = Moves.moved(r.constants, s.rodata_offset),
                    .callee = s.callee,
                });
            }
        }
        // Only the optimizer asks what is fixed, and it is done.
        m.fixed = .empty;
        m.data_pointers = .empty;
        for (old.data_pointers.items) |p| {
            if (r.pointerStays(old.threads, p)) {
                var to = p;
                to.at = if (threaded(old.threads, p.at)) at: {
                    const number = local(old.threads, p.at).?;
                    break :at m.threads.at +
                        m.threads.offsets[locals[number]] +
                        (p.at - old.threads.at - old.threads.offsets[number]);
                } else Moves.moved(r.globals, p.at);
                switch (to.target) {
                    .function => {},
                    .external => |*x| x.sym = syms[x.sym],
                    inline .rodata, .global => |*at, tag| {
                        const x = if (tag == .global) r.globals else r.constants;
                        const object = if (p.object == ssa.NONE) at.* else p.object;
                        to.object = Moves.moved(x, object);
                        at.* = at.* -% object +% to.object;
                    },
                }
                if (p.tables.len != 0) to.tables.offset = Moves.moved(r.constants, p.tables.offset);
                try m.data_pointers.append(a, to);
            }
        }
        m.definitions = .empty;
        for (old.definitions.items) |d| {
            if (r.imports[d.sym]) {
                var to = d;
                to.sym = syms[d.sym];
                if (d.at == .global) to.at.global = Moves.moved(r.globals, d.at.global);
                try m.definitions.append(a, to);
            }
        }
        m.pieces = .empty;
        for ([_]Area{ r.constants, r.globals }) |x| {
            for (x.pieces, x.there, x.to) |p, there, to| {
                if (there) {
                    var own = p;
                    own.at = to;
                    try m.pieces.append(a, own);
                }
            }
        }

        return .{
            .constants = try r.constants.dupe(a),
            .globals = try r.globals.dupe(a),
            .imports = syms,
            .threads = locals,
        };
    }
};

/// Gives the functions the new places of what they name.
const Rename = struct {
    moves: *const Moves,
    functions: []ssa.Function,
    made: *ssa.jobs.Made(A.Error),

    fn function(n: *const Rename, lane: usize, i: usize) void {
        n.instructions(n.made.allocator(lane), &n.functions[i]) catch |err| n.made.failures.put(lane, i, err);
    }

    fn instructions(n: *const Rename, a: A, f: *ssa.Function) A.Error!void {
        const names = for (f.insts.items(.op)) |op| {
            if (named(op) != null) break true;
        } else false;
        if (!names) return;
        f.insts = try f.insts.clone(a);
        for (f.insts.items(.op), f.insts.items(.lhs)) |op, *lhs| {
            if (named(op)) |what| {
                lhs.* = n.moves.of(what, lhs.*);
            }
        }
    }
};

const testing = std.testing;

/// What a test's function does before it returns its number.
const Step = union(enum) {
    call: u32,
    address: u32,
    constant: u32,
    global: u32,
    import: u32,
    thread: u32,
};

fn testFunction(a: A, m: *Module, number: u64, steps: []const Step) !void {
    var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    for (steps) |s| switch (s) {
        .call => |id| _ = try b.call(id, .u64, &.{}),
        .address => |id| _ = try b.fnPtr(id),
        .constant => |at| _ = try b.strPtr(at, 1),
        .global => |at| _ = try b.globalAddr(at),
        .import => |sym| _ = try b.externAddr(sym),
        .thread => |n| _ = try b.threadAddr(n),
    };
    try b.ret(try b.constU64(number));
    _ = try m.addFunction(a, try b.finish());
}

fn testPiece(a: A, m: *Module, global: bool, bytes: []const u8, alignment: u32) !u32 {
    const at = if (global) try m.addGlobal(a, bytes, alignment) else try m.addAlignedRodata(a, bytes, alignment);
    try m.pieces.append(a, .{ .at = at, .len = @intCast(bytes.len), .alignment = alignment, .global = global });
    return at;
}

fn testTable(a: A, m: *Module, callees: []const u32) !u32 {
    const at = try m.addVtable(a, &@as([8]u8, @splat(0)), callees);
    try m.pieces.append(a, .{ .at = at, .len = @intCast(m.rodata.items.len - at), .alignment = 8, .global = false });
    return at;
}

/// The operand of the first `op` in function `id`.
fn testPlace(m: *const Module, id: usize, op: ssa.Op) u32 {
    const f = &m.functions.items[id];
    return f.insts.items(.lhs)[mem.findScalar(ssa.Op, f.insts.items(.op), op).?];
}

test "reach: functions stay that calls, addresses, tables, data, imports and threads name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const idle = try testTable(a, &m, &.{9});
    const read = try testTable(a, &m, &.{ 4, 5 });
    const linked = try testTable(a, &m, &.{6});
    const lost = try testPiece(a, &m, true, &@as([8]u8, @splat(0)), 8);
    const held = try testPiece(a, &m, true, &@as([16]u8, @splat(0)), 8);
    const sym = try m.internExternSym(a, "own");
    try m.definitions.append(a, .{ .sym = sym, .at = .{ .code = .{ .function = 7, .offset = 0 } } });
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
        },
    );
    try m.addDataPointer(a, .{ .at = lost, .target = .{ .rodata = idle }, .tables = .{ .offset = idle, .len = 12 } });
    try m.addDataPointer(a, .{
        .at = held,
        .target = .{ .rodata = linked },
        .tables = .{ .offset = linked, .len = 12 },
    });
    for ([_]u32{ 10, 8 }, m.threads.offsets) |id, offset| {
        try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    }
    try testFunction(a, &m, 0, &.{ .{ .call = 1 }, .{ .address = 3 } });
    try testFunction(a, &m, 1, &.{ .{ .constant = read + 8 }, .{ .global = held } });
    try testFunction(a, &m, 2, &.{.{ .call = 2 }});
    try testFunction(a, &m, 3, &.{ .{ .import = sym }, .{ .thread = 1 } });
    for (4..11) |i| try testFunction(a, &m, i, &.{});

    try run(a, .{}, &m, .functions);
    for (m.functions.items) |*f| try testing.expect(!f.absent());
    m.entries = &.{0};
    try run(a, .{}, &m, .functions);
    for (m.functions.items, 0..) |*f, i| try testing.expectEqual(i == 2 or i > 8, f.absent());
    try testing.expectEqual(3, m.vtable_entries.items.len);
    try testing.expectEqual(2, m.data_pointers.items.len);
    try testing.expectEqual(lost, m.pieces.items[3].at);
}

test "reach: data that stays closes up, keeps its alignment and is named by its new place" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    _ = try testPiece(a, &m, false, "gone", 1);
    const x = try testPiece(a, &m, false, "abc", 1);
    // An address behind the end of one constant is the start of the next.
    const y = try testPiece(a, &m, false, "defg", 1);
    _ = try testPiece(a, &m, false, &@as([40]u8, @splat(1)), 16);
    const wide = try testPiece(a, &m, false, "0123456789abcdef", 16);
    const table = try testTable(a, &m, &.{1});
    _ = try testPiece(a, &m, true, &@as([4096]u8, @splat(2)), 4096);
    const first = try testPiece(a, &m, true, &@as([8]u8, @splat(3)), 8);
    const slot = try testPiece(a, &m, true, &@as([8]u8, @splat(0)), 64);
    for ([_][]const u8{ "unused", "used" }) |name| _ = try m.internExternSym(a, name);
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &@as([8]u8, @splat(4)), .alignment = 8 },
            .{ .bytes = &@as([4]u8, @splat(0)), .alignment = 4 },
            .{ .bytes = &@as([8]u8, @splat(5)), .alignment = 8 },
        },
    );
    // Behind the end of what it points at.
    try m.addDataPointer(a, .{ .at = slot, .target = .{ .global = first + 8 }, .object = first });
    try testFunction(
        a,
        &m,
        0,
        &.{
            .{ .constant = x }, .{ .constant = wide }, .{ .global = slot }, .{ .import = 1 },
            .{ .thread = 2 },   .{ .address = 2 },
        },
    );
    try testFunction(a, &m, 1, &.{});
    try testFunction(a, &m, 2, &.{ .{ .constant = y }, .{ .constant = table } });
    m.entries = &.{0};
    const input = m;
    m.functions = try m.functions.clone(a);
    try run(a, .{}, &m, .all);
    try ssa.validateModule(a, &m);
    // The kept product still reads the columns that this view borrowed.
    try testing.expectEqual(x, testPlace(&input, 0, .str_ptr));
    try testing.expectEqual(slot, testPlace(&input, 0, .global_addr));

    const near = testPlace(&m, 0, .str_ptr);
    try testing.expectEqualStrings("abcdefg", m.rodata.items[near..][0..7]);
    try testing.expectEqual(near + 3, testPlace(&m, 2, .str_ptr));
    try testing.expect(mem.find(u8, m.rodata.items, "gone") == null);
    const at = m.vtable_entries.items[0].rodata_offset - 8;
    try testing.expectEqual(0, at % 8);
    try testing.expectEqual(16 + 16 + 12, m.rodata.items.len);
    try testing.expectEqual(1, m.data_pointers.items.len);
    const p = m.data_pointers.items[0];
    try testing.expectEqual(testPlace(&m, 0, .global_addr), p.at);
    try testing.expectEqual(0, p.at % 64);
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(3)), m.globals.items[p.object..][0..8]);
    try testing.expectEqual(p.object + 8, p.target.global);
    try testing.expectEqual(1, m.extern_syms.items.len);
    try testing.expectEqualStrings("used", m.extern_syms.items[testPlace(&m, 0, .extern_addr)]);
    try testing.expectEqual(1, m.threads.offsets.len);
    try testing.expectEqual(0, testPlace(&m, 0, .thread_addr));
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(5)), m.globals.items[m.threads.at..]);
}

test "reach: a thread-local that only C names stays with its number and its first addresses" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const zeros: [8]u8 = @splat(0);
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &zeros, .alignment = 8, .linked = true },
            .{ .bytes = &zeros, .alignment = 8, .linked = true },
        },
    );
    for ([_]u32{ 3, 2 }, m.threads.offsets) |id, offset| {
        try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    }
    try testFunction(a, &m, 0, &.{.{ .call = 1 }});
    var refs = [_]ssa.Machine.Ref{.{ .at = 0, .kind = .{ .thread = .{ .number = 1, .offset = 0 } } }};
    const code: ssa.Machine = .{ .code = &@as([4]u8, @splat(0)), .refs = &refs, .frame = 0 };
    _ = try m.addFunction(a, .{ .name = "assembly", .machine = &code });
    for (2..4) |i| try testFunction(a, &m, @intCast(i), &.{});
    m.entries = &.{0};
    try run(a, .{}, &m, .all);
    try testing.expectEqual(2, m.threads.offsets.len);
    try testing.expectEqual(1, refs[0].kind.thread.number);
    try testing.expectEqual(1, m.data_pointers.items.len);
    try testing.expectEqual(2, m.data_pointers.items[0].target.function);
    try testing.expect(!m.functions.items[2].absent() and m.functions.items[3].absent());
}

test "reach: a thread-local keeps its addresses when the globals in front of it go" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]u32{ 8, 64 }) |len| {
        var m: Module = .{};
        _ = try testPiece(a, &m, true, try a.dupe(u8, @as([64]u8, @splat(1))[0..len]), 8);
        const zeros: [8]u8 = @splat(0);
        try m.placeThreads(
            a,
            &.{
                .{ .bytes = &zeros, .alignment = 8, .linked = true },
                .{ .bytes = &zeros, .alignment = 8, .linked = true },
            },
        );
        for ([_]u32{ 1, 2 }, m.threads.offsets) |id, offset| {
            try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
        }
        try testFunction(a, &m, 0, &.{.{ .thread = 0 }});
        for (1..3) |i| try testFunction(a, &m, @intCast(i), &.{});
        m.entries = &.{0};
        try run(a, .{}, &m, .all);
        try testing.expectEqual(1, m.threads.offsets.len);
        try testing.expectEqual(1, m.data_pointers.items.len);
        try testing.expectEqual(1, m.data_pointers.items[0].target.function);
        try testing.expectEqual(m.threads.at, m.data_pointers.items[0].at);
    }
}

test "reach: used data, C and named sections keep every place" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    _ = try testPiece(a, &m, false, "gone", 4);
    const used = try testPiece(a, &m, true, "used", 4);
    m.pieces.items[1].kept = true;
    const text = try testPiece(a, &m, false, "text", 4);
    try testFunction(a, &m, 0, &.{ .{ .constant = text }, .{ .call = 1 } });
    var refs = [_]ssa.Machine.Ref{.{ .at = 0, .kind = .{ .global = used } }};
    const code: ssa.Machine = .{ .code = &@as([4]u8, @splat(0)), .refs = &refs, .frame = 0 };
    _ = try m.addFunction(a, .{ .name = "assembly", .machine = &code });
    m.entries = &.{0};
    var plain = m;
    plain.functions = try m.functions.clone(a);
    plain.functions.items[1].machine = null;
    try run(a, .{}, &m, .all);
    try testing.expectEqual(text, testPlace(&m, 0, .str_ptr));
    try testing.expectEqual(used, refs[0].kind.global);
    try run(a, .{}, &plain, .all);
    try testing.expectEqual(0, testPlace(&plain, 0, .str_ptr));
    try testing.expectEqualStrings("used", plain.globals.items[plain.pieces.items[1].at..][0..4]);
}

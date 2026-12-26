//! Gives the parts of a program the numbers and places that a walk of the whole program gives them, where they were
//! made in another order, or where nobody asks for some of them any more.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const requests = @import("../code/requests.zig");
const A = std.mem.Allocator;
const Notes = requests.Notes;
const Kind = requests.Kind;
const Piece = ssa.Module.Piece;
const Area = ssa.numbers.Area;

pub const gone = Notes.none;

fn areaOf(
    a: A,
    all: []const Piece,
    own: []const Notes.Piece,
    places: []const u32,
    first: u32,
    global: bool,
) A.Error!Area {
    var runs: std.ArrayList(Area.Run) = .empty;
    try runs.append(a, .{ .from = 0, .end = first, .to = 0 });
    for (all, own, places) |x, said, to| {
        if (x.global != global or !said.own) continue;
        const last = &runs.items[runs.items.len - 1];
        if (if (to == gone) last.to == gone else last.to != gone and to -% x.at == last.to -% last.from) {
            last.end = x.at + x.len;
        } else {
            try runs.append(a, .{ .from = x.at, .end = x.at + x.len, .to = to });
        }
    }
    return .{ .runs = runs.items };
}

/// For the target of `p`, which can be the end of what it belongs to.
fn address(x: Area, at: *u32, p: ssa.DataPointer, object: *u32) error{Gone}!void {
    if (p.object == ssa.NONE) {
        // One that has tables is in the first of them.
        at.* = (if (p.tables.len != 0) x.within(at.*) else x.any(at.*)) orelse return error.Gone;
        return;
    }
    object.* = x.within(p.object) orelse return error.Gone;
    at.* = object.* + (at.* - p.object);
}

/// By old number, the new one, or `gone`.
pub const Map = struct {
    numbers: ssa.Numbers,
    pieces: []const u32,
    wanted: []const u32,
    /// By old number of a piece.
    places: []const u32,
    /// By new number of a function, the one that asked first, or its own.
    askers: []const u32,
    /// Of the segments, without the thread-locals.
    ends: [2]u32,
    /// What the segments begin with, which stays.
    first: [2]u32,

    /// Null where the notes make no sense.
    pub fn of(a: A, scratch: A, notes: *const Notes, all: []const Piece) A.Error!?Map {
        var r: requests.Replay = try .init(scratch, notes, all);
        if (!try r.run()) return null;
        const askers = r.askers[0..r.order[@backingInt(Kind.function)].items.len];
        return .{
            .numbers = .{
                .functions = try a.dupe(u32, r.numbers[@backingInt(Kind.function)]),
                .symbols = try a.dupe(u32, r.numbers[@backingInt(Kind.symbol)]),
                .threads = try a.dupe(u32, r.numbers[@backingInt(Kind.thread)]),
                .rodata = try areaOf(a, all, notes.pieces, r.places, notes.first[0], false),
                .globals = try areaOf(a, all, notes.pieces, r.places, notes.first[1], true),
            },
            .pieces = try a.dupe(u32, r.numbers[@backingInt(Kind.piece)]),
            .wanted = try a.dupe(u32, r.numbers[@backingInt(Kind.wanted)]),
            .places = try a.dupe(u32, r.places),
            .askers = try a.dupe(u32, askers),
            .ends = r.ends,
            .first = notes.first,
        };
    }

    /// The old numbers of those that are there, in the new order.
    pub fn order(a: A, numbers: []const u32) A.Error![]const u32 {
        var n: usize = 0;
        for (numbers) |x| n += @intFromBool(x != gone);
        const out = try a.alloc(u32, n);
        for (numbers, 0..) |x, i| {
            if (x != gone) {
                out[x] = @intCast(i);
            }
        }
        return out;
    }

    /// The thread-locals of compiled C come after those that have a number in the notes.
    fn thread(m: *const Map, n: u32) ?u32 {
        if (n < m.numbers.threads.len) return known(m.numbers.threads[n]);
        var there: u32 = 0;
        for (m.numbers.threads) |x| there += @intFromBool(x != gone);
        return there + (n - @as(u32, @intCast(m.numbers.threads.len)));
    }

    fn known(n: u32) ?u32 {
        return if (n == gone) null else n;
    }

    /// The new number of what instruction `op` names, or null for one that names nothing of a program.
    pub fn number(m: *const Map, op: ssa.Op, n: u32) error{Gone}!u32 {
        return switch (op) {
            .call, .fn_ptr => known(m.numbers.functions[n]),
            .str_ptr => m.numbers.rodata.within(n),
            .global_addr => m.numbers.globals.within(n),
            .extern_addr => known(m.numbers.symbols[n]),
            .thread_addr => m.thread(n),
            else => unreachable,
        } orelse error.Gone;
    }

    /// Gives the operands of `f`, which has its columns to itself, their new numbers. For machine code see `machine`.
    pub fn body(m: *const Map, f: *const ssa.Function) error{Gone}!void {
        const ops = f.insts.items(.op);
        const lhs = f.insts.items(.lhs);
        const aux = f.insts.items(.aux);
        const V = @Vector(16, u8);
        var i: usize = 0;
        while (i < ops.len) {
            if (i + 16 <= ops.len) {
                const v: V = @bitCast(ops[i..][0..16].*);
                var hit: @Vector(16, bool) = @splat(false);
                inline for (naming) |op| hit = hit | (v == @as(V, @splat(@backingInt(op))));
                if (!@reduce(.Or, hit)) {
                    i += 16;
                    continue;
                }
            }
            for (i..@min(i + 16, ops.len)) |j| switch (ops[j]) {
                inline naming[0], naming[1], naming[2], naming[3], naming[4], naming[5] => |op| {
                    const at = if (op == .call or op == .fn_ptr) &aux[j] else &lhs[j];
                    const to = try m.number(op, at.*);
                    // A page of a file that nothing is written to stays the system's.
                    if (to != at.*) at.* = to;
                },
                else => {},
            };
            i += 16;
        }
    }

    /// What names a part of a program: the first two in `aux`, the others in `lhs`.
    const naming = [_]ssa.Op{ .call, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr };

    pub fn machine(m: *const Map, a: A, x: *const ssa.Machine) (A.Error || error{Gone})!*const ssa.Machine {
        if (x.refs.len == 0 and x.fields.len == 0) return x;
        const out = try a.create(ssa.Machine);
        out.* = x.*;
        out.refs = try a.dupe(ssa.Machine.Ref, x.refs);
        for (out.refs) |*r| switch (r.kind) {
            .call, .function => |*n| n.* = known(m.numbers.functions[n.*]) orelse return error.Gone,
            .rodata => |*at| at.* = m.numbers.rodata.any(at.*) orelse return error.Gone,
            .global => |*at| at.* = m.numbers.globals.any(at.*) orelse return error.Gone,
            .external => |*n| n.* = known(m.numbers.symbols[n.*]) orelse return error.Gone,
            .thread => |*t| t.number = m.thread(t.number) orelse return error.Gone,
        };
        const fields = try a.dupe(ssa.Machine.Field, x.fields);
        for (fields) |*f| {
            if (f.data) f.at = m.numbers.globals.within(f.at) orelse return error.Gone;
            switch (f.target) {
                .code, .absolute, .tls_index => {},
                .global => |*at| at.* = m.numbers.globals.any(at.*) orelse return error.Gone,
                .symbol => |*n| n.* = known(m.numbers.symbols[n.*]) orelse return error.Gone,
                .thread => |*t| t.number = m.thread(t.number) orelse return error.Gone,
            }
        }
        out.fields = fields;
        return out;
    }

    /// Fills `out` with what `from` has, but for the functions. `threads_end` is where the thread-locals of `from` end,
    /// after which it can have more data.
    pub fn data(
        m: *const Map,
        a: A,
        scratch: A,
        from: anytype,
        own: []const Notes.Piece,
        threads_end: u32,
        out: *ssa.Module,
    ) !void {
        out.word = from.word;
        out.sections = try from.sections.clone(a);
        const pieces = try order(scratch, m.pieces);
        try out.pieces.resize(a, pieces.len);
        for ([_]*std.ArrayListUnmanaged(u8){
            &out.rodata,
            &out.globals,
        }, [_][]const u8{ from.rodata.items, from.globals.items }, m.ends, m.first) |to, old, end, first| {
            try to.resize(a, end);
            // The bytes that no piece has are zeros.
            @memset(to.items[first..], 0);
            @memcpy(to.items[0..first], old[0..first]);
        }
        for (pieces, out.pieces.items) |i, *to| {
            to.* = from.pieces.items[i];
            to.at = m.places[i];
            if (!own[i].own) continue;
            const x = &from.pieces.items[i];
            const old, const new = if (x.global)
                .{ from.globals.items, out.globals.items }
            else
                .{ from.rodata.items, out.rodata.items };
            @memcpy(new[to.at..][0..x.len], old[x.at..][0..x.len]);
        }
        const alignments = Notes.alignments(out.pieces.items, out.sections.items, .{});
        out.rodata_alignment, out.globals_alignment = alignments;
        const symbols = try order(scratch, m.numbers.symbols);
        try out.extern_syms.ensureTotalCapacity(a, symbols.len);
        for (symbols) |i| _ = try out.internExternSym(a, from.extern_syms.items[i]);
        try m.threadsOf(a, scratch, from, threads_end, out);

        try out.vtable_entries.ensureTotalCapacity(a, from.vtable_entries.items.len);
        for (from.vtable_entries.items) |x| out.vtable_entries.appendAssumeCapacity(.{
            .rodata_offset = m.numbers.rodata.within(x.rodata_offset) orelse continue,
            .callee = known(m.numbers.functions[x.callee]) orelse return error.Gone,
        });
        sort(out.vtable_entries.items, "rodata_offset");
        try out.fixed.ensureTotalCapacity(a, from.fixed.items.len);
        for (from.fixed.items) |x| {
            out.fixed.appendAssumeCapacity(.{ .at = m.numbers.globals.within(x.at) orelse continue, .len = x.len });
        }
        sort(out.fixed.items, "at");
        try m.pointers(a, scratch, from, threads_end, out);
        try out.definitions.ensureTotalCapacity(a, from.definitions.items.len);
        for (from.definitions.items) |x| {
            out.definitions.appendAssumeCapacity(.{
                .sym = known(m.numbers.symbols[x.sym]) orelse return error.Gone,
                .at = switch (x.at) {
                    .code => |c| .{ .code = .{
                        .function = known(m.numbers.functions[c.function]) orelse return error.Gone,
                        .offset = c.offset,
                    } },
                    .global => |at| .{ .global = m.numbers.globals.any(at) orelse return error.Gone },
                },
            });
        }
        // One that no landing pad asks for any more would not be there.
        out.personality = if (from.personality) |n| known(m.numbers.functions[n]) else null;
    }

    /// Lays the thread-locals out again.
    fn threadsOf(m: *const Map, a: A, scratch: A, from: anytype, end: u32, out: *ssa.Module) !void {
        const block = from.threads;
        if (block.offsets.len == 0) return;
        const images = try scratch.alloc(ssa.ThreadImage, block.offsets.len);
        var n: usize = 0;
        for (block.offsets, block.shapes, 0..) |offset, shape, i| {
            const at = m.thread(@intCast(i)) orelse continue;
            n += 1;
            // One of zeros has none, and where they would be there can be data that this build added.
            const there = shape.len != 0 and block.at + offset + shape.len <= end;
            const bytes = if (there)
                from.globals.items[block.at + offset ..][0..shape.len]
            else blk: {
                const zeros = try scratch.alloc(u8, shape.len);
                @memset(zeros, 0);
                break :blk zeros;
            };
            const first = std.sort.partitionPoint(ssa.DataPointer, from.data_pointers.items, block.at + offset, below);
            const linked = there and first != from.data_pointers.items.len and
                from.data_pointers.items[first].at < block.at + offset + shape.len;
            images[at] = .{ .bytes = bytes, .alignment = shape.alignment, .linked = linked };
        }
        return out.placeThreads(a, images[0..n]);
    }

    fn below(at: u32, x: ssa.DataPointer) bool {
        return x.at < at;
    }

    fn pointers(m: *const Map, a: A, scratch: A, from: anytype, threads_end: u32, out: *ssa.Module) !void {
        const block = from.threads;
        const by_place = try scratch.alloc(u32, block.offsets.len);
        for (by_place, 0..) |*to, i| to.* = @intCast(i);
        std.mem.sortUnstable(u32, by_place, block.offsets, struct {
            fn before(offsets: []const u32, x: u32, y: u32) bool {
                return offsets[x] < offsets[y];
            }
        }.before);
        try out.data_pointers.ensureTotalCapacity(a, from.data_pointers.items.len);
        for (from.data_pointers.items) |x| {
            var to = x;
            if (block.offsets.len != 0 and x.at >= block.at and x.at < threads_end) {
                const at = std.sort.partitionPoint(u32, by_place, .{ block.offsets, x.at - block.at }, struct {
                    fn before(c: struct { []const u32, u32 }, i: u32) bool {
                        return c[0][i] <= c[1];
                    }
                }.before) - 1;
                const old = by_place[at];
                to.at = out.threads.at + out.threads.offsets[
                    m.thread(old) orelse
                        continue
                ] + (x.at - block.at - block.offsets[old]);
            } else to.at = m.numbers.globals.within(x.at) orelse continue;
            switch (to.target) {
                .function => |*n| n.* = known(m.numbers.functions[n.*]) orelse return error.Gone,
                .external => |*e| e.sym = known(m.numbers.symbols[e.sym]) orelse return error.Gone,
                .rodata => |*at| try address(m.numbers.rodata, at, x, &to.object),
                .global => |*at| try address(m.numbers.globals, at, x, &to.object),
            }
            if (x.tables.len != 0) to.tables.offset = m.numbers.rodata.within(x.tables.offset) orelse return error.Gone;
            out.data_pointers.appendAssumeCapacity(to);
        }
        sort(out.data_pointers.items, "at");
    }

    fn sort(list: anytype, comptime by: []const u8) void {
        const X = @typeInfo(@TypeOf(list)).pointer.child;
        const less = struct {
            fn less(_: void, x: X, y: X) bool {
                return @field(x, by) < @field(y, by);
            }
        }.less;
        if (!std.sort.isSorted(X, list, {}, less)) std.mem.sortUnstable(X, list, {}, less);
    }
};

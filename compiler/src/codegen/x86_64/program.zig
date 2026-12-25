//! The code of a program in flat lists: what the linker places, and what the next build of the same program starts
//! from. Functions with the same body share their code, and each has its own list of callees. All references are
//! lasting numbers and places (see `ssa.numbers`), so nothing here depends on where the front end or the linker puts
//! anything.
const std = @import("std");
const ssa = @import("../../ir/ssa/mod.zig");
const common = @import("../common.zig");
const general = @import("../../fast/general.zig").general;
const opt = @import("../../ir/opt.zig");
const Team = @import("../../fast/team.zig").Team;
const Frame = @import("../unwind_tables.zig").Frame;
const Landing = common.Landing;
const Callees = common.Callees;
const Both = ssa.numbers.Both;
const gone = ssa.Numbers.gone;
const Bodies = @import("../bodies.zig").Bodies;
const recipes = @import("recipes.zig");
const module = @import("module.zig");
const FunctionCode = module.FunctionCode;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const math = std.math;

pub const none = math.maxInt(u32);

pub const Ref = packed struct(u64) {
    /// Of the first byte that the linker fills, in the code. Zero among `Group.names`.
    at: u29 = 0,
    kind: Kind,
    /// Of a call, the place among the callees of the function. Else a place or a number.
    value: u32,

    pub const Kind = enum(u3) { call, function, constant, global, thread, import };

    /// Its value in the module of this build. Null if that has no such thing.
    pub fn now(r: Ref, numbers: ?*const Both) ?u32 {
        const x = numbers orelse return r.value;
        return other(x.now, r.kind, r.value);
    }

    fn lasting(r: Ref, numbers: ?*const Both) Ref {
        const x = numbers orelse return r;
        var out = r;
        out.value = other(&x.lasting, r.kind, r.value).?;
        return out;
    }

    fn other(x: *const ssa.Numbers, kind: Kind, value: u32) ?u32 {
        const list = switch (kind) {
            .call => return value,
            .constant => return x.rodata.within(value),
            .global => return x.globals.within(value),
            .function => x.functions,
            .thread => x.threads,
            .import => x.symbols,
        };
        return if (value >= list.len or list[value] == gone) null else list[value];
    }
};

pub const Range = extern struct { from: u32 = 0, to: u32 = 0 };
/// Functions with the same code.
pub const Group = extern struct {
    code: Range = .{},
    refs: Range = .{},
    /// What the instructions name besides callees. The code can need less.
    names: Range = .{},
    landings: Range = .{},
    frame: u32 = 0,
    /// Among the frames, or `none`.
    unwinding: u32 = none,
    /// Whether this is compiled C, which is made in every build: its references are those of the module.
    machine: u32 = 0,
};

/// A list that starts with one of a file. No range has a part of both.
pub fn Table(comptime T: type) type {
    return struct {
        const Self = @This();
        base: []const T = &.{},
        own: ArrayList(T) = .empty,

        pub fn len(t: *const Self) usize {
            return t.base.len + t.own.items.len;
        }

        pub fn from(t: *const Self, i: u32) []const T {
            return if (i < t.base.len) t.base[i..] else t.own.items[i - t.base.len ..];
        }

        pub fn of(t: *const Self, r: Range) []const T {
            return if (r.from == r.to) &.{} else t.from(r.from)[0 .. r.to - r.from];
        }

        pub fn add(t: *Self, a: A, items: []const T) Error!Range {
            const start = try number(t.len());
            const end = try number(t.len() + items.len);
            try t.own.appendSlice(a, items);
            return .{ .from = start, .to = end };
        }
    };
}

pub const Error = error{ OutOfMemory, BranchOutOfRange };

fn number(n: usize) Error!u32 {
    return if (n < none) @intCast(n) else error.BranchOutOfRange;
}

/// What says that a function is the one that an earlier build had, and what its callers have from it.
pub const Known = extern struct {
    /// Of `pack.Bodies`.
    row: u32 = none,
    /// They are set after the instructions are made, so the row does not have them.
    attrs: [2]u32 = @splat(0),
    heap: u16 = 0,
    /// See `opt.offers`.
    offers: bool = false,
    _: u8 = 0,

    pub fn of(f: *const ssa.Function, row: u32) Known {
        return .{ .row = row, .attrs = attributes(f), .heap = heapOf(f), .offers = opt.offers(f) };
    }

    /// Whether `f` is still the same, with all that a build reads of it.
    pub fn same(old: Known, f: *const ssa.Function, row: u32) bool {
        return row != none and old.row == row and std.meta.eql(old.attrs, attributes(f)) and old.heap == heapOf(f);
    }

    fn attributes(f: *const ssa.Function) [2]u32 {
        return @bitCast(@as(u64, @bitCast(f.attrs)));
    }

    fn heapOf(f: *const ssa.Function) u16 {
        return switch (f.system_heap) {
            .unknown => 0,
            .allocate => 1,
            .release => 2,
        };
    }
};

pub const Program = struct {
    /// Null if the module has the lasting numbers.
    numbers: ?*const Both = null,
    /// By lasting number of a function, its group, or `none` if it has no code here.
    group: []u32,
    /// The same way, where `called` has how many functions its body took in, those, how many it calls, and those. `none`
    /// if it has no code here.
    calls: []u32,
    called: Table(u32) = .{},
    groups: Table(Group) = .{},
    code: Table(u8) = .{},
    refs: Table(Ref) = .{},
    names: Table(Ref) = .{},
    landings: Table(Landing) = .{},
    frames: Table(Frame) = .{},

    pub const Lists = struct {
        /// Whose bodies were read to replace a call, but for those that it calls too.
        inlined: []const u32,
        /// In the order of `common.Callees`.
        callees: []const u32,
    };

    /// The lasting number of function `i` of the module.
    pub fn at(p: *const Program, i: usize) u32 {
        const x = p.numbers orelse return @intCast(i);
        std.debug.assert(x.lasting.functions[i] != gone);
        return x.lasting.functions[i];
    }

    pub fn lists(p: *const Program, i: usize) ?Lists {
        if (p.calls[i] == none) return null;
        const all = p.called.from(p.calls[i]);
        return .{ .inlined = all[1..][0..all[0]], .callees = all[all[0] + 2 ..][0..all[all[0] + 1]] };
    }

    pub fn groupOf(p: *const Program, i: usize) ?*const Group {
        return if (p.group[i] == none) null else &p.groups.from(p.group[i])[0];
    }

    /// The code of a build that made all. `m` has the functions as they were compiled, but not compiled C.
    /// `original` is only there if the program is to be kept.
    pub fn of(
        a: A,
        team: Team,
        m: *const ssa.Module,
        original: ?Original,
        bodies: Bodies,
        results: []const FunctionCode,
        numbers: ?*const Both,
    ) Error!Program {
        const count = m.functions.items.len;
        const all = if (numbers) |x| x.now.functions.len else count;
        var p: Program = .{ .numbers = numbers, .group = try a.alloc(u32, all), .calls = try a.alloc(u32, all) };
        if (all != count) for ([_][]u32{ p.group, p.calls }) |list| @memset(list, none);
        const groups = try p.groups.own.addManyAsSlice(a, results.len);
        try p.lay(a, m, bodies, results, groups);
        const copy: Copy = .{
            .groups = groups,
            .results = results,
            .code = p.code.own.items,
            .refs = p.refs.own.items,
            .landings = p.landings.own.items,
            .numbers = numbers,
        };
        team.each(groups.len, &copy, Copy.group);

        const work: Work = .{ .p = &p, .groups = groups, .m = m, .original = original, .bodies = bodies };
        if (original != null) {
            var names: Gather(Ref) = try .init(a, team, groups.len);
            defer names.deinit();
            try names.run(&work, Work.names);
            try names.join(a, &p.names.own);
            for (groups, 0..) |*g, i| {
                g.names = .{
                    .from = try number(names.start(i) + g.names.from),
                    .to = try number(names.start(i) + g.names.to),
                };
            }
        }
        var called: Gather(u32) = try .init(a, team, count);
        defer called.deinit();
        try called.run(&work, Work.called);
        try called.join(a, &p.called.own);
        for (0..count) |i| {
            const to = &p.calls[p.at(i)];
            if (to.* != none) to.* = try number(called.start(i) + to.*);
        }
        return p;
    }

    /// The code of `old`, which stays there, for the functions of another module. `from` is by function: one of `old`
    /// with the same code, or `none`. Then `named` says what the code names here, in the order of the one there. Null if
    /// the two do not belong together.
    pub fn adopt(
        a: A,
        team: Team,
        old: *const Program,
        original: Original,
        numbers: ?*const Both,
        from: []const u32,
        named: []const recipes.Named,
    ) Error!?Program {
        const all = if (numbers) |x| x.now.functions.len else from.len;
        var p: Program = .{
            .numbers = numbers,
            .group = try a.alloc(u32, all),
            .calls = try a.alloc(u32, all),
            .code = .{ .base = old.code.base },
            .landings = .{ .base = old.landings.base },
            .frames = .{ .base = old.frames.base },
        };
        for ([_][]u32{ p.group, p.calls }) |list| @memset(list, none);
        // Functions that share their code there can name different things here.
        const Same = struct { group: u32, names: u64 };
        var groups: std.AutoHashMapUnmanaged(Same, u32) = .empty;
        defer groups.deinit(general);
        var first: ArrayList(u32) = .empty;
        defer first.deinit(general);
        for (from, named, 0..) |j, x, i| {
            if (j == none or old.group[j] == none) continue;
            const names: []const Ref = x.all[x.callees..];
            const slot = try groups.getOrPut(general, .{
                .group = old.group[j],
                .names = std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(names)),
            });
            const shared = slot.found_existing and shared: {
                const other = named[first.items[slot.value_ptr.*]];
                break :shared std.mem.eql(u64, @ptrCast(names), @ptrCast(other.all[other.callees..]));
            };
            if (!shared) {
                slot.value_ptr.* = @intCast(first.items.len);
                try first.append(general, @intCast(i));
            }
            p.group[p.at(i)] = slot.value_ptr.*;
        }
        const own = try p.groups.own.addManyAsSlice(a, first.items.len);
        var work: Adopt = .{
            .p = &p,
            .old = old,
            .original = original,
            .from = from,
            .named = named,
            .first = first.items,
            .groups = own,
        };
        inline for (.{ "names", "refs" }) |name| {
            var list: Gather(Ref) = try .init(a, team, own.len);
            defer list.deinit();
            try list.run(&work, @field(Adopt, name));
            try list.join(a, &@field(p, name).own);
            for (own, 0..) |*g, i| {
                const range = &@field(g, name);
                range.* = .{ .from = try number(list.start(i) + range.from), .to = try number(list.start(i) + range.to) };
            }
        }
        if (work.strange.load(.monotonic)) return null;
        var called: Gather(u32) = try .init(a, team, from.len);
        defer called.deinit();
        try called.run(&work, Adopt.called);
        try called.join(a, &p.called.own);
        for (0..from.len) |i| {
            const to = &p.calls[p.at(i)];
            if (to.* != none) to.* = try number(called.start(i) + to.*);
        }
        return p;
    }

    /// The same program in lists of its own that have nothing else.
    pub fn alone(p: *const Program, a: A, team: Team) Error!Program {
        var out: Program = .{ .numbers = p.numbers, .group = try a.dupe(u32, p.group), .calls = try a.dupe(u32, p.calls) };
        const groups = try a.alloc(u32, p.groups.len());
        const frames = try a.alloc(u32, p.frames.len());
        for ([_][]u32{ groups, frames }) |list| @memset(list, none);
        var from: ArrayList(u32) = .empty;
        var lens: struct { code: usize = 0, refs: usize = 0, names: usize = 0, landings: usize = 0 } = .{};
        for (out.group, out.calls) |*group, calls| {
            if (calls == none) group.* = none;
            if (group.* == none) continue;
            const slot = &groups[group.*];
            if (slot.* == none) {
                slot.* = @intCast(from.items.len);
                try from.append(a, group.*);
                var g = p.groups.from(group.*)[0];
                inline for (comptime std.meta.fieldNames(@TypeOf(lens))) |name| {
                    const range = &@field(g, name);
                    const at_ = &@field(lens, name);
                    const start = try number(at_.*);
                    at_.* += range.to - range.from;
                    range.* = .{ .from = start, .to = try number(at_.*) };
                }
                if (g.unwinding != none) {
                    const frame = &frames[g.unwinding];
                    if (frame.* == none) {
                        frame.* = @intCast(out.frames.own.items.len);
                        try out.frames.own.append(a, p.frames.from(g.unwinding)[0]);
                    }
                    g.unwinding = frame.*;
                }
                try out.groups.own.append(a, g);
            }
            group.* = slot.*;
        }
        inline for (comptime std.meta.fieldNames(@TypeOf(lens))) |name| {
            try @field(out, name).own.resize(a, @field(lens, name));
        }
        const Job = struct {
            p: *const Program,
            out: *const Program,
            from: []const u32,

            fn copy(job: *const @This(), _: usize, i: usize) void {
                const old = job.p.groups.from(job.from[i])[0];
                const new = job.out.groups.own.items[i];
                inline for (comptime std.meta.fieldNames(@TypeOf(lens))) |name| {
                    const range = @field(new, name);
                    @memcpy(
                        @field(job.out, name).own.items[range.from..range.to],
                        @field(job.p, name).of(@field(old, name)),
                    );
                }
            }
        };
        team.each(from.items.len, &Job{ .p = p, .out = &out, .from = from.items }, Job.copy);
        for (out.calls) |*calls| if (calls.* != none) {
            const list = p.called.from(calls.*);
            const inlined = list[0];
            calls.* = (try out.called.add(a, list[0 .. inlined + 2 + list[inlined + 1]])).from;
        };
        return out;
    }

    /// Where each group lies in the lists, and what is no list in it. Those of compiled C stay empty.
    fn lay(
        p: *Program,
        a: A,
        m: *const ssa.Module,
        bodies: Bodies,
        results: []const FunctionCode,
        groups: []Group,
    ) Error!void {
        // Few functions have a frame that no other has.
        var frames: std.AutoHashMapUnmanaged(u64, u32) = .empty;
        defer frames.deinit(a);
        var code: usize = 0;
        var refs: usize = 0;
        var landings: usize = 0;
        for (groups, results, bodies.first) |*g, *r, first| {
            g.* = .{};
            if (m.functions.items[first].machine != null) continue;
            if (r.bytes.items.len > math.maxInt(@FieldType(Ref, "at"))) return error.BranchOutOfRange;
            g.frame = r.frame catch unreachable;
            g.code.from = try number(code);
            g.refs.from = try number(refs);
            g.landings.from = try number(landings);
            code += r.bytes.items.len;
            refs += r.refs.items.len;
            landings += r.landings.items.len;
            g.code.to = try number(code);
            g.refs.to = try number(refs);
            g.landings.to = try number(landings);
            const f = &(r.unwinding orelse continue);
            var h: std.hash.Wyhash = .init(0);
            ssa.digest.add(&h, .{ f.base, f.size, f.saved[0..f.len] });
            const slot = try frames.getOrPut(a, h.final());
            g.unwinding = if (slot.found_existing) slot.value_ptr.* else none;
            if (g.unwinding != none and alike(f, &p.frames.own.items[g.unwinding])) continue;
            g.unwinding = @intCast(p.frames.own.items.len);
            slot.value_ptr.* = g.unwinding;
            try p.frames.own.append(a, f.*);
        }
        try p.code.own.resize(a, code);
        try p.refs.own.resize(a, refs);
        try p.landings.own.resize(a, landings);
    }

    fn alike(f: *const Frame, g: *const Frame) bool {
        if (f.base != g.base or f.size != g.size or f.len != g.len) return false;
        for (f.saved[0..f.len], g.saved[0..g.len]) |x, y| if (!std.meta.eql(x, y)) return false;
        return true;
    }

    /// Says what function `i` calls and names. Its code follows with `put`.
    pub fn tell(p: *Program, a: A, i: u32, f: *const ssa.Function, original: Original) Error!void {
        var lane: Lane = .{};
        defer lane.deinit();
        var called: ArrayList(u32) = .empty;
        defer called.deinit(general);
        try lane.lists(&called, f, original, p, i);
        p.calls[p.at(i)] = (try p.called.add(a, called.items)).from;
        var names: ArrayList(Ref) = .empty;
        defer names.deinit(general);
        try nameAll(&names, f, p.numbers);
        p.group[p.at(i)] = (try p.groups.add(a, &.{.{ .names = try p.names.add(a, names.items) }})).from;
    }

    /// Gives function `i` code of its own.
    pub fn put(p: *Program, a: A, i: usize, machine: bool, r: *const FunctionCode) Error!void {
        if (r.bytes.items.len > math.maxInt(@FieldType(Ref, "at"))) return error.BranchOutOfRange;
        const group = &p.group[p.at(i)];
        if (group.* == none) group.* = (try p.groups.add(a, &.{.{}})).from;
        const g = &p.groups.own.items[group.* - p.groups.base.len];
        g.machine = @intFromBool(machine);
        const refs = try a.alloc(Ref, r.refs.items.len);
        defer a.free(refs);
        for (refs, r.refs.items) |*to, from| {
            to.* = if (machine) reference(from, true) else reference(from, false).lasting(p.numbers);
        }
        g.code = try p.code.add(a, r.bytes.items);
        g.refs = try p.refs.add(a, refs);
        g.landings = try p.landings.add(a, r.landings.items);
        g.frame = r.frame catch unreachable;
        g.unwinding = if (r.unwinding) |f| (try p.frames.add(a, &.{f})).from else none;
    }

    /// The function with the lasting number `i` is not in the program any more.
    pub fn drop(p: *Program, i: usize) void {
        p.group[i] = none;
        p.calls[i] = none;
    }
};

/// The functions as they were before calls were replaced by bodies, and what is known of each by its lasting number.
pub const Original = struct { m: *const ssa.Module, known: []const Known };

fn reference(from: module.Relocation, machine: bool) Ref {
    const at: u29, const kind: Ref.Kind, const value: u32 = switch (from) {
        // Compiled C names its callees by their numbers.
        .call => |p| .{ @intCast(p.word_idx), if (machine) .function else .call, if (machine) p.callee else p.place },
        .function => |p| .{ @intCast(p.word_idx), .function, p.target_fn },
        .data => |p| .{ @intCast(p.word_idx), .constant, p.rodata_offset },
        .global => |p| switch (p.target) {
            .global => |at| .{ @intCast(p.word_idx), .global, at },
            .thread => |n| .{ @intCast(p.word_idx), .thread, n },
        },
        .external => |p| .{ @intCast(p.word_idx), .import, p.sym_id },
    };
    return .{ .at = at, .kind = kind, .value = value };
}

/// The constant, global, import or thread-local that an instruction names.
pub fn data(op: ssa.Op, lhs: u32) ?Ref {
    return .{ .value = lhs, .kind = switch (opt.reached.named(op) orelse return null) {
        .constant => .constant,
        .global => .global,
        .import => .import,
        .thread => .thread,
    } };
}

/// Adds all that the instructions name besides callees, most of it once.
pub fn nameAll(out: *ArrayList(Ref), f: *const ssa.Function, numbers: ?*const Both) A.Error!void {
    const from = out.items.len;
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.aux)) |op, lhs, aux| {
        const new: Ref = if (op == .fn_ptr)
            .{ .kind = .function, .value = aux }
        else
            data(op, lhs) orelse continue;
        const old = out.items[from..];
        if (std.mem.findScalar(u64, @ptrCast(old[old.len -| 16..]), @bitCast(new)) == null) {
            try out.append(general, new);
        }
    }
    for (out.items[from..]) |*x| x.* = x.lasting(numbers);
}

/// Fills the lists of the groups.
const Copy = struct {
    groups: []const Group,
    results: []const FunctionCode,
    code: []u8,
    refs: []Ref,
    landings: []Landing,
    numbers: ?*const Both,

    fn group(c: *const Copy, _: usize, i: usize) void {
        const g = c.groups[i];
        const r = &c.results[i];
        // Those of compiled C are empty.
        @memcpy(c.code[g.code.from..g.code.to], r.bytes.items[0 .. g.code.to - g.code.from]);
        @memcpy(c.landings[g.landings.from..g.landings.to], r.landings.items[0 .. g.landings.to - g.landings.from]);
        for (c.refs[g.refs.from..g.refs.to], r.refs.items[0 .. g.refs.to - g.refs.from]) |*to, from| {
            to.* = reference(from, false).lasting(c.numbers);
        }
    }
};

const Work = struct {
    p: *const Program,
    groups: []Group,
    m: *const ssa.Module,
    original: ?Original,
    bodies: Bodies,

    fn names(w: *const Work, _: *Lane, out: *ArrayList(Ref), i: usize) A.Error!void {
        const from = out.items.len;
        try nameAll(out, &w.m.functions.items[w.bodies.first[i]], w.p.numbers);
        w.groups[i].names = .{ .from = @intCast(from), .to = @intCast(out.items.len) };
    }

    fn called(w: *const Work, lane: *Lane, out: *ArrayList(u32), i: usize) A.Error!void {
        const f = &w.m.functions.items[i];
        const group = w.bodies.group[i];
        const has = group != Bodies.none and f.machine == null;
        w.p.group[w.p.at(i)] = if (has) group else none;
        w.p.calls[w.p.at(i)] = if (has) @intCast(out.items.len) else none;
        if (has) try lane.lists(out, f, w.original, w.p, @intCast(i));
    }
};

/// Fills the lists of a program that has its code from another one.
const Adopt = struct {
    p: *const Program,
    old: *const Program,
    original: Original,
    from: []const u32,
    named: []const recipes.Named,
    /// By group, one of its functions.
    first: []const u32,
    groups: []Group,
    strange: std.atomic.Value(bool) = .init(false),

    fn names(w: *Adopt, _: *Lane, out: *ArrayList(Ref), i: usize) A.Error!void {
        const id = w.first[i];
        const x = w.named[id];
        const g = &w.groups[i];
        // All but the references is the same.
        g.* = w.old.groupOf(w.from[id]).?.*;
        g.names = .{ .from = @intCast(out.items.len) };
        for (x.all[x.callees..]) |ref| try out.append(general, ref.lasting(w.p.numbers));
        g.names.to = @intCast(out.items.len);
    }

    fn refs(w: *Adopt, _: *Lane, out: *ArrayList(Ref), i: usize) A.Error!void {
        const g = &w.groups[i];
        const old = w.old.groupOf(w.from[w.first[i]]).?;
        const before = w.old.names.of(old.names);
        const after = w.p.names.of(g.names);
        g.refs = .{ .from = @intCast(out.items.len) };
        if (before.len != after.len) return w.strange.store(true, .monotonic);
        for (w.old.refs.of(old.refs)) |ref| {
            var new = ref;
            if (ref.kind != .call) {
                new = for (before, after) |x, y| {
                    if (x.kind == ref.kind and x.value == ref.value) break y;
                } else return w.strange.store(true, .monotonic);
                new.at = ref.at;
            }
            try out.append(general, new);
        }
        g.refs.to = @intCast(out.items.len);
    }

    fn called(w: *Adopt, lane: *Lane, out: *ArrayList(u32), i: usize) A.Error!void {
        const at = w.p.at(i);
        if (w.p.group[at] == none) return;
        w.p.calls[at] = @intCast(out.items.len);
        const x = w.named[i];
        lane.callees.clear();
        for (x.all[0..x.callees]) |callee| try lane.callees.add(general, callee.value);
        try lane.listsOf(out, w.original, w.p, @intCast(i));
    }
};

pub const Lane = struct {
    callees: Callees align(128) = .{},
    read: Callees = .{},

    fn deinit(lane: *Lane) void {
        lane.callees.deinit(general);
        lane.read.deinit(general);
    }

    /// Appends the lists of `Program.called` for function `i`.
    fn lists(
        lane: *Lane,
        out: *ArrayList(u32),
        f: *const ssa.Function,
        original: ?Original,
        p: *const Program,
        i: u32,
    ) A.Error!void {
        try lane.callees.read(general, f);
        return lane.listsOf(out, original, p, i);
    }

    /// The same for one whose code calls `lane.callees`.
    fn listsOf(lane: *Lane, out: *ArrayList(u32), original: ?Original, p: *const Program, i: u32) A.Error!void {
        const start = out.items.len;
        try out.append(general, 0);
        if (original) |o| {
            const functions = o.m.functions.items;
            try lane.read.read(general, &functions[i]);
            // A body that replaces a call was itself read with those that it calls.
            var k: usize = 0;
            while (k < lane.read.list.items.len) : (k += 1) {
                const id = lane.read.list.items[k];
                if (id >= functions.len) continue;
                if (o.known[p.at(id)].offers) try lane.read.more(general, &functions[id]);
                if (lane.callees.place(id) == null) try out.append(general, p.at(id));
            }
        }
        out.items[start] = @intCast(out.items.len - start - 1);
        try out.append(general, @intCast(lane.callees.list.items.len));
        for (lane.callees.list.items) |id| try out.append(general, p.at(id));
    }
};

/// A list that workers write in parts, each for some neighbours, so that it does not say how they were timed.
pub fn Gather(comptime T: type) type {
    return struct {
        const Self = @This();
        const together = 1024;
        const List = ArrayList(T);
        a: A,
        team: Team,
        count: usize,
        parts: []List,
        /// By part, where it starts in the whole.
        starts: []usize,
        lanes: []Lane,

        pub fn init(a: A, team: Team, count: usize) A.Error!Self {
            const n = math.divCeil(usize, count, together) catch unreachable;
            const g: Self = .{
                .a = a,
                .team = team,
                .count = count,
                .parts = try a.alloc(List, n),
                .starts = try a.alloc(usize, n),
                .lanes = try a.alloc(Lane, team.size()),
            };
            @memset(g.parts, .empty);
            @memset(g.starts, 0);
            @memset(g.lanes, .{});
            return g;
        }

        pub fn deinit(g: *Self) void {
            for (g.parts) |*part| part.deinit(general);
            for (g.lanes) |*lane| lane.deinit();
            g.a.free(g.parts);
            g.a.free(g.starts);
            g.a.free(g.lanes);
        }

        pub fn run(
            g: *Self,
            ctx: anytype,
            comptime one: fn (@TypeOf(ctx), *Lane, *List, usize) A.Error!void,
        ) A.Error!void {
            const Job = struct {
                g: *Self,
                ctx: @TypeOf(ctx),
                failed: std.atomic.Value(bool) = .init(false),

                fn part(job: *@This(), lane: usize, at: usize) void {
                    const start_ = at * together;
                    for (start_..@min(start_ + together, job.g.count)) |i|
                        one(job.ctx, &job.g.lanes[lane], &job.g.parts[at], i) catch
                            return job.failed.store(true, .monotonic);
                }
            };
            var job: Job = .{ .g = g, .ctx = ctx };
            g.team.few(g.parts.len, &job, Job.part);
            if (job.failed.load(.monotonic)) return error.OutOfMemory;
            var end: usize = 0;
            for (g.parts, g.starts) |part, *start_| {
                start_.* = end;
                end += part.items.len;
            }
        }

        /// Where the part of `i` starts.
        fn start(g: *const Self, i: usize) usize {
            return g.starts[i / together];
        }

        fn join(g: *Self, a: A, to: *List) A.Error!void {
            if (g.parts.len == 0) return;
            const Job = struct {
                g: *const Self,
                all: []T,

                fn copy(job: *const @This(), _: usize, at: usize) void {
                    const part = job.g.parts[at].items;
                    @memcpy(job.all[job.g.starts[at]..][0..part.len], part);
                }
            };
            const last = g.parts.len - 1;
            const job: Job = .{ .g = g, .all = try to.addManyAsSlice(a, g.starts[last] + g.parts[last].items.len) };
            g.team.few(g.parts.len, &job, Job.copy);
        }
    };
}

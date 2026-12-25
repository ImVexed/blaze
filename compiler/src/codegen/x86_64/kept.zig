//! What a build leaves of its program for the next one of the same name, and how that one makes only the functions that
//! an edit reaches. Every other function keeps its code, which names all that it needs by the numbers of the module, so
//! that the linker can place it anywhere.
//! It lies in two files. The second has what was made since the first was written.
const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const reached = opt.reached;
const pack = @import("../pack.zig");
const publication = @import("../../store/publication.zig");
const general = @import("../../fast/general.zig").general;
const Bitset = @import("../../fast/bitset.zig").Bitset;
const Team = @import("../../fast/team.zig").Team;
const Frame = @import("../unwind_tables.zig").Frame;
const Landing = @import("../common.zig").Landing;
const Bodies = @import("../bodies.zig").Bodies;
const regalloc_check = @import("../regalloc_check.zig");
const module = @import("module.zig");
const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;
const program = @import("program.zig");
const Program = program.Program;
const Known = program.Known;
const Both = ssa.numbers.Both;
const gone = ssa.Numbers.gone;
const Table = program.Table;
const none = program.none;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const meta = std.meta;

/// Of one name.
pub const Session = struct {
    io: Io,
    paths: [2]S,
    head: Head,
    origin: pack.Origin,
    /// The code of the last program lies in these.
    memory: [2]?publication.Mapping = @splat(null),
    cpu: CpuFeatures,

    pub fn init(
        a: A,
        io: Io,
        home: S,
        options: pack.Options,
        target: S,
        cpu: CpuFeatures,
        personality: bool,
    ) A.Error!?Session {
        const origin = options.origin orelse return null;
        if (builtin.is_test and options.files != null) return null;
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/program-1/{x:0>2}", .{
            home,
            pack.bucket(options.name),
        });
        return .{
            .io = io,
            .paths = .{ path, try mem.concat(a, u8, &.{ path, ".changes" }) },
            .head = .{ .domain = pack.namespace(options, target, cpu, personality, null), .file = origin.file },
            .origin = origin,
            .cpu = cpu,
        };
    }

    /// No program that `follow` gave can be read after this.
    pub fn deinit(s: *Session) void {
        for (s.memory) |maybe| if (maybe) |memory| publication.unmap(memory);
    }

    /// The program of a build that made all, for the next build too. `results` are those of `bodies`.
    pub fn build(
        s: *Session,
        a: A,
        team: Team,
        m: *const ssa.Module,
        original: *const ssa.Module,
        bodies: Bodies,
        results: []const module.FunctionCode,
    ) program.Error!Program {
        const known = try a.alloc(Known, s.origin.rows.len);
        const Work = struct {
            functions: []const ssa.Function,
            origin: pack.Origin,
            known: []Known,

            fn one(w: *const @This(), _: usize, i: usize) void {
                const at = if (w.origin.numbers) |x| x.functions[i] else i;
                w.known[i] = if (at == gone) .{} else .of(&w.functions[at], w.origin.rows[i]);
            }
        };
        const numbers = try s.both(a, original);
        team.each(
            known.len,
            &Work{ .functions = original.functions.items, .origin = s.origin, .known = known },
            Work.one,
        );
        const p: Program = try .of(a, team, m, .{ .m = original, .known = known }, bodies, results, numbers);
        var file: First = .{ .known = known, .group = p.group, .calls = p.calls };
        inline for (shared) |name| @field(file, name) = @field(p, name).own.items;
        s.write(team, 0, &file);
        return p;
    }

    fn both(s: *const Session, a: A, m: *const ssa.Module) A.Error!?*const Both {
        const count = s.origin.rows.len;
        const now = s.origin.numbers orelse {
            std.debug.assert(count == m.functions.items.len);
            return null;
        };
        std.debug.assert(count == now.functions.len);
        const out = try a.create(Both);
        out.* = try .init(a, now, m.functions.items.len, m.extern_syms.items.len, m.threads.offsets.len);
        return out;
    }

    fn write(s: *Session, team: Team, comptime n: usize, lists: anytype) void {
        var head = s.head;
        head.beside = if (n == 0) 0 else s.head.beside;
        const Lists = meta.Child(@TypeOf(lists));
        const names = comptime meta.fieldNames(Lists);
        var parts: [2 * names.len + 2]S = @splat("");
        parts[1] = zeros[0 .. first_list - @sizeOf(Head)];
        inline for (names, 0..) |name, i| {
            const bytes: S = mem.sliceAsBytes(@field(lists, name));
            head.lens[i] = @field(lists, name).len;
            parts[2 * i + 2] = bytes;
            parts[2 * i + 3] = zeros[0 .. mem.alignForward(usize, bytes.len, alignment) - bytes.len];
        }
        head.sum = sum(team, &head, parts[1..]) catch return;
        parts[0] = mem.asBytes(&head);
        publication.write(s.io, Io.Dir.cwd(), s.paths[n], &parts, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| {
            std.debug.print("could not keep the program for the next build ({t})\n", .{err});
        };
    }

    fn read(s: *Session, team: Team, comptime n: usize, comptime Lists: type) !?Lists {
        s.memory[n] = try publication.map(s.io, Io.Dir.cwd(), s.paths[n]);
        return s.listsOf(team, n, Lists, s.memory[n] orelse return null);
    }

    fn listsOf(
        s: *Session,
        team: Team,
        comptime n: usize,
        comptime Lists: type,
        memory: publication.Mapping,
    ) A.Error!?Lists {
        if (memory.len < first_list) return null;
        var head = mem.bytesToValue(Head, memory[0..@sizeOf(Head)]);
        if (head.magic != s.head.magic or
            !mem.eql(u8, &head.domain, &s.head.domain) or
            !mem.eql(u8, &head.file, &s.head.file))
        {
            return null;
        }
        if (n == 1 and head.beside != s.head.beside) return null;
        const names = comptime meta.fieldNames(Lists);
        var out: Lists = undefined;
        var parts: [2 * names.len + 1]S = @splat("");
        parts[0] = memory[@sizeOf(Head)..first_list];
        var at: usize = first_list;
        inline for (names, 0..) |name, i| {
            const T = meta.Elem(@FieldType(Lists, name));
            const bytes = std.math.mul(usize, std.math.cast(usize, head.lens[i]) orelse return null, @sizeOf(T)) catch
                return null;
            if (bytes > memory.len - at) return null;
            const end = mem.alignForward(usize, at + bytes, alignment);
            if (end > memory.len) return null;
            parts[2 * i + 1] = memory[at..][0..bytes];
            parts[2 * i + 2] = memory[at + bytes .. end];
            @field(out, name) = @alignCast(mem.bytesAsSlice(T, memory[at..][0..bytes]));
            at = end;
        }
        if (at != memory.len) return null;
        const said = head.sum;
        head.sum = 0;
        if (said != try sum(team, &head, &parts)) return null;
        if (n == 0) s.head.beside = said;
        return out;
    }

    /// The last program, if this one can start from it. `count`: of the lasting numbers. There can be new ones.
    fn open(s: *Session, a: A, team: Team, count: usize) !?Old {
        s.head.beside = 0;
        const first = try s.read(team, 0, First) orelse return null;
        const before = first.known.len;
        if (before > count or first.group.len != before or first.calls.len != before) return null;
        var old: Old = .{
            .known = try more(a, first.known, count, Known{}),
            .since = try .init(a, count),
            .program = .{
                .group = try more(a, first.group, count, none),
                .calls = try more(a, first.calls, count, none),
            },
        };
        inline for (shared) |name| @field(old.program, name).base = @field(first, name);
        const second = try s.read(team, 1, Second) orelse return old;
        for (second.changed) |x| {
            if (x.function >= count) return null;
            old.known[x.function] = x.known;
            old.program.group[x.function] = x.group;
            old.program.calls[x.function] = x.calls;
            old.since.set(x.function);
        }
        inline for (shared) |name| try @field(old.program, name).own.appendSlice(a, @field(second, name));
        return old;
    }

    fn more(a: A, list: anytype, count: usize, new: meta.Elem(@TypeOf(list))) A.Error!@TypeOf(list) {
        if (list.len == count) return list;
        const out = try a.alloc(meta.Elem(@TypeOf(list)), count);
        @memcpy(out[0..list.len], list);
        @memset(out[list.len..], new);
        return out;
    }

    /// The program of `input`, made from the last one. Null if that is not there, or if too much is new.
    pub fn follow(
        s: *Session,
        a: A,
        team: Team,
        input: *const ssa.Module,
        mode: module.Mode,
        lower: module.CompileFn,
        vectors: bool,
    ) !?Followed {
        // What a callee loses is part of the code of its callers now, and nothing here follows that yet.
        if (!mode.isSfi()) return null;
        const functions = input.functions.items;
        const count = s.origin.rows.len;
        const old = try s.open(a, team, count) orelse return null;
        var f: Follow = .{
            .a = a,
            .team = team,
            .input = input,
            .known = old.known,
            .since = old.since,
            .program = old.program,
            .vectors = vectors,
            .cpu = s.cpu,
            .touched = try .init(a, count),
            .offered = try .init(a, count),
        };
        f.program.numbers = try s.both(a, input);
        const edited = try f.compare(s.origin.rows) orelse return null;
        if (f.since.popCount() + edited.len > count / 8 + few) return null;
        f.told = try a.alloc(bool, f.program.groups.len());
        @memset(f.told, false);
        try f.learn(edited);

        var view = input.*;
        const stays = try reached.stays(a, team, &view, .all, .{
            .of = &f,
            .tell = Follow.tell,
            .learn = Follow.learned,
        });
        if (stays == null) try f.learn(try f.rest());
        // The files still have their code, which each edit is compared with.
        for (f.program.calls, 0..) |at, i| {
            if (at != none) if (stays) |x| if (!x.functions[f.now(i).?]) f.program.drop(i);
        }
        const made = try f.compile(mode, lower);
        var all: usize = 0;
        for (f.program.calls) |at| all += @intFromBool(at != none);
        try s.save(a, team, &f);

        for (functions, 0..) |*x, i| {
            if (x.machine != null and (stays == null or stays.?.functions[i])) {
                var code: module.FunctionCode = .{};
                code.frame = try lower(a, x, mode, null, s.cpu, &code, null);
                try f.program.put(a, i, true, &code);
            }
        }
        return .{ .module = view, .moves = if (stays) |x| x.moves else null, .program = f.program, .kept = all - made };
    }

    fn save(s: *Session, a: A, team: Team, f: *const Follow) !void {
        if (!f.changed) return;
        var changed: ArrayList(Changed) = .empty;
        for (f.known, 0..) |known, i| {
            if (f.since.get(i)) {
                try changed.append(a, .{
                    .function = @intCast(i),
                    .group = f.program.group[i],
                    .calls = f.program.calls[i],
                    .known = known,
                });
            }
        }
        var file: Second = .{ .changed = changed.items };
        inline for (shared) |name| @field(file, name) = @field(f.program, name).own.items;
        s.write(team, 1, &file);
    }
};

/// So many functions cost less to make again than to look at how many there are.
const few = 64;

pub const Followed = struct {
    /// Its functions are those of the input.
    module: ssa.Module,
    moves: ?reached.Moves,
    program: Program,
    /// The functions whose code was there.
    kept: usize,
};

const Old = struct { known: []Known, since: Bitset, program: Program };

const alignment = 64;
const zeros: [alignment]u8 = @splat(0);
const Head = extern struct {
    magic: u64 = 0x3272676f_72705a42,
    /// Of all else here and of the lists.
    sum: u64 = 0,
    /// In the second file, the sum of the first.
    beside: u64 = 0,
    /// Of `pack.namespace`.
    domain: pack.Key,
    /// Of `pack.Origin`.
    file: pack.Key,
    /// How many each list has.
    lens: [12]u64 = @splat(0),
};
const first_list = mem.alignForward(usize, @sizeOf(Head), alignment);

/// Those of `Program` that both files have.
const shared = .{ "called", "groups", "code", "refs", "names", "landings", "frames" };
const First = struct {
    known: []Known,
    group: []u32,
    calls: []u32,
    called: []const u32 = &.{},
    groups: []const program.Group = &.{},
    code: []const u8 = &.{},
    refs: []const program.Ref = &.{},
    names: []const program.Ref = &.{},
    landings: []const Landing = &.{},
    frames: []const Frame = &.{},
};
const Changed = extern struct { function: u32, group: u32, calls: u32, known: Known };
const Second = struct {
    changed: []const Changed,
    called: []const u32 = &.{},
    groups: []const program.Group = &.{},
    code: []const u8 = &.{},
    refs: []const program.Ref = &.{},
    names: []const program.Ref = &.{},
    landings: []const Landing = &.{},
    frames: []const Frame = &.{},
};

/// It finds a file that is damaged or not whole. Nobody else writes here.
fn sum(team: Team, head: *const Head, parts: []const S) A.Error!u64 {
    const piece = 1 << 20;
    var pieces: ArrayList(S) = .empty;
    defer pieces.deinit(general);
    for (parts) |part| {
        var rest = part;
        while (rest.len != 0) {
            const n = @min(piece, rest.len);
            try pieces.append(general, rest[0..n]);
            rest = rest[n..];
        }
    }
    const sums = try general.alloc(u64, pieces.items.len);
    defer general.free(sums);
    const Work = struct {
        pieces: []const S,
        sums: []u64,

        fn one(w: *const @This(), _: usize, i: usize) void {
            w.sums[i] = std.hash.Wyhash.hash(i, w.pieces[i]);
        }
    };
    team.few(sums.len, &Work{ .pieces = pieces.items, .sums = sums }, Work.one);
    var h: std.hash.Wyhash = .init(0);
    h.update(mem.asBytes(head));
    h.update(mem.sliceAsBytes(sums));
    return h.final();
}

const Follow = struct {
    a: A,
    team: Team,
    input: *const ssa.Module,
    vectors: bool,
    cpu: CpuFeatures,
    /// This and the three lists after it are by lasting number.
    known: []Known,
    /// The functions that are not as the first file has them.
    since: Bitset,
    program: Program,
    /// Those that are not as the last program had them.
    touched: Bitset,
    /// Those of them whose bodies could be in a caller, now or in the last program.
    offered: Bitset,
    /// By group, whether `tell` was here.
    told: []bool = &.{},
    changed: bool = false,
    made: ArrayList(Made) = .empty,

    /// `id`: in the module.
    const Made = struct { id: u32, function: ssa.Function };

    /// The number in the module of the function with the lasting number `i`.
    fn now(f: *const Follow, i: usize) ?u32 {
        const x = f.program.numbers orelse return @intCast(i);
        return if (x.now.functions[i] == gone) null else x.now.functions[i];
    }

    /// The functions with code in the last program whose own code can be another now. Null if a call of any other does
    /// not fit its callee any more, which a build of all has to tell.
    fn compare(f: *Follow, rows: []const u32) !?[]const u32 {
        const Work = struct { f: *Follow, rows: []const u32, wrong: std.atomic.Value(bool) = .init(false) };
        var work: Work = .{ .f = f, .rows = rows };
        var differ: program.Gather(u32) = try .init(f.a, f.team, rows.len);
        defer differ.deinit();
        try differ.run(&work, struct {
            fn one(w: *Work, _: *program.Lane, out: *ArrayList(u32), i: usize) A.Error!void {
                const old = w.f.known[i];
                const same = if (w.f.now(i)) |at|
                    old.same(&w.f.input.functions.items[at], w.rows[i])
                else
                    meta.eql(old, Known{});
                if (!same) try out.append(general, @intCast(i));
            }
        }.one);
        var out: ArrayList(u32) = .empty;
        for (differ.parts) |part| {
            for (part.items) |i| {
                const at = f.now(i);
                const new: Known = if (at) |id| .of(&f.input.functions.items[id], rows[i]) else .{};
                f.touched.set(i);
                // A caller is also made for a callee that is rare or that does not come back.
                if (new.offers or f.known[i].offers or !meta.eql(new.attrs, f.known[i].attrs)) f.offered.set(i);
                const had = f.program.calls[i] != none;
                // Compiled C never has a row.
                if (had or !meta.eql(new, f.known[i])) {
                    f.changed = true;
                    f.since.set(i);
                }
                f.known[i] = new;
                if (!had) continue;
                f.program.drop(i);
                const id = at orelse continue;
                const x = &f.input.functions.items[id];
                if (!x.absent() and x.machine == null) try out.append(f.a, id);
            }
        }

        var callers: program.Gather(u32) = try .init(f.a, f.team, rows.len);
        defer callers.deinit();
        if (f.touched.popCount() != 0) try callers.run(&work, struct {
            fn one(w: *Work, _: *program.Lane, found: *ArrayList(u32), i: usize) A.Error!void {
                const lists = w.f.program.lists(i) orelse return;
                var calls = false;
                var takes = false;
                inline for (.{ lists.inlined, lists.callees }) |list| {
                    for (list) |id| {
                        if (id >= w.rows.len) continue;
                        calls = calls or w.f.touched.get(id);
                        takes = takes or w.f.offered.get(id);
                    }
                }
                if (takes) try found.append(general, @intCast(i));
                if (calls and regalloc_check.wrongCall(w.f.input, w.f.now(i).?) != null) {
                    w.wrong.store(true, .monotonic);
                }
            }
        }.one);
        if (work.wrong.load(.monotonic)) return null;
        for (callers.parts) |part| {
            for (part.items) |i| {
                f.changed = true;
                f.since.set(i);
                f.program.drop(i);
                try out.append(f.a, f.now(i).?);
            }
        }
        return out.items;
    }

    /// Finds out what functions call and name after calls are replaced by bodies.
    fn learn(f: *Follow, ids: []const u32) !void {
        if (ids.len == 0) return;
        f.changed = true;
        const part: opt.Part = try .of(f.a, f.input, ids);
        var view = try @import("../native.zig").prepareBuild(f.a, f.team, &part.module, f.vectors);
        try regalloc_check.signatures(&view);
        for (ids, view.functions.items[0..ids.len]) |id, *x| {
            part.back(x);
            try f.program.tell(f.a, id, x, .{ .m = f.input, .known = f.known });
            f.since.set(f.program.at(id));
            try f.made.append(f.a, .{ .id = id, .function = x.* });
        }
    }

    fn learned(of: *anyopaque, ids: []const u32) anyerror!void {
        return @as(*Follow, @ptrCast(@alignCast(of))).learn(ids);
    }

    /// Those that no list has yet, for a program that keeps every function.
    fn rest(f: *Follow) ![]const u32 {
        var out: ArrayList(u32) = .empty;
        for (f.input.functions.items, 0..) |*x, i| {
            if (f.program.calls[f.program.at(i)] == none and !x.absent() and x.machine == null) {
                try out.append(f.a, @intCast(i));
            }
        }
        return out.items;
    }

    fn tell(of: *anyopaque, id: u32, w: *reached.Walker) reached.Failure!bool {
        const f: *Follow = @ptrCast(@alignCast(of));
        const p = &f.program;
        const at = p.at(id);
        const lists = p.lists(at) orelse return false;
        for (lists.callees) |callee| try w.function(f.now(callee).?);
        const group = p.group[at];
        if (group < f.told.len and !reached.Walker.first(&f.told[group])) return true;
        for (p.names.of(p.groupOf(at).?.names)) |x| {
            const value = x.now(p.numbers).?;
            switch (x.kind) {
                .call => unreachable,
                .function => try w.function(value),
                .constant => try w.name(.constant, value),
                .global => try w.name(.global, value),
                .thread => try w.name(.thread, value),
                .import => try w.name(.import, value),
            }
        }
        return true;
    }

    /// Makes the code of those that something reaches, and says how many they are.
    fn compile(f: *Follow, mode: module.Mode, lower: module.CompileFn) !usize {
        const Work = struct {
            list: []const Made,
            results: []module.FunctionCode,
            m: *const ssa.Module,
            mode: module.Mode,
            cpu: CpuFeatures,
            lower: module.CompileFn,

            fn one(w: *const @This(), _: usize, i: usize) void {
                module.lowerInto(general, w.m, &w.list[i].function, w.mode, null, w.cpu, w.lower, &w.results[i], null) catch |err| {
                    w.results[i].frame = err;
                };
            }
        };
        var n: usize = 0;
        for (f.made.items) |x| {
            if (f.program.calls[f.program.at(x.id)] != none) {
                f.made.items[n] = x;
                n += 1;
            }
        }
        const work: Work = .{
            .list = f.made.items[0..n],
            .results = try f.a.alloc(module.FunctionCode, n),
            .m = f.input,
            .mode = mode,
            .cpu = f.cpu,
            .lower = lower,
        };
        @memset(work.results, .{});
        defer for (work.results) |*r| r.deinit(general);
        f.team.few(n, &work, Work.one);
        for (work.list, work.results) |x, *r| {
            _ = try r.frame;
            try f.program.put(f.a, x.id, false, r);
        }
        return n;
    }
};

//! What a build leaves of its program for the next one of the same name, and how that one makes only the functions that
//! an edit reaches. Every other function keeps its code, which names all that it needs by the numbers of the module, so
//! that the linker can place it anywhere.
//! It lies in two files. The second has what was made since the first was written. A third one says what each function
//! of the first was made from, and the second says it of its own, so that a program with other numbers finds its code
//! there too.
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
const recipes = @import("recipes.zig");
const Recipes = recipes.Recipes;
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
const Timer = @import("../../accel/platform.zig").Timer;

/// Of one name.
pub const Session = struct {
    io: Io,
    paths: [3]S,
    /// Names the program for this target that was written last.
    latest: S,
    head: Head,
    origin: pack.Origin,
    /// The code of the last program lies in these.
    memory: [3]?publication.Mapping = @splat(null),
    cpu: CpuFeatures,
    timer: Timer = .{ .started = 0 },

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
        const domain = pack.namespace(options, target, cpu, personality, null);
        const dir = try std.fmt.allocPrint(a, "{s}/.blaze/store/program-1/", .{home});
        return .{
            .io = io,
            .paths = try pathsOf(a, try std.fmt.allocPrint(a, "{s}{x:0>2}", .{ dir, pack.bucket(options.name) })),
            .latest = try std.fmt.allocPrint(a, "{s}latest-{x}", .{ dir, domain[0..8] }),
            .head = .{ .domain = domain, .file = origin.file },
            .origin = origin,
            .cpu = cpu,
        };
    }

    fn pathsOf(a: A, path: S) A.Error![3]S {
        return .{ path, try mem.concat(a, u8, &.{ path, ".changes" }), try mem.concat(a, u8, &.{ path, ".recipes" }) };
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
        made: Recipes,
    ) program.Error!Program {
        const numbers = try s.both(a, original);
        const known = try s.know(a, team, original);
        const p: Program = try .of(a, team, m, .{ .m = original, .known = known }, bodies, results, numbers);
        try s.leave(a, team, known, &p, Sources{ .since = null, .first = .{ .module = made }, .numbers = numbers });
        return p;
    }

    /// What is known of each function of `m`, by lasting number.
    fn know(s: *const Session, a: A, team: Team, m: *const ssa.Module) A.Error![]Known {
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
        team.each(
            known.len,
            &Work{ .functions = m.functions.items, .origin = s.origin, .known = known },
            Work.one,
        );
        return known;
    }

    /// Writes a whole program that has all in its own lists.
    fn leave(s: *Session, a: A, team: Team, known: []Known, p: *const Program, made: Sources) program.Error!void {
        var file: First = .{ .known = known, .group = p.group, .calls = p.calls };
        inline for (shared) |name| @field(file, name) = @field(p, name).own.items;
        if (!s.write(team, 0, &file)) return;
        var third: Written = try .init(a, known.len);
        for (0..known.len) |i| try third.put(a, i, made.of(i));
        if (!s.write(team, 2, &third.lists())) return;
        const name = std.fs.path.basename(s.paths[0]);
        publication.write(s.io, Io.Dir.cwd(), s.latest, &.{name}, .{ .kind = .private, .make_path = true }) catch {};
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

    /// False if it could not. Then the next build makes more.
    fn write(s: *Session, team: Team, comptime n: usize, lists: anytype) bool {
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
        head.sum = sum(team, &head, parts[1..]) catch return false;
        if (n == 0) s.head.beside = head.sum;
        parts[0] = mem.asBytes(&head);
        publication.write(s.io, Io.Dir.cwd(), s.paths[n], &parts, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| {
            std.debug.print("could not keep the program for the next build ({t})\n", .{err});
            return false;
        };
        return true;
    }

    /// `file`: of the bodies that it has to go with, or null if any will do.
    fn read(s: *Session, team: Team, comptime n: usize, comptime Lists: type, from: S, file: ?pack.Key) !?Lists {
        if (s.memory[n]) |memory| publication.unmap(memory);
        s.memory[n] = null;
        s.memory[n] = try publication.map(s.io, Io.Dir.cwd(), from);
        return s.listsOf(team, n, Lists, s.memory[n] orelse return null, file);
    }

    fn listsOf(
        s: *Session,
        team: Team,
        comptime n: usize,
        comptime Lists: type,
        memory: publication.Mapping,
        file: ?pack.Key,
    ) A.Error!?Lists {
        if (memory.len < first_list) return null;
        var head = mem.bytesToValue(Head, memory[0..@sizeOf(Head)]);
        if (head.magic != s.head.magic or
            !mem.eql(u8, &head.domain, &s.head.domain) or
            file != null and !mem.eql(u8, &head.file, &file.?))
        {
            return null;
        }
        if (n != 0 and head.beside != s.head.beside) return null;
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

    /// What the files at `paths` have, if they go with `file`. `count`: of the lasting numbers, if they are the same.
    /// There can be new ones.
    fn open(s: *Session, a: A, team: Team, paths: [3]S, file: ?pack.Key, same: ?usize) !?Old {
        s.head.beside = 0;
        const first = try s.read(team, 0, First, paths[0], file) orelse return null;
        const before = first.known.len;
        const count = same orelse before;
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
        const second = try s.read(team, 1, Second, paths[1], file) orelse return old;
        for (second.changed) |x| {
            if (x.function >= count) return null;
            old.known[x.function] = x.known;
            old.program.group[x.function] = x.group;
            old.program.calls[x.function] = x.calls;
            old.since.set(x.function);
        }
        for (second.of, 0..) |id, i| {
            if (id >= count) return null;
            if (sourceOf(&second, i)) |made| try old.made.put(a, id, made);
        }
        inline for (shared) |name| try @field(old.program, name).own.appendSlice(a, @field(second, name));
        return old;
    }

    /// The code of an earlier program with other numbers, or of another program, for the functions of `input` that are
    /// made from the same. Null if they are less than half.
    fn adopt(s: *Session, a: A, team: Team, input: *const ssa.Module) !?Adopted {
        if (try s.adoptFrom(a, team, input, s.paths)) |x| return x;
        const name = try publication.read(s.io, Io.Dir.cwd(), s.latest, a, .@"1") orelse return null;
        if (name.len != 2 or mem.eql(u8, name, std.fs.path.basename(s.paths[0]))) return null;
        const path = try mem.concat(a, u8, &.{ s.paths[0][0 .. s.paths[0].len - 2], name });
        return s.adoptFrom(a, team, input, try pathsOf(a, path));
    }

    fn adoptFrom(s: *Session, a: A, team: Team, input: *const ssa.Module, paths: [3]S) !?Adopted {
        var old = try s.open(a, team, paths, null, null) orelse return null;
        const third = try s.read(team, 2, Third, paths[2], null) orelse return null;
        s.timer.lap("native follow read");
        const count = old.known.len;
        if (third.keys.len != count or third.at.len != count) return null;
        const functions = input.functions.items;
        var there: There = .{
            .made = .{ .since = &old.since, .made = &old.made, .first = .{ .file = third } },
            .calls = old.program.calls,
            .from = try a.alloc(u32, functions.len),
        };
        @memset(there.from, none);
        try there.by.ensureTotalCapacity(a, @intCast(count));
        for (old.program.calls, 0..) |calls, i| {
            const key = there.made.of(i).key;
            if (key == recipes.unknown) continue;
            const slot = there.by.getOrPutAssumeCapacity(key);
            // One that no code has can still say what is in its callers.
            if (!slot.found_existing or calls != none) slot.value_ptr.* = @intCast(i);
        }
        const pieces: recipes.Pieces = try .of(a, input);
        const found: Recipes = try .of(a, team, input, &pieces, null, .{ .of = &there, .find = There.find });
        s.timer.lap("native follow keys");
        errdefer found.deinit();
        var all: usize = 0;
        var same: usize = 0;
        for (functions, found.keys) |*f, key| {
            all += @intFromBool(!f.absent() and f.machine == null);
            same += @intFromBool(key != recipes.unknown);
        }
        const p: ?Program = if (2 * same < all) null else blk: {
            const known = try s.know(a, team, input);
            const numbers = try s.both(a, input);
            const p = try Program.adopt(
                a,
                team,
                &old.program,
                .{ .m = input, .known = known },
                numbers,
                there.from,
                found.named,
            ) orelse break :blk null;
            s.timer.lap("native follow names");
            return .{
                .old = .{ .known = known, .since = try .init(a, known.len), .program = p },
                .recipes = found,
                .pieces = pieces,
            };
        };
        std.debug.assert(p == null);
        found.deinit();
        return null;
    }

    fn more(a: A, list: anytype, count: usize, new: meta.Elem(@TypeOf(list))) A.Error!@TypeOf(list) {
        if (list.len == count) return list;
        const out = try a.alloc(meta.Elem(@TypeOf(list)), count);
        @memcpy(out[0..list.len], list);
        @memset(out[list.len..], new);
        return out;
    }

    /// The program of `input`, made from the last one, or if too much of that is new, from the code of its functions.
    /// Null if there is not enough of either.
    pub fn follow(
        s: *Session,
        a: A,
        team: Team,
        input: *const ssa.Module,
        mode: module.Mode,
        lower: module.CompileFn,
        vectors: bool,
    ) !?Followed {
        const count = s.origin.rows.len;
        const many = count / 8 + few;
        s.timer = .start();
        const now: pack.Origin.Before = .{ .file = s.origin.file, .rows = s.origin.rows };
        for ([_]?pack.Origin.Before{ now, s.origin.before }, 0..) |maybe, n| {
            const x = maybe orelse continue;
            const old = try s.open(a, team, s.paths, x.file, count) orelse continue;
            var f: Follow = try .init(a, team, input, old, vectors, s.cpu);
            f.program.numbers = try s.both(a, input);
            const edited = try f.compare(x.rows) orelse return null;
            s.timer.lap("native follow compare");
            if (edited.len > many) break;
            if (n != 0 or f.since.popCount() + edited.len > many) {
                // All goes into the first file again.
                for (f.known, now.rows, 0..) |*known, row, i| {
                    if (f.now(i) != null) known.row = row;
                }
                f.first = if (try s.read(team, 2, Third, s.paths[2], x.file)) |third| .{ .file = third } else .none;
                f.whole = true;
            }
            return try s.go(&f, edited, mode, lower);
        }
        var x = try s.adopt(a, team, input) orelse return null;
        defer x.recipes.deinit();
        var f: Follow = try .init(a, team, input, x.old, vectors, s.cpu);
        f.first = .{ .module = x.recipes };
        f.pieces = x.pieces;
        f.whole = true;
        // Whatever is missing is made when something reaches it.
        return try s.go(&f, &.{}, mode, lower);
    }

    fn go(s: *Session, f: *Follow, edited: []const u32, mode: module.Mode, lower: module.CompileFn) !Followed {
        const a = f.a;
        const team = f.team;
        const input = f.input;
        f.told = try a.alloc(bool, f.program.groups.len());
        @memset(f.told, false);
        try f.learn(edited);

        var view = input.*;
        const stays = try reached.stays(a, team, &view, .all, .{
            .of = f,
            .tell = Follow.tell,
            .learn = Follow.learned,
        });
        if (stays == null) try f.learn(try f.rest());
        s.timer.lap("native follow reach");
        // The files still have their code, which each edit is compared with.
        for (f.program.calls, 0..) |at, i| {
            if (at != none) if (stays) |x| if (!x.functions[f.now(i).?]) f.program.drop(i);
        }
        const made = try f.compile(mode, lower);
        s.timer.lap("native follow make");
        var all: usize = 0;
        for (f.program.calls) |at| all += @intFromBool(at != none);
        if (f.whole) {
            const own = try f.program.alone(a, team);
            try s.leave(a, team, f.known, &own, f.sources());
        } else try s.save(a, team, f);
        s.timer.report("native follow save");
        if (s.timer.started != 0) f.say(made);

        for (input.functions.items, 0..) |*x, i| {
            if (x.machine != null and (stays == null or stays.?.functions[i])) {
                var code: module.FunctionCode = .{};
                code.frame = try lower(a, x, mode, null, s.cpu, &code, null);
                try f.program.put(a, i, true, &code);
            }
        }
        return .{ .module = view, .moves = if (stays) |x| x.moves else null, .program = f.program, .kept = all - made, .made = made };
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
        const of = try a.alloc(u32, f.made_from.count());
        var it = f.made_from.keyIterator();
        for (of) |*id| id.* = it.next().?.*;
        mem.sortUnstable(u32, of, {}, std.sort.asc(u32));
        var written: Written = try .init(a, of.len);
        for (of, 0..) |id, i| try written.put(a, i, f.made_from.get(id).?);
        const made = written.lists();
        var file: Second = .{
            .changed = changed.items,
            .of = of,
            .keys = made.keys,
            .at = made.at,
            .places = made.places,
        };
        inline for (shared) |name| @field(file, name) = @field(f.program, name).own.items;
        _ = s.write(team, 1, &file);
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
    made: usize,
};

const Old = struct { known: []Known, since: Bitset, program: Program, made: Sources.Since = .empty };
const Adopted = struct { old: Old, recipes: Recipes, pieces: recipes.Pieces };

/// What a function was made from, and what its code names.
const Source = struct { key: recipes.Key = recipes.unknown, places: recipes.Places = .{} };

/// The same for each function, by lasting number.
const Sources = struct {
    /// These go before `first`, where the functions of `since` have none.
    made: *const Since = &.empty,
    since: ?*const Bitset,
    first: Of,
    numbers: ?*const Both = null,

    const Since = std.AutoHashMapUnmanaged(u32, Source);
    /// The third file, or lists by function of the module.
    const Of = union(enum) { none, file: Third, module: Recipes };

    fn of(x: *const Sources, i: usize) Source {
        const now: usize = if (x.numbers) |both| both.now.functions[i] else i;
        if (now == gone) return .{};
        if (x.made.get(@intCast(i))) |made| return made;
        if (x.since) |since| if (since.get(i)) return .{};
        return switch (x.first) {
            .none => .{},
            .file => |third| sourceOf(&third, i) orelse .{},
            .module => |all| .{ .key = all.keys[now], .places = all.places[now] },
        };
    }
};

/// One of a file. Null if it has none.
fn sourceOf(file: anytype, i: usize) ?Source {
    if (i >= file.keys.len or i >= file.at.len or file.keys[i] == recipes.unknown) return null;
    const from = file.at[i];
    if (from >= file.places.len) return null;
    const callees, const count = file.places[from];
    if (count > file.places.len - from - 1 or callees > count) return null;
    return .{ .key = file.keys[i], .places = .{ .callees = callees, .all = file.places[from + 1 ..][0..count] } };
}

/// Such lists for a file.
const Written = struct {
    keys: []recipes.Key,
    at: []u32,
    places: ArrayList([2]u32) = .empty,

    fn init(a: A, count: usize) A.Error!Written {
        const w: Written = .{ .keys = try a.alloc(recipes.Key, count), .at = try a.alloc(u32, count) };
        @memset(w.keys, recipes.unknown);
        @memset(w.at, none);
        return w;
    }

    fn put(w: *Written, a: A, i: usize, x: Source) program.Error!void {
        if (x.key == recipes.unknown) return;
        w.keys[i] = x.key;
        w.at[i] = std.math.cast(u32, w.places.items.len) orelse return error.BranchOutOfRange;
        try w.places.append(a, .{ x.places.callees, @intCast(x.places.all.len) });
        try w.places.appendSlice(a, x.places.all);
    }

    fn lists(w: *const Written) Third {
        return .{ .keys = w.keys, .at = w.at, .places = w.places.items };
    }
};

/// An earlier program that is asked by key.
const There = struct {
    made: Sources,
    calls: []const u32,
    by: std.AutoHashMapUnmanaged(recipes.Key, u32) = .empty,
    /// By function that asked, the one with its code, or `none`.
    from: []u32,

    fn find(of: *anyopaque, id: usize, key: recipes.Key) ?recipes.Places {
        const x: *There = @ptrCast(@alignCast(of));
        const at = x.by.get(key) orelse return null;
        if (x.calls[at] != none) x.from[id] = at;
        return x.made.of(at).places;
    }
};

const alignment = 64;
const zeros: [alignment]u8 = @splat(0);
const Head = extern struct {
    magic: u64 = 0x3372676f_72705a42,
    /// Of all else here and of the lists.
    sum: u64 = 0,
    /// In the second file, the sum of the first.
    beside: u64 = 0,
    /// Of `pack.namespace`.
    domain: pack.Key,
    /// Of `pack.Origin`.
    file: pack.Key,
    /// How many each list has.
    lens: [13]u64 = @splat(0),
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
/// By lasting number, the key of a function and where its places begin. The first of them says how many are callees and
/// how many there are.
const Third = struct { keys: []const recipes.Key, at: []const u32, places: []const [2]u32 };
const Changed = extern struct { function: u32, group: u32, calls: u32, known: Known };
const Second = struct {
    changed: []const Changed,
    /// Like those of the third file, for the functions in `of`: what changed, and what has one of them in it without
    /// having code of its own.
    of: []const u32,
    keys: []const recipes.Key,
    at: []const u32,
    places: []const [2]u32,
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
    /// What functions were made from, as far as builds after the one that wrote the first file know, and where it
    /// stands for the other ones.
    made_from: Sources.Since,
    first: Sources.Of = .none,
    /// All is written again.
    whole: bool = false,
    pieces: ?recipes.Pieces = null,

    /// `id`: in the module.
    const Made = struct { id: u32, function: ssa.Function };

    fn init(a: A, team: Team, input: *const ssa.Module, old: Old, vectors: bool, cpu: CpuFeatures) A.Error!Follow {
        return .{
            .a = a,
            .team = team,
            .input = input,
            .known = old.known,
            .since = old.since,
            .program = old.program,
            .made_from = old.made,
            .vectors = vectors,
            .cpu = cpu,
            .touched = try .init(a, old.known.len),
            .offered = try .init(a, old.known.len),
        };
    }

    fn sources(f: *const Follow) Sources {
        return .{ .since = &f.since, .made = &f.made_from, .first = f.first, .numbers = f.program.numbers };
    }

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
                    w.f.program.calls[i] == none and meta.eql(old, Known{});
                if (!same) try out.append(general, @intCast(i));
            }
        }.one);
        var out: ArrayList(u32) = .empty;
        for (differ.parts) |part| {
            for (part.items) |i| {
                const at = f.now(i);
                const new: Known = if (at) |id| .of(&f.input.functions.items[id], rows[i]) else .{};
                f.touched.set(i);
                // Whether a callee returns can decide what its caller offers to others.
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
        if (f.pieces == null) f.pieces = try .of(f.a, f.input);
        const own: Recipes = try .of(f.a, f.team, &part.module, &f.pieces.?, view.functions.items, null);
        defer own.deinit();
        for (ids, view.functions.items[0..ids.len]) |id, *x| {
            part.back(x);
            try f.program.tell(f.a, id, x, .{ .m = f.input, .known = f.known });
            f.since.set(f.program.at(id));
            try f.made.append(f.a, .{ .id = id, .function = x.* });
        }
        for (part.whole.items, own.keys, own.places, 0..) |id, key, places, i| {
            const at = if (id < f.input.functions.items.len) f.program.at(id) else continue;
            // Of the others only some are here with their bodies.
            if (i >= ids.len and key == recipes.unknown) continue;
            try f.made_from.put(f.a, at, .{
                .key = key,
                .places = .{ .callees = places.callees, .all = try f.a.dupe([2]u32, places.all) },
            });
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

    /// What an earlier program with the same functions would have to bring for this one to make none.
    fn say(f: *const Follow, made: usize) void {
        var code: usize = 0;
        var named: usize = 0;
        for (f.made.items[0..made]) |x| {
            const i = f.program.at(x.id);
            const g = f.program.groupOf(i) orelse continue;
            code += g.code.to - g.code.from;
            named += g.refs.to - g.refs.from + g.names.to - g.names.from + f.program.lists(i).?.callees.len;
        }
        std.debug.print("native follow made {d}, {d} bytes of code, {d} names\n", .{ made, code, named });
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

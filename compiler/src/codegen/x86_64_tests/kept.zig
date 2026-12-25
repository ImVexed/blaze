//! Edits of a program, each built from what the last build left and from nothing. BLAZE_SEED gives other programs.
const std = @import("std");
const t = std.testing;
const ssa = @import("../../ir/ssa/mod.zig");
const native = @import("../native.zig");
const x86 = @import("../x86_64.zig");
const Session = @import("../x86_64/kept.zig").Session;
const Target = @import("../executable.zig").Target;
const Team = @import("../../fast/team.zig").Team;
const WorkPool = @import("../../fast/work_pool.zig").WorkPool;
const Options = @import("../pack.zig").Options;
const Numbers = ssa.Numbers;
const gone = Numbers.gone;
const A = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Random = std.Random;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;

const signature = [_]ssa.IrType{ .ptr, .u64 };

/// Each edit of a `long` one makes it too long for the place of its call, or short enough again.
const Body = enum { sum, load, same, passes, expression, loop, long, calls, guarded, machine };
/// One function of the program, from which `Source.module` makes its body.
const Function = struct {
    body: Body,
    n: u32,
    to: [5]u32,
    hint: bool,
    cold: bool,
    names: std.EnumSet(enum { constant, global, thread, import, function }),

    fn random(r: Random, count: u32) Function {
        var f: Function = .{
            .body = r.enumValue(Body),
            .n = r.uintLessThan(u32, 50),
            .to = undefined,
            .hint = r.uintLessThan(u32, 3) != 0,
            .cold = r.uintLessThan(u32, 9) == 0,
            .names = .{ .bits = .{ .mask = r.int(u5) & r.int(u5) } },
        };
        for (&f.to) |*id| id.* = r.uintLessThan(u32, count);
        if (f.body == .machine and r.uintLessThan(u32, 4) != 0) f.body = .calls;
        return f;
    }

    /// A word of the constant with the same number. In those that are tables, one is behind the two slots of 4 bytes.
    /// An instruction never names the end of its object, which can be where another one begins.
    fn word(f: Function, i: usize, data: Data) u32 {
        return data.constants[i] + if (i % 4 == 0) 8 * (f.n % 2) else 0;
    }

    fn make(f: Function, a: A, i: usize, data: Data) !ssa.Function {
        if (f.body == .machine) {
            const code = try a.create(ssa.Machine);
            code.* = .{
                .code = "\xe8\x00\x00\x00\x00\x90\xc3",
                .alignment = 16,
                .refs = try a.dupe(ssa.Machine.Ref, &.{.{ .at = 1, .kind = .{ .call = data.functions[f.to[0]] } }}),
                .frame = 0,
            };
            return .{ .name = "", .machine = code, .ret_type = .void };
        }
        var b = try ssa.SsaBuilder.init(a, "", &signature, .u64);
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        const p = try b.param(0);
        var v = try b.param(1);
        // Without a constant that nothing reads: then a caller can pass its argument on.
        const n = if (f.body == .same or f.body == .passes) 0 else try b.constU64(f.n);
        switch (f.body) {
            .machine => unreachable,
            .sum => v = try b.add(v, n),
            .load => v = try b.load64(p, 8 * f.n),
            .same => {},
            .passes => v = try b.call(data.functions[f.to[0]], .u64, &.{ p, v }),
            .long => for (0..3 + 90 * (f.n % 2)) |k| {
                v = try b.bitXor(try b.mul(v, try b.load64(p, 8 * @as(u32, @intCast(k)))), n);
            },
            .expression => v = try b.bitXor(try b.mul(v, n), try b.load64(try b.strPtr(f.word(i, data), 8), 0)),
            .loop => {
                const head = try b.createBlock();
                const body = try b.createBlock();
                const exit = try b.createBlock();
                try b.writeVar(0, entry, try b.constU64(0));
                try b.jump(head);
                b.switchToBlock(head);
                const k = try b.readVar(0, head);
                try b.branch(try b.cmp(.cmp_ult, k, v), body, exit);
                b.switchToBlock(body);
                const place = try b.gep(p, k, 1);
                try b.store8(place, try b.add(try b.load8(place, 0), n), 0);
                try b.writeVar(0, body, try b.add(k, try b.constU64(1)));
                try b.jump(head);
                b.switchToBlock(exit);
            },
            .calls, .guarded => {
                for (f.to[0 .. 1 + f.n % f.to.len]) |id| v = try b.call(data.functions[id], .u64, &.{ p, v });
                if (f.names.contains(.constant)) v = try b.add(v, try b.load64(try b.strPtr(f.word(i, data), 8), 0));
                if (f.names.contains(.global)) v = try b.add(v, try b.load64(try b.globalAddr(data.globals[i]), 0));
                if (f.names.contains(.thread)) {
                    v = try b.add(v, try b.load64(try b.threadAddr(data.threads[f.to[1] % data.threads.len]), 0));
                }
                if (f.names.contains(.import)) {
                    v = try b.add(v, try b.load64(try b.externAddr(data.imports[f.to[2] % data.imports.len]), 0));
                }
                if (f.names.contains(.function)) {
                    v = try b.callIndirect(try b.fnPtr(data.functions[f.to[3]]), .u64, &.{ p, v });
                }
                if (f.body == .guarded) {
                    v = try b.call(data.functions[f.to[4]], .u64, &.{ p, v });
                    const normal = try b.createBlock();
                    const pad = try b.createBlock();
                    try b.unwind(normal, pad);
                    try b.sealBlock(normal);
                    try b.sealBlock(pad);
                    b.switchToBlock(pad);
                    try b.ret(try b.reinterpret(try b.caught(.cleanup), .u64));
                    b.switchToBlock(normal);
                }
            },
        }
        try b.ret(v);
        var out = try b.finish();
        out.attrs.inlining = if (f.hint) .hint else .auto;
        out.attrs.cold = f.cold;
        return out;
    }
};
/// By lasting number, the number or place in the module, or `gone`.
const Data = struct { functions: []u32, constants: []u32, globals: []u32, threads: []u32, imports: []u32 };

const Source = struct {
    a: A,
    /// By lasting number, as are the words. One that is not in `order` is gone.
    functions: ArrayList(Function) = .empty,
    /// What the constants, the globals and the tables have.
    words: ArrayList(u32) = .empty,
    /// The lasting numbers in the order of the module, of the functions and of the pieces of data.
    order: [2]ArrayList(u32) = @splat(.empty),
    imports: [4]u32 = .{ 0, 1, 2, 3 },
    threads: [3]u32 = .{ 0, 1, 2 },
    kind: Kind,

    /// Compiled C holds the data where it is. Nothing writes tables for landing pads on Windows yet.
    const Kind = enum { linux, linux_with_c, windows };
    /// These are named from elsewhere.
    const fixed = 8;

    fn init(a: A, r: Random, count: u32, kind: Kind) !Source {
        var s: Source = .{ .a = a, .kind = kind };
        for (0..count) |i| {
            try s.functions.append(a, .random(r, count));
            try s.words.append(a, r.uintLessThan(u32, count));
            for (&s.order) |*list| try list.append(a, @intCast(i));
        }
        return s;
    }

    fn of(a: A, functions: []const Function, kind: Kind) !Source {
        var s: Source = .{ .a = a, .kind = kind };
        for (functions, 0..) |f, i| {
            try s.functions.append(a, f);
            try s.words.append(a, 0);
            for (&s.order) |*list| try list.append(a, @intCast(i));
        }
        return s;
    }

    /// A function that is there.
    fn any(s: *const Source, r: Random) u32 {
        return s.order[0].items[r.uintLessThan(usize, s.order[0].items.len)];
    }

    fn new(s: *const Source, r: Random) Function {
        var f: Function = .random(r, 1);
        for (&f.to) |*id| id.* = s.any(r);
        return f;
    }

    fn edit(s: *Source, r: Random) void {
        const f = &s.functions.items[s.any(r)];
        switch (r.uintLessThan(u32, 9)) {
            0, 1 => f.n += 1,
            2 => f.hint = !f.hint,
            3 => f.cold = !f.cold,
            4, 5 => f.to[r.uintLessThan(usize, f.to.len)] = s.any(r),
            6 => f.names.toggleSet(.{ .bits = .{ .mask = @as(u5, 1) << r.uintLessThan(u3, 5) } }),
            7 => f.* = s.new(r),
            8 => s.words.items[s.any(r)] = s.any(r),
            else => unreachable,
        }
    }

    /// An edit after which a build from nothing gives other numbers.
    fn move(s: *Source, r: Random) !void {
        switch (r.uintLessThan(u32, 6)) {
            0, 1 => {
                const id: u32 = @intCast(s.functions.items.len);
                try s.functions.append(s.a, s.new(r));
                try s.words.append(s.a, s.any(r));
                s.functions.items[s.any(r)].to[0] = id;
                for (&s.order) |*list| try list.insert(s.a, r.uintLessThan(usize, list.items.len), id);
            },
            2 => {
                const id = s.any(r);
                if (id < fixed) return;
                for (&s.order) |*list| _ = list.orderedRemove(mem.findScalar(u32, list.items, id).?);
                for (s.functions.items) |*f| {
                    for (&f.to) |*to| {
                        if (to.* == id) to.* = s.any(r);
                    }
                }
                for (s.words.items) |*word| {
                    if (word.* == id) {
                        word.* = s.any(r);
                    }
                }
            },
            // It comes back.
            3 => for (0..s.functions.items.len) |id| if (mem.findScalar(u32, s.order[0].items, @intCast(id)) == null) {
                s.functions.items[s.any(r)].to[0] = @intCast(id);
                for (&s.order) |*list| try list.insert(s.a, r.uintLessThan(usize, list.items.len), @intCast(id));
                return;
            },
            4 => for (&s.order) |*list| {
                const id = list.orderedRemove(r.uintLessThan(usize, list.items.len));
                try list.insert(s.a, r.uintLessThan(usize, list.items.len), id);
            },
            5 => {
                r.shuffle(u32, &s.imports);
                r.shuffle(u32, &s.threads);
            },
            else => unreachable,
        }
    }

    fn module(s: *const Source, a: A) !ssa.Module {
        return (try s.build(a, s.order[0].items, s.order[1].items, s.imports, s.threads))[0];
    }

    /// The same program with the lasting numbers.
    fn lasting(s: *const Source, a: A) !struct { ssa.Module, Data } {
        const all = try a.alloc(u32, s.functions.items.len);
        for (all, 0..) |*to, i| to.* = @intCast(i);
        return s.build(a, all, all, .{ 0, 1, 2, 3 }, .{ 0, 1, 2 });
    }

    fn build(
        s: *const Source,
        a: A,
        functions: []const u32,
        pieces: []const u32,
        imports: [4]u32,
        threads: [3]u32,
    ) !struct { ssa.Module, Data } {
        const count = s.functions.items.len;
        const data: Data = .{
            .functions = try a.alloc(u32, count),
            .constants = try a.alloc(u32, count),
            .globals = try a.alloc(u32, count),
            .threads = try a.dupe(u32, &threads),
            .imports = try a.alloc(u32, imports.len),
        };
        for ([_][]u32{ data.functions, data.constants, data.globals }) |list| @memset(list, gone);
        for (functions, 0..) |id, i| data.functions[id] = @intCast(i);
        const entries = try a.alloc(u32, fixed);
        for (entries, 0..) |*to, id| to.* = data.functions[id];
        var m: ssa.Module = .{ .entries = entries, .personality = if (s.kind == .windows) null else data.functions[3] };
        for (imports, 0..) |id, i| {
            _ = try m.internExternSym(a, try std.fmt.allocPrint(a, "outside{d}", .{id}));
            data.imports[id] = @intCast(i);
        }
        const words = s.words.items;
        for (pieces) |i| {
            const word: u64 = words[i];
            // Some start with the addresses of functions.
            const table = if (i % 4 == 0)
                try m.addVtable(a, "", &.{ data.functions[words[i]], data.functions[words[words[i]]] })
            else
                null;
            const text = try m.addAlignedRodata(a, mem.asBytes(&word), 8);
            data.constants[i] = table orelse text;
            try m.pieces.append(a, .{
                .at = data.constants[i],
                .len = text + 8 - data.constants[i],
                .alignment = 8,
                .global = false,
            });
            data.globals[i] = try m.addGlobal(a, mem.asBytes(&word), 8);
            try m.pieces.append(a, .{ .at = data.globals[i], .len = 8, .alignment = 8, .global = true });
        }
        for (pieces) |i| {
            if (i % 3 == 0) try m.addDataPointer(a, .{ .at = data.globals[i], .target = switch (words[i] % 4) {
                0 => .{ .function = data.functions[words[i]] },
                1 => .{ .rodata = data.constants[i] },
                2 => .{ .global = data.globals[words[i]] },
                else => .{ .external = .{ .sym = data.imports[words[i] % imports.len], .distance = 0 } },
            } });
        }
        try m.definitions.append(a, .{
            .sym = data.imports[0],
            .at = .{ .code = .{ .function = data.functions[words[0]], .offset = 0 } },
        });
        try m.definitions.append(a, .{ .sym = data.imports[1], .at = .{ .global = data.globals[words[1]] } });
        const images = [_]ssa.ThreadImage{
            .{ .bytes = &@as([8]u8, @splat(1)), .alignment = 8 },
            .{ .bytes = &@as([16]u8, @splat(2)), .alignment = 16, .linked = true },
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8 },
        };
        var placed: [3]ssa.ThreadImage = undefined;
        for (threads, images) |at, image| placed[at] = image;
        try m.placeThreads(a, &placed);
        try m.addDataPointer(a, .{
            .at = m.threads.at + m.threads.offsets[threads[1]],
            .target = .{ .function = data.functions[words[2]] },
        });
        for (functions) |id| {
            var own = s.functions.items[id];
            if (own.body == .machine and s.kind != .linux_with_c or own.body == .guarded and s.kind == .windows) {
                own.body = .calls;
            }
            _ = try m.addFunction(a, try own.make(a, id, data));
        }
        return .{ m, data };
    }

    /// What the front end says of `module`: a row for each lasting number, and what the numbers are now.
    fn origin(s: *const Source, a: A, file: [32]u8, rows: *Rows) !@FieldType(Options, "origin") {
        const last, const from = try s.lasting(a);
        _, const to = try s.build(a, s.order[0].items, s.order[1].items, s.imports, s.threads);
        const all = try rows.of(a, &last);
        for (all, to.functions) |*row, at| {
            if (at == gone) {
                row.* = gone;
            }
        }
        const now = try a.create(Numbers);
        now.* = .{
            .functions = to.functions,
            .symbols = to.imports,
            .threads = to.threads,
            .rodata = undefined,
            .globals = undefined,
        };
        inline for (.{ "constants", "globals" }, .{ "rodata", "globals" }) |list, name| {
            var runs: ArrayList(ssa.numbers.Area.Run) = .empty;
            for (@field(from, list), @field(to, list), 0..) |at, new_at, i| {
                const len: u32 = if (list[0] == 'c' and i % 4 == 0) 16 else 8;
                try runs.append(a, .{ .from = at, .end = at + len, .to = new_at });
            }
            @field(now, name) = .{ .runs = runs.items };
        }
        const same = for ([_][]const u32{ to.functions, to.imports, to.threads, to.constants }, [_][]const u32{
            from.functions,
            from.imports,
            from.threads,
            from.constants,
        }) |x, y| {
            if (!mem.eql(u32, x, y)) break false;
        } else true;
        return .{ .file = file, .rows = all, .numbers = if (same) null else now };
    }
};

/// Stands for the front end, which gives a body the same row in each build.
const Rows = struct {
    known: std.AutoHashMapUnmanaged(u64, u32) = .empty,
    /// Some have none, as those that a build made after it wrote the first file.
    lacking: bool = false,

    fn of(rows: *Rows, a: A, m: *const ssa.Module) ![]u32 {
        const out = try a.alloc(u32, m.functions.items.len);
        for (out, m.functions.items) |*to, f| {
            if (f.machine != null) {
                to.* = std.math.maxInt(u32);
                continue;
            }
            // These come later, from the definition of the function.
            var body = f;
            body.attrs = .{};
            const slot = try rows.known.getOrPut(t.allocator, ssa.digest.of(&body));
            if (!slot.found_existing) slot.value_ptr.* = rows.known.count();
            to.* = if (rows.lacking and slot.value_ptr.* % 16 == 0) gone else slot.value_ptr.*;
        }
        return out;
    }
};

const Trial = struct {
    home: []const u8,
    target: Target,
    file: [32]u8 = @splat(1),
    team: Team = .{},

    fn options(x: *const Trial, a: A, source: *const Source, rows: *Rows) !Options {
        return .{ .name = "program", .origin = try source.origin(a, x.file, rows) };
    }

    fn follow(
        x: *const Trial,
        a: A,
        m: *const ssa.Module,
        now: Options,
    ) !?struct { image: native.executable.Image, kept: usize, made: usize } {
        var s = (try Session.init(
            a,
            t.io,
            x.home,
            now,
            @tagName(x.target),
            x.target.features(),
            m.personality != null,
        )).?;
        defer s.deinit();
        const mode: x86.CodegenMode = if (x.target == .x86_64_windows) .native_windows else .native;
        const made = try x86.follow(&s, a, x.team, m, mode, x.target.vectors()) orelse return null;
        const code = try x86.assemble(
            a,
            x.team,
            &made.module,
            &made.program,
            mode,
            if (made.moves) |*moves| moves else null,
        );
        return .{
            .kept = made.kept,
            .made = made.made,
            .image = if (x.target == .x86_64_windows) .{ .x86_64_windows = code } else .{ .x86_64_linux = code },
        };
    }
};

test "x86 a build that follows the last program gives the program of a build that made all" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage: heap.ArenaAllocator = .init(t.allocator);
    defer storage.deinit();
    const pool = try WorkPool.init(t.allocator, t.io, 3);
    defer pool.deinit();
    const seed = try ssa.testing.random.number("BLAZE_SEED") orelse 0;
    var followed: usize = 0;
    var most: usize = 0;
    for (std.enums.values(Source.Kind), 0..) |kind, k| {
        errdefer debug.print("seed {d}, {t}\n", .{ seed, kind });
        var random: Random.DefaultPrng = .init(3 *% seed +% k);
        const r = random.random();
        var source: Source = try .init(storage.allocator(), r, 300, kind);
        const home = try dir.dir.realPathFileAlloc(t.io, ".", storage.allocator());
        var rows: Rows = .{ .lacking = true };
        defer rows.known.deinit(t.allocator);
        var file: u8 = 1;
        for (0..80) |step| {
            errdefer debug.print("step {d}\n", .{step});
            var arena: heap.ArenaAllocator = .init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            // Another front end gives other rows, and the build after it goes on from what that one left.
            if (step % 11 == 10) {
                rows.known.clearRetainingCapacity();
                file += 1;
            }
            if (step != 0) {
                for (0..if (step % 13 == 12) 120 else 1 + r.uintLessThan(usize, 3)) |_| {
                    source.edit(r);
                    if (step > 5 and r.boolean()) try source.move(r);
                }
            }
            const m = try source.module(a);
            const trial: Trial = .{
                .home = home,
                .target = if (kind == .windows) .x86_64_windows else .x86_64_linux,
                .file = @splat(file),
                .team = if (step % 2 == 0) .{} else .{ .pool = pool },
            };
            var now = try trial.options(a, &source, &rows);
            // The front end writes its file again, in the same build.
            if (step % 11 == 5) {
                rows.known.clearRetainingCapacity();
                const before = now.origin.?;
                now = try trial.options(a, &source, &rows);
                file += 1;
                now.origin.?.file = @splat(file);
                now.origin.?.before = .{ .file = before.file, .rows = before.rows };
            }
            const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
            if (try trial.follow(a, &m, now)) |x| {
                followed += 1;
                most = @max(most, x.kept);
                try t.expectEqualSlices(u8, fresh, try x.image.link(a, 0, "program"));
                continue;
            }
            var hits: usize = 0;
            const all = try native.build(a, t.io, home, trial.target, &m, &hits, now);
            try t.expectEqualSlices(u8, fresh, try all.link(a, 0, "program"));
        }
    }
    // Most edits are small, so few builds are of all.
    errdefer debug.print("seed {d}: {d} builds followed, and one kept {d} functions\n", .{ seed, followed, most });
    try t.expect(followed > 200 and most > 10);
}

test "x86 a build knows its functions after the front end wrote its file again" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage: heap.ArenaAllocator = .init(t.allocator);
    defer storage.deinit();
    const a = storage.allocator();
    var random: Random.DefaultPrng = .init(try ssa.testing.random.number("BLAZE_SEED") orelse 0);
    const r = random.random();
    var source: Source = try .init(a, r, 300, .linux);
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var hits: usize = 0;
    var m = try source.module(a);
    _ = try native.build(a, t.io, trial.home, trial.target, &m, &hits, try trial.options(a, &source, &rows));
    var found: usize = 0;
    var anew: usize = 0;
    const steps = 24;
    for (0..steps) |step| {
        errdefer debug.print("step {d}\n", .{step});
        debug.print("STEP {d}\n", .{step});
        source.edit(r);
        // Then the second file has some too.
        if (step % 2 == 0) {
            m = try source.module(a);
            _ = (try trial.follow(a, &m, try trial.options(a, &source, &rows))).?;
            source.edit(r);
        }
        m = try source.module(a);
        const before = (try trial.options(a, &source, &rows)).origin.?;
        rows.known.clearRetainingCapacity();
        trial.file[0] += 1;
        var now = try trial.options(a, &source, &rows);
        now.origin.?.before = .{ .file = before.file, .rows = before.rows };
        // Without the third file nothing is found by what it was made from.
        const lost = step == steps - 1;
        if (lost) {
            var store = try dir.dir.openDir(t.io, ".blaze/store/program-1", .{ .iterate = true });
            defer store.close(t.io);
            var files = store.iterate();
            while (try files.next(t.io)) |x| {
                if (mem.endsWith(u8, x.name, ".recipes")) try store.deleteFile(t.io, x.name);
            }
        }
        const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
        const made = (try trial.follow(a, &m, now)).?;
        try t.expectEqualSlices(u8, fresh, try made.image.link(a, 0, "program"));
        now.origin.?.before = null;
        const again = (try trial.follow(a, &m, now)).?;
        try t.expectEqual(0, again.made);
        try t.expectEqualSlices(u8, fresh, try again.image.link(a, 0, "program"));
        if (lost) break;
        // What it kept and what it made can be found that way too, by one that has no files yet. Not all: after an
        // edit of a function that left nothing in a caller, that has its code still, and is made from something else.
        now.name = try std.fmt.allocPrint(a, "another {d}", .{step});
        now.origin.?.file[1] = 7;
        const other = (try trial.follow(a, &m, now)).?;
        if (other.made != 0) {
            debug.print("other made {d} kept {d}\n", .{ other.made, other.kept });
            for (source.functions.items, 0..) |f, i| debug.print("F {d} {t}/{d} {any} hint {} cold {} names {b}\n", .{ i, f.body, f.n, f.to, f.hint, f.cold, f.names.bits.mask });
        }
        found += other.kept;
        anew += other.made;
        try t.expectEqualSlices(u8, fresh, try other.image.link(a, 0, "program"));
    }
    errdefer debug.print("{d} found, {d} made again\n", .{ found, anew });
    try t.expect(found > 100 and 50 * anew < found);
}

test "x86 an edit is seen through a function that only passes its call on" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const none: Function = .{ .body = .calls, .n = 0, .to = @splat(1), .hint = false, .cold = false, .names = .{} };
    var functions: [10]Function = @splat(none);
    functions[1] = .{ .body = .passes, .n = 0, .to = @splat(2), .hint = true, .cold = false, .names = .{} };
    functions[2] = .{ .body = .same, .n = 7, .to = @splat(0), .hint = true, .cold = false, .names = .{} };
    var trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    // The caller changes too while the body in it is another one, which is then as it was at first.
    const Step = struct { body: Body, n: u32 };
    // The second time, the module has the functions the other way round.
    for (0..2) |k| {
        for ([_]Step{
            .{ .body = .same, .n = 0 }, .{ .body = .sum, .n = 0 },  .{ .body = .sum, .n = 5 },
            .{ .body = .same, .n = 5 }, .{ .body = .load, .n = 5 },
        }, 0..) |step, i| {
            trial.file = @splat(@intCast(k));
            functions[2].body = step.body;
            functions[0].n = step.n;
            const source: Source = try .of(a, &functions, .linux);
            if (k == 1) mem.reverse(u32, source.order[0].items);
            const m = try source.module(a);
            const now = try trial.options(a, &source, &rows);
            const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
            const image = if (i == 0)
                try native.build(a, t.io, trial.home, trial.target, &m, &hits, now)
            else
                (try trial.follow(a, &m, now)).?.image;
            try t.expectEqualSlices(u8, fresh, try image.link(a, 0, "program"));
        }
    }
}

test "x86 a build knows a caller by what a function without code of its own has in it now" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const fixed = Source.fixed;
    const first: Function = .{ .body = .calls, .n = 0, .to = @splat(fixed), .hint = false, .cold = false, .names = .{} };
    // Only the last two are not named from elsewhere.
    var functions: [fixed + 2]Function = @splat(first);
    functions[fixed] = .{ .body = .passes, .n = 0, .to = @splat(fixed + 1), .hint = true, .cold = false, .names = .{} };
    functions[fixed + 1] = .{ .body = .same, .n = 7, .to = @splat(0), .hint = true, .cold = false, .names = .{} };
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    for ([_]Body{ .same, .sum }) |body| {
        functions[fixed + 1].body = body;
        const source: Source = try .of(a, &functions, .linux);
        const m = try source.module(a);
        var now = try trial.options(a, &source, &rows);
        if (body == .same) {
            var hits: usize = 0;
            _ = try native.build(a, t.io, trial.home, trial.target, &m, &hits, now);
            continue;
        }
        try t.expectEqual(fixed, (try trial.follow(a, &m, now)).?.made);
        now.name = "another";
        now.origin.?.file = @splat(9);
        const other = (try trial.follow(a, &m, now)).?;
        try t.expectEqual(0, other.made);
        const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
        try t.expectEqualSlices(u8, fresh, try other.image.link(a, 0, "program"));
    }
}

test "x86 an edit that says that a function does not return is seen through its caller" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const most = @import("../../ir/opt.zig").max_calls;
    var functions: [most + 3]Function = @splat(.{
        .body = .long,
        .n = 1,
        .to = @splat(1),
        .hint = false,
        .cold = false,
        .names = .{},
    });
    functions[0].body = .calls;
    const source: Source = try .of(a, &functions, .linux);
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    // The second function calls one too many for a body that takes the place of a call, but for those that do not
    // return.
    for ([_]bool{ false, true, false }, 0..) |stops, i| {
        var m = try source.module(a);
        var b = try ssa.SsaBuilder.init(a, "", &signature, .u64);
        b.switchToBlock(try b.createBlock());
        const p = try b.param(0);
        var v = try b.param(1);
        for (2..functions.len) |id| v = try b.call(@intCast(id), .u64, &.{ p, v });
        try b.ret(v);
        const second = try b.finish();
        m.functions.items[1] = second;
        m.functions.items[1].attrs.inlining = .always;
        m.functions.items[2].attrs.noreturn_ = stops;
        var now = try trial.options(a, &source, &rows);
        now.origin.?.rows = try rows.of(a, &m);
        const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
        var hits: usize = 0;
        const image = if (i == 0)
            try native.build(a, t.io, trial.home, trial.target, &m, &hits, now)
        else
            (try trial.follow(a, &m, now)).?.image;
        try t.expectEqualSlices(u8, fresh, try image.link(a, 0, "program"));
    }
}

test "x86 a build finds no code that something it names would change" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const most = @import("../../ir/opt.zig").max_calls;
    // None is so short that it takes the place of a call.
    var functions: [most + 3]Function = @splat(.{
        .body = .long,
        .n = 1,
        .to = @splat(1),
        .hint = false,
        .cold = false,
        .names = .{},
    });
    // The first one has a landing pad for the second.
    functions[0].body = .guarded;
    const source: Source = try .of(a, &functions, .linux);
    const home = try dir.dir.realPathFileAlloc(t.io, ".", a);
    var file: [32]u8 = @splat(0);
    for (std.enums.values(enum { function, library })) |kind| {
        var before: []const u8 = "";
        for ([_]bool{ false, true, false }) |changed| {
            var m = try source.module(a);
            var b = try ssa.SsaBuilder.init(a, "", &signature, .u64);
            b.switchToBlock(try b.createBlock());
            const p = try b.param(0);
            var v = try b.param(1);
            switch (kind) {
                // One call too many for a body that takes the place of a call, but for those that do not return.
                .function => for (2..functions.len) |id| {
                    v = try b.call(@intCast(id), .u64, &.{ p, v });
                },
                .library => v = try b.callIndirect(try b.externAddr(0), .u64, &.{ p, v }),
            }
            try b.ret(v);
            const second = try b.finish();
            m.functions.items[1] = second;
            m.functions.items[1].attrs.inlining = .always;
            switch (kind) {
                .function => m.functions.items[2].attrs.noreturn_ = changed,
                // This one cannot unwind.
                .library => m.extern_syms.items[0] = try a.dupe(u8, if (changed) "malloc" else "other"),
            }
            // Nothing that the front end says is from the build before.
            file[0] += 1;
            const trial: Trial = .{ .home = home, .target = .x86_64_linux, .file = file };
            var rows: Rows = .{};
            defer rows.known.deinit(t.allocator);
            const now: Options = .{ .name = "program", .origin = .{ .file = file, .rows = try rows.of(a, &m) } };
            const image = try native.emit(a, trial.target, &m, .build);
            const code = image.x86_64_linux.bytes.items;
            try t.expect(!mem.eql(u8, before, code));
            before = code;
            const fresh = try image.link(a, 0, "program");
            var hits: usize = 0;
            const made = if (file[0] == 1)
                try native.build(a, t.io, home, trial.target, &m, &hits, now)
            else
                (try trial.follow(a, &m, now)).?.image;
            try t.expectEqualSlices(u8, fresh, try made.link(a, 0, "program"));
        }
    }
}

test "x86 a build finds the code of functions that got other numbers, also in another program" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage: heap.ArenaAllocator = .init(t.allocator);
    defer storage.deinit();
    const pool = try WorkPool.init(t.allocator, t.io, 3);
    defer pool.deinit();
    const seed = try ssa.testing.random.number("BLAZE_SEED") orelse 0;
    var found: usize = 0;
    var kept: usize = 0;
    for (std.enums.values(Source.Kind), 0..) |kind, k| {
        errdefer debug.print("seed {d}, {t}\n", .{ seed, kind });
        var random: Random.DefaultPrng = .init(5 *% seed +% k);
        const r = random.random();
        var source: Source = try .init(storage.allocator(), r, 300, kind);
        // These are named from elsewhere, so their own code names places inside a table.
        for ([_]usize{ 0, 4 }) |id| source.functions.items[id].body = .expression;
        const home = try dir.dir.realPathFileAlloc(t.io, ".", storage.allocator());
        for (0..40) |step| {
            errdefer debug.print("step {d}\n", .{step});
            var arena: heap.ArenaAllocator = .init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            for (0..r.uintLessThan(usize, 4)) |_| {
                source.edit(r);
                try source.move(r);
            }
            if (step % 9 == 0) for (&source.order) |*list| r.shuffle(u32, list.items);
            const m = try source.module(a);
            const trial: Trial = .{
                .home = home,
                .target = if (kind == .windows) .x86_64_windows else .x86_64_linux,
                .team = if (step % 2 == 0) .{} else .{ .pool = pool },
            };
            // Nothing that the front end says is from the build before.
            var rows: Rows = .{};
            defer rows.known.deinit(t.allocator);
            var now: Options = .{
                .name = if (step % 5 == 4) "another" else "program",
                .origin = .{ .file = @splat(@intCast(step)), .rows = try rows.of(a, &m) },
            };
            const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
            if (try trial.follow(a, &m, now)) |x| {
                found += 1;
                kept += x.kept;
                try t.expectEqualSlices(u8, fresh, try x.image.link(a, 0, "program"));
            } else {
                var hits: usize = 0;
                const all = try native.build(a, t.io, home, trial.target, &m, &hits, now);
                try t.expectEqualSlices(u8, fresh, try all.link(a, 0, "program"));
            }
            // Whatever this build made can be found too.
            now.origin.?.file[1] = 1;
            const again = (try trial.follow(a, &m, now)).?;
            try t.expectEqual(0, again.made);
            try t.expectEqualSlices(u8, fresh, try again.image.link(a, 0, "program"));
        }
    }
    errdefer debug.print("seed {d}: {d} builds found code, of {d} functions\n", .{ seed, found, kept });
    try t.expect(found > 100 and kept > 20 * found);
}

test "x86 a build follows no file that is damaged or of another target" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var random: Random.DefaultPrng = .init(0);
    var source: Source = try .init(a, random.random(), 200, .windows);
    for (source.functions.items[0..2]) |*f| f.body = .loop;
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    const first = try source.module(a);
    _ = try native.build(a, t.io, trial.home, trial.target, &first, &hits, try trial.options(a, &source, &rows));
    // Two functions that are in the program, one after the other, so that the second file matters.
    source.functions.items[0].n += 1;
    const second = try source.module(a);
    _ = (try trial.follow(a, &second, try trial.options(a, &source, &rows))).?;
    source.functions.items[1].n += 1;
    const m = try source.module(a);
    var now = try trial.options(a, &source, &rows);
    const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");

    const s = (try Session.init(a, t.io, trial.home, now, @tagName(trial.target), trial.target.features(), false)).?;
    var files: [3][]const u8 = undefined;
    for (s.paths, &files) |path, *file| file.* = try dir.dir.readFileAlloc(t.io, path, a, .unlimited);
    var refused: usize = 0;
    for (0..3) |n| {
        // Another front end asks for the third file.
        now.origin.?.file = @splat(if (n == 2) 2 else 1);
        for (0..120) |k| {
            const bad = try a.dupe(u8, files[n]);
            const at = if (k < 40) k * 8 else random.random().uintLessThan(usize, bad.len);
            bad[at] ^= @as(u8, 1) << random.random().int(u3);
            for (s.paths, files) |path, file| try dir.dir.writeFile(t.io, .{ .sub_path = path, .data = file });
            try dir.dir.writeFile(t.io, .{ .sub_path = s.paths[n], .data = if (k % 10 == 9) bad[0..at] else bad });
            errdefer debug.print("byte {d} of {d} in file {d}\n", .{ at, bad.len, n });
            if (try trial.follow(a, &m, now)) |x| {
                try t.expectEqual(1, n);
                try t.expectEqualSlices(u8, fresh, try x.image.link(a, 0, "program"));
            } else refused += 1;
        }
    }
    // Without the second file the first one is still good.
    try t.expectEqual(240, refused);

    for ([_]u8{ 2, 1 }) |file| {
        for (s.paths, files) |path, data| try dir.dir.writeFile(t.io, .{ .sub_path = path, .data = data });
        now.origin.?.file = @splat(file);
        try t.expectEqualSlices(u8, fresh, try (try trial.follow(a, &m, now)).?.image.link(a, 0, "program"));
    }
    var other = trial;
    other.target = .x86_64_windows;
    try t.expectEqual(null, try other.follow(a, &m, now));
}

test "x86 a build does not follow an edit after which a call does not fit its callee" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var functions: [8]Function = @splat(.{
        .body = .calls,
        .n = 0,
        .to = @splat(1),
        .hint = false,
        .cold = false,
        .names = .{},
    });
    functions[1].body = .loop;
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    const source: Source = try .of(a, &functions, .linux);
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    const first = try source.module(a);
    _ = try native.build(a, t.io, trial.home, trial.target, &first, &hits, try trial.options(a, &source, &rows));
    // Its callers say that it takes an address and an integer.
    var m = try source.module(a);
    var b = try ssa.SsaBuilder.init(a, "", &.{ .f64, .f64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    try b.ret(try b.reinterpret(p, .u64));
    const other = try b.finish();
    m.functions.items[1] = other;
    var now = try trial.options(a, &source, &rows);
    now.origin.?.rows = try rows.of(a, &m);
    try t.expectEqual(null, try trial.follow(a, &m, now));
    // A build of all says so, though the callee is small enough for the place of the call.
    try t.expectError(error.WrongAllocation, native.emit(a, trial.target, &m, .build));
}

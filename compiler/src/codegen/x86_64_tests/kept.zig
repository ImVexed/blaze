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
const A = std.mem.Allocator;

const signature = [_]ssa.IrType{ .ptr, .u64 };

const Body = enum { sum, load, same, passes, expression, loop, calls, guarded, machine };
/// One function of the program, from which `Source.module` makes its body.
const Function = struct {
    body: Body,
    n: u32,
    to: [5]u32,
    hint: bool,
    cold: bool,
    names: std.EnumSet(enum { constant, global, thread, import, function }),

    fn random(r: std.Random, count: u32) Function {
        var f: Function = .{ .body = r.enumValue(Body), .n = r.uintLessThan(u32, 50), .to = undefined, .hint = r.uintLessThan(u32, 3) != 0, .cold = r.uintLessThan(u32, 9) == 0, .names = .{ .bits = .{ .mask = r.int(u5) & r.int(u5) } } };
        for (&f.to) |*id| id.* = r.uintLessThan(u32, count);
        if (f.body == .machine and r.uintLessThan(u32, 4) != 0) f.body = .calls;
        return f;
    }

    fn make(f: Function, a: A, i: usize, data: Data) !ssa.Function {
        if (f.body == .machine) {
            const code = try a.create(ssa.Machine);
            code.* = .{ .code = "\xe8\x00\x00\x00\x00\x90\xc3", .alignment = 16, .refs = try a.dupe(ssa.Machine.Ref, &.{.{ .at = 1, .kind = .{ .call = f.to[0] } }}), .frame = 0 };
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
            .passes => v = try b.call(f.to[0], .u64, &.{ p, v }),
            .expression => v = try b.bitXor(try b.mul(v, n), try b.load64(p, 16)),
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
                for (f.to[0 .. 1 + f.n % f.to.len]) |id| v = try b.call(id, .u64, &.{ p, v });
                if (f.names.contains(.constant)) v = try b.add(v, try b.load64(try b.strPtr(data.constants[i], 8), 0));
                if (f.names.contains(.global)) v = try b.add(v, try b.load64(try b.globalAddr(data.globals[i]), 0));
                if (f.names.contains(.thread)) v = try b.add(v, try b.load64(try b.threadAddr(f.to[1] % data.threads), 0));
                if (f.names.contains(.import)) v = try b.add(v, try b.load64(try b.externAddr(f.to[2] % data.imports), 0));
                if (f.names.contains(.function)) v = try b.callIndirect(try b.fnPtr(f.to[3]), .u64, &.{ p, v });
                if (f.body == .guarded) {
                    v = try b.call(f.to[4], .u64, &.{ p, v });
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
const Data = struct { constants: []u32, globals: []u32, threads: u32, imports: u32 };

const Source = struct {
    functions: []Function,
    /// What the constants, the globals and the tables have.
    words: []u32,
    kind: Kind,

    /// Compiled C holds the data where it is. Nothing writes tables for landing pads on Windows yet.
    const Kind = enum { linux, linux_with_c, windows };

    fn init(a: A, r: std.Random, count: u32, kind: Kind) !Source {
        const s: Source = .{ .functions = try a.alloc(Function, count), .words = try a.alloc(u32, count), .kind = kind };
        for (s.functions) |*f| f.* = .random(r, count);
        for (s.words) |*x| x.* = r.uintLessThan(u32, count);
        return s;
    }

    fn edit(s: *Source, r: std.Random) void {
        const count: u32 = @intCast(s.functions.len);
        const f = &s.functions[r.uintLessThan(u32, count)];
        switch (r.uintLessThan(u32, 9)) {
            0, 1 => f.n += 1,
            2 => f.hint = !f.hint,
            3 => f.cold = !f.cold,
            4, 5 => f.to[r.uintLessThan(usize, f.to.len)] = r.uintLessThan(u32, count),
            6 => f.names.toggleSet(.{ .bits = .{ .mask = @as(u5, 1) << r.uintLessThan(u3, 5) } }),
            7 => f.* = .random(r, count),
            8 => s.words[r.uintLessThan(u32, count)] = r.uintLessThan(u32, count),
            else => unreachable,
        }
    }

    fn module(s: *const Source, a: A) !ssa.Module {
        const count: u32 = @intCast(s.functions.len);
        var m: ssa.Module = .{ .entries = try a.dupe(u32, &.{ 0, 1, 2, 3, 4, 5, 6, 7 }), .personality = if (s.kind == .windows) null else 3 };
        const data: Data = .{ .constants = try a.alloc(u32, count), .globals = try a.alloc(u32, count), .threads = 3, .imports = 4 };
        for (0..data.imports) |i| _ = try m.internExternSym(a, try std.fmt.allocPrint(a, "outside{d}", .{i}));
        for (s.words, data.constants, data.globals, 0..) |word, *constant, *global, i| {
            // Some start with the addresses of functions.
            const table = if (i % 4 == 0) try m.addVtable(a, "", &.{ word, (word + 1) % count }) else null;
            const text = try m.addAlignedRodata(a, std.mem.asBytes(&@as(u64, word)), 8);
            constant.* = table orelse text;
            try m.pieces.append(a, .{ .at = constant.*, .len = text + 8 - constant.*, .alignment = 8, .global = false });
            global.* = try m.addGlobal(a, std.mem.asBytes(&@as(u64, word)), 8);
            try m.pieces.append(a, .{ .at = global.*, .len = 8, .alignment = 8, .global = true });
            if (i % 3 == 0) try m.addDataPointer(a, .{ .at = global.*, .target = switch (word % 4) {
                0 => .{ .function = word },
                1 => .{ .rodata = constant.* },
                2 => .{ .global = data.globals[word % (i + 1)] },
                else => .{ .external = .{ .sym = word % data.imports, .distance = 0 } },
            } });
        }
        try m.definitions.append(a, .{ .sym = 0, .at = .{ .code = .{ .function = s.words[0], .offset = 0 } } });
        try m.definitions.append(a, .{ .sym = 1, .at = .{ .global = data.globals[s.words[1]] } });
        try m.placeThreads(a, &.{ .{ .bytes = &@as([8]u8, @splat(1)), .alignment = 8 }, .{ .bytes = &@as([16]u8, @splat(2)), .alignment = 16, .linked = true }, .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8 } });
        try m.addDataPointer(a, .{ .at = m.threads.at + m.threads.offsets[1], .target = .{ .function = s.words[2] } });
        for (s.functions, 0..) |f, i| {
            var own = f;
            if (f.body == .machine and s.kind != .linux_with_c or f.body == .guarded and s.kind == .windows) own.body = .calls;
            _ = try m.addFunction(a, try own.make(a, i, data));
        }
        return m;
    }
};

/// Stands for the front end, which gives a body the same row in each build.
const Rows = struct {
    known: std.AutoHashMapUnmanaged(u64, u32) = .empty,

    fn of(rows: *Rows, a: A, m: *const ssa.Module) ![]const u32 {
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
            to.* = slot.value_ptr.*;
        }
        return out;
    }
};

const Trial = struct {
    home: []const u8,
    target: Target,
    file: [32]u8 = @splat(1),
    team: Team = .{},

    fn options(x: *const Trial, rows: []const u32) Options {
        return .{ .name = "program", .origin = .{ .file = x.file, .rows = rows } };
    }

    fn follow(x: *const Trial, a: A, m: *const ssa.Module, rows: []const u32) !?struct { image: native.executable.Image, kept: usize } {
        var s = (try Session.init(a, t.io, x.home, x.options(rows), @tagName(x.target), x.target.features(), m.personality != null)).?;
        defer s.deinit();
        const mode: x86.CodegenMode = if (x.target == .x86_64_windows) .native_windows else .native;
        const made = try x86.follow(&s, a, x.team, m, mode, x.target.vectors()) orelse return null;
        const code = try x86.assemble(a, x.team, &made.module, &made.program, mode, if (made.moves) |*moves| moves else null);
        return .{ .kept = made.kept, .image = if (x.target == .x86_64_windows) .{ .x86_64_windows = code } else .{ .x86_64_linux = code } };
    }
};

test "x86 a build that follows the last program gives the program of a build that made all" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var storage: std.heap.ArenaAllocator = .init(t.allocator);
    defer storage.deinit();
    const pool = try WorkPool.init(t.allocator, t.io, 3);
    defer pool.deinit();
    const seed = try ssa.testing.random.number("BLAZE_SEED") orelse 0;
    var followed: usize = 0;
    var most: usize = 0;
    for (std.enums.values(Source.Kind), 0..) |kind, k| {
        errdefer std.debug.print("seed {d}, {t}\n", .{ seed, kind });
        var random: std.Random.DefaultPrng = .init(3 *% seed +% k);
        const r = random.random();
        var source: Source = try .init(storage.allocator(), r, 300, kind);
        const home = try dir.dir.realPathFileAlloc(t.io, ".", storage.allocator());
        var rows: Rows = .{};
        defer rows.known.deinit(t.allocator);
        for (0..40) |step| {
            errdefer std.debug.print("step {d}\n", .{step});
            var arena: std.heap.ArenaAllocator = .init(t.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            if (step != 0) for (0..if (step % 13 == 12) 120 else 1 + r.uintLessThan(usize, 3)) |_| source.edit(r);
            const m = try source.module(a);
            const trial: Trial = .{ .home = home, .target = if (kind == .windows) .x86_64_windows else .x86_64_linux, .team = if (step % 2 == 0) .{} else .{ .pool = pool } };
            const now = try rows.of(a, &m);
            const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
            if (try trial.follow(a, &m, now)) |x| {
                followed += 1;
                most = @max(most, x.kept);
                try t.expectEqualSlices(u8, fresh, try x.image.link(a, 0, "program"));
                continue;
            }
            var hits: usize = 0;
            const all = try native.build(a, t.io, home, trial.target, &m, &hits, trial.options(now));
            try t.expectEqualSlices(u8, fresh, try all.link(a, 0, "program"));
        }
    }
    // Most edits are small, so few builds are of all.
    errdefer std.debug.print("seed {d}: {d} builds followed, and one kept {d} functions\n", .{ seed, followed, most });
    try t.expect(followed > 80 and most > 10);
}

test "x86 an edit is seen through a function that only passes its call on" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const none: Function = .{ .body = .calls, .n = 0, .to = @splat(1), .hint = false, .cold = false, .names = .{} };
    var functions: [10]Function = @splat(none);
    var words: [functions.len]u32 = @splat(0);
    functions[1] = .{ .body = .passes, .n = 0, .to = @splat(2), .hint = true, .cold = false, .names = .{} };
    functions[2] = .{ .body = .same, .n = 7, .to = @splat(0), .hint = true, .cold = false, .names = .{} };
    const source: Source = .{ .functions = &functions, .words = &words, .kind = .linux };
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    // The caller changes too while the body in it is another one, which is then as it was at first.
    const Step = struct { body: Body, n: u32 };
    for ([_]Step{ .{ .body = .same, .n = 0 }, .{ .body = .sum, .n = 0 }, .{ .body = .sum, .n = 5 }, .{ .body = .same, .n = 5 }, .{ .body = .load, .n = 5 } }, 0..) |step, i| {
        functions[2].body = step.body;
        functions[0].n = step.n;
        const m = try source.module(a);
        const now = try rows.of(a, &m);
        const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");
        const image = if (i == 0) try native.build(a, t.io, trial.home, trial.target, &m, &hits, trial.options(now)) else (try trial.follow(a, &m, now)).?.image;
        try t.expectEqualSlices(u8, fresh, try image.link(a, 0, "program"));
    }
}

test "x86 a build follows no file that is damaged, of another front end or of another target" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var random: std.Random.DefaultPrng = .init(0);
    var source: Source = try .init(a, random.random(), 200, .windows);
    for (source.functions[0..2]) |*f| f.body = .loop;
    var trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    const first = try source.module(a);
    _ = try native.build(a, t.io, trial.home, trial.target, &first, &hits, trial.options(try rows.of(a, &first)));
    // Two functions that are in the program, one after the other, so that the second file matters.
    source.functions[0].n += 1;
    const second = try source.module(a);
    _ = (try trial.follow(a, &second, try rows.of(a, &second))).?;
    source.functions[1].n += 1;
    const m = try source.module(a);
    const now = try rows.of(a, &m);
    const fresh = try (try native.emit(a, trial.target, &m, .build)).link(a, 0, "program");

    const s = (try Session.init(a, t.io, trial.home, trial.options(now), @tagName(trial.target), trial.target.features(), false)).?;
    var files: [2][]const u8 = undefined;
    for (s.paths, &files) |path, *file| file.* = try dir.dir.readFileAlloc(t.io, path, a, .unlimited);
    var refused: usize = 0;
    for (0..2) |n| for (0..120) |k| {
        const bad = try a.dupe(u8, files[n]);
        const at = if (k < 40) k * 8 else random.random().uintLessThan(usize, bad.len);
        bad[at] ^= @as(u8, 1) << random.random().int(u3);
        try dir.dir.writeFile(t.io, .{ .sub_path = s.paths[n], .data = if (k % 10 == 9) bad[0..at] else bad });
        try dir.dir.writeFile(t.io, .{ .sub_path = s.paths[1 - n], .data = files[1 - n] });
        errdefer std.debug.print("byte {d} of {d} in file {d}\n", .{ at, bad.len, n });
        if (try trial.follow(a, &m, now)) |x| {
            try t.expectEqual(1, n);
            try t.expectEqualSlices(u8, fresh, try x.image.link(a, 0, "program"));
        } else refused += 1;
    };
    // Without the second file the first one is still good.
    try t.expectEqual(120, refused);

    for (s.paths, files) |path, file| try dir.dir.writeFile(t.io, .{ .sub_path = path, .data = file });
    var others: [2]Trial = @splat(trial);
    others[0].file = @splat(2);
    others[1].target = .x86_64_windows;
    for (others) |other| try t.expectEqual(null, try other.follow(a, &m, now));
    try t.expectEqualSlices(u8, fresh, try (try trial.follow(a, &m, now)).?.image.link(a, 0, "program"));
}

test "x86 a build does not follow an edit after which a call does not fit its callee" {
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var functions: [8]Function = @splat(.{ .body = .calls, .n = 0, .to = @splat(1), .hint = false, .cold = false, .names = .{} });
    functions[1].body = .loop;
    var words: [functions.len]u32 = @splat(0);
    const source: Source = .{ .functions = &functions, .words = &words, .kind = .linux };
    const trial: Trial = .{ .home = try dir.dir.realPathFileAlloc(t.io, ".", a), .target = .x86_64_linux };
    var rows: Rows = .{};
    defer rows.known.deinit(t.allocator);
    var hits: usize = 0;
    const first = try source.module(a);
    _ = try native.build(a, t.io, trial.home, trial.target, &first, &hits, trial.options(try rows.of(a, &first)));
    // Its callers say that it takes an address and an integer.
    var m = try source.module(a);
    var b = try ssa.SsaBuilder.init(a, "", &.{ .f64, .f64 }, .u64);
    b.switchToBlock(try b.createBlock());
    const p = try b.param(0);
    try b.ret(try b.reinterpret(p, .u64));
    const other = try b.finish();
    m.functions.items[1] = other;
    try t.expectEqual(null, try trial.follow(a, &m, try rows.of(a, &m)));
}

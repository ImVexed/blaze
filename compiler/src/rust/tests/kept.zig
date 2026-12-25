//! A build that takes instances from the last one gives the program that a build from nothing gives.
const std = @import("std");
const t = std.testing;
const check = @import("../check.zig");
const mono = @import("../mono/mod.zig");
const reuse = @import("../reuse.zig");
const Kept = @import("../kept.zig").Kept;
const Session = @import("../session.zig").Session;
const Def = @import("../ids.zig").Def;
const work = @import("../../fast/work_pool.zig");
const prelude = @import("programs.zig").items;
const codes = @import("../codes.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const Sink = @import("../../fast/sink.zig").Sink;
const Memory = @import("../../fast/sink.zig").Memory;
const A = std.mem.Allocator;
const S = []const u8;
const debug = std.debug;
const heap = std.heap;

/// Who writes the file of a build once more.
threadlocal var writers: []const *work.WorkPool = &.{};
/// Where a build that walks puts the code of its waves.
threadlocal var early: ?*Early = null;
threadlocal var text: S = "";

fn read(_: A, _: S) !S {
    return text;
}

/// A new file in memory while the program is walked.
const Early = struct {
    file: Memory,
    /// Instances of a wave.
    at_once: usize = 1,
    /// Waves that can be used from the file.
    room: usize = std.math.maxInt(usize),
    /// What the program uses of them.
    given: std.ArrayList(codes.Bytes) = .empty,

    fn interface(e: *Early) codes.Early {
        return .{ .of = e, .open = open, .map = map };
    }

    fn open(of: *anyopaque) ?Sink {
        const e: *Early = @ptrCast(@alignCast(of));
        return e.file.sink();
    }

    fn map(of: *anyopaque, at: u64, len: usize) ?codes.Bytes {
        const e: *Early = @ptrCast(@alignCast(of));
        if (e.given.items.len == e.room) return null;
        const out = e.file.a.alignedAlloc(u8, codes.aligned, len) catch return null;
        @memcpy(out, e.file.bytes.items[@intCast(at)..][0..len]);
        e.given.append(e.file.a, out) catch return null;
        return out;
    }

    fn has(e: *const Early, f: *const ssa.Function) bool {
        return for (e.given.items) |x| {
            if (@intFromPtr(f.insts.bytes) -% @intFromPtr(x.ptr) < x.len) break true;
        } else false;
    }
};

const Left = struct { checked: []align(16) const u8 = &.{}, instances: [2][]align(16) const u8 = @splat(&.{}) };
const Built = struct {
    code: S,
    /// The functions of which an instance was made, each once and in the order of their text.
    made: S,
    taken: usize,
    held: bool,
    /// How many instances of the last build could not be kept.
    lost: u32,
    left: Left,

    fn of(a: A, pool: *work.WorkPool, source: S, last: Left, verdict: enum { asked, known }) !Built {
        return build(a, pool, source, last, verdict == .known, .instances);
    }

    /// `through` and `direct`: `small` depends on two more crates, on the lower one only through the upper one or also
    /// itself. `omit_owners` and `omit_both` say nothing of the bodies in the program, and the second still has
    /// instances.
    const Mode = enum { instances, program_only, omit_owners, omit_both, through, direct };

    fn build(a: A, pool: *work.WorkPool, source: S, last: Left, known: bool, mode: Mode) !Built {
        var arena: heap.ArenaAllocator = .init(t.allocator);
        defer arena.deinit();
        const mem = arena.allocator();
        text = source;
        var s: Session = try .init(mem, &.{});
        const Dep = @import("../names/crate.zig").Dependency;
        var deps: []const Dep = &.{};
        if (mode == .through or mode == .direct) {
            const lower: Dep = .{
                .name = "lower",
                .crate = try s.add(.{
                    .symbols = s.symbols,
                    .id = @fromBackingInt(0),
                    .name = "lower",
                    .file = "lower.rs",
                    .read = read,
                    .source = "#![no_core]",
                    .edition = .rust2024,
                }),
            };
            const upper: Dep = .{
                .name = "upper",
                .crate = try s.add(.{
                    .symbols = s.symbols,
                    .id = @fromBackingInt(1),
                    .name = "upper",
                    .file = "upper.rs",
                    .read = read,
                    .source = "#![no_core]",
                    .edition = .rust2024,
                    .deps = try mem.dupe(Dep, &.{lower}),
                }),
            };
            deps = try mem.dupe(Dep, if (mode == .through) &.{upper} else &.{ upper, lower });
        }
        const c = try s.add(.{
            .symbols = s.symbols,
            .id = @fromBackingInt(if (deps.len == 0) 0 else 2),
            .name = "small",
            .file = "small.rs",
            .read = read,
            .edition = .rust2024,
            .deps = deps,
        });
        var db = try s.queries(@intCast(pool.threadCount()));
        var past: reuse.Past = .{ .key = @splat(7), .bytes = last.checked };
        const found = try check.program(
            mem,
            t.allocator,
            &db,
            &.{.{ .crate = c, .known = known }},
            .{ .pool = pool },
            if (known) null else &past,
            .graph,
            null,
        );
        for (found.faults) |f| debug.print("{t} {s}\n", .{ f.cause, f.reason });
        try t.expectEqual(0, found.status());
        // The program writes into them.
        var files: Kept.Files = undefined;
        for (&files, last.instances) |*to, from| to.* = @constCast(try aligned(mem, &.{from}));
        const kept = try Kept.open(mem, mem, t.allocator, &db, &past, @splat(9), files, .{ .pool = pool });
        defer kept.close();
        if (early) |e| {
            e.file, e.given = .{ .{ .a = mem }, .empty };
            kept.early, kept.at_once = .{ e.interface(), e.at_once };
        }
        const held = kept.proof != null;
        // No build turns the graph of an earlier one again.
        for ([_]?*const reuse.Reuse{ &kept.reuse, if (kept.since) |*since| since else null }) |x| {
            if (x) |r| {
                if (r.old.units.len != 0) try t.expect(r.old.offsets.len != 0);
            }
        }
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = if (mode != .program_only and mode != .omit_owners) try kept.keeper() else null,
        };
        errdefer debug.print("fault {?s}\n", .{product.fault});
        try mono.fromDatabase(mem, &db, c, pool, &product, null);
        kept.watch(if (mode == .omit_owners or mode == .omit_both) &.{} else product.owners);
        _ = try kept.finish(mem);
        var names: std.array_hash_map.String(void) = .empty;
        var taken: usize = 0;
        for (kept.used.items) |x| {
            if (x.from == .made) {
                const d = db.types.get(x.key).fn_def.def;
                try names.put(
                    mem,
                    if (c.column(d, .name) == .empty)
                        @tagName(c.column(d, .kind))
                    else
                        c.symbols.get(c.column(d, .name)),
                    {},
                );
            } else {
                taken += 1;
            }
        }
        var there: usize = 0;
        for (product.module.functions.items) |*f| {
            for (files) |file| {
                there += @intFromBool(f.insts.len != 0 and
                    @intFromPtr(f.insts.bytes) -% @intFromPtr(file.ptr) < file.len);
            }
        }
        // Nobody copies the body of one that is taken, or that this build made.
        try t.expectEqual(taken, there);
        for (kept.used.items) |x| if (x.from == .made) try t.expect(inPlace(&product, &x));
        std.mem.sort(S, names.keys(), {}, struct {
            fn before(_: void, x: S, y: S) bool {
                return std.mem.lessThan(u8, x, y);
            }
        }.before);
        const code = (try @import("../../codegen/x86_64.zig").compileModule(mem, &product.module, .native)).bytes.items;
        var left = last;
        if (past.left) |x| left.checked = try aligned(a, &.{x});
        // The code of each instance that this build made is where the file has it, and is nowhere else.
        if (early) |e| {
            if (e.given.items.len != 0 and e.room > e.given.items.len) {
                for (kept.used.items) |x| {
                    try t.expectEqual(x.from == .made, e.has(&product.module.functions.items[x.function]));
                }
            }
        }
        kept.at_once = 2;
        kept.tell();
        if (kept.choice()) |n| {
            if (try saved(a, mem, kept, n)) |bytes| {
                if (n == 0) left.instances[1] = &.{};
                left.instances[n] = bytes;
                // The same build writes it again: another one can have met more open goals on the way to an instance.
                for (writers) |other| {
                    for ([_]usize{ 1, 3, @import("../rows.zig").at_once }) |some| {
                        kept.at_once, kept.team = .{ some, .{ .pool = other } };
                        const more = (try saved(a, mem, kept, n)).?;
                        try t.expectEqualSlices(u8, Kept.Part.of(bytes).rows, Kept.Part.of(more).rows);
                    }
                }
            }
        }
        return .{
            .code = try a.dupe(u8, code),
            .made = try std.mem.join(a, " ", names.keys()),
            .taken = taken,
            .left = left,
            .held = held,
            .lost = kept.lost,
        };
    }

    fn saved(a: A, mem: A, kept: *Kept, n: u1) !?[]align(16) const u8 {
        var own: Memory = .{ .a = mem };
        const memory = if (early) |e| &e.file else &own;
        const left = try kept.save(mem, n, memory.sink()) orelse return null;
        try t.expect(!memory.failed and left.file == n);
        return try aligned(a, &.{memory.bytes.items});
    }

    fn inPlace(product: *const mono.Product, x: *const Kept.Used) bool {
        return product.module.functions.items[x.function].insts.bytes == x.record.result.code.?.function.insts.bytes;
    }

    fn aligned(a: A, parts: []const S) ![]align(16) const u8 {
        var n: usize = 0;
        for (parts) |p| n += p.len;
        const out = try a.alignedAlloc(u8, .@"16", n);
        n = 0;
        for (parts) |p| {
            @memcpy(out[n..][0..p.len], p);
            n += p.len;
        }
        return out;
    }
};

const program = prelude ++
    \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
    \\#[lang="unsize"] trait Unsize<T: ?Sized> {} #[lang="coerce_unsized"] trait CoerceUnsized<T> {}
    \\impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'a T {}
    \\trait Shape { fn area(&self) -> i32; fn twice(&self) -> i32 { self.area() + self.area() } }
    \\struct Square { side: i32 }
    \\struct Wide<T> { of: T }
    \\impl Shape for Square { fn area(&self) -> i32 { self.side } }
    \\impl<T: Shape> Shape for Wide<T> { fn area(&self) -> i32 { self.of.area() + STEP } }
    \\const STEP: i32 = 3;
    \\static TABLE: [i32; 2] = [5, 6];
    \\fn small(s: &Square) -> i32 { s.side }
    \\fn total<T: Shape>(s: T) -> i32 { s.twice() }
    \\fn apart(x: i32) -> i32 { let f = |y: i32| y + 1; f(x) }
    \\fn listed() -> i32 { let [_, b] = TABLE; b }
    \\fn dynamic(s: &dyn Shape) -> i32 { s.area() }
    \\fn start(x: i32) -> i32 { small(&Square { side: x }) + total(Wide { of: Square { side: x } }) + apart(x) + listed() + dynamic(&Square { side: x }) }
    \\
;

test "rust.kept an edit makes the instances that read what it changed, and the program is that of a build from nothing" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Built = try .of(a, lease.pool, program, .{}, .asked);
    try t.expectEqual(0, first.taken);
    try t.expect(first.left.instances[0].len != 0);
    // Where every verdict is known, no check asked anything before the instances do.
    const silent: Built = try .of(a, lease.pool, program, .{}, .known);
    try t.expectEqualSlices(u8, first.code, silent.code);
    const after: Built = try .of(a, lease.pool, program, silent.left, .known);
    try t.expectEqualSlices(u8, first.code, after.code);
    try t.expectEqualStrings("", after.made);
    // What is replaced, by what, and the functions of which an instance is made again. Whoever finds a method in an
    // impl reads which items it has.
    for ([_][3]S{
        .{ "fn small", "/// Said.\nfn small", "" },
        .{ "{ s.side }", "{ s.side + 1 }", "small" },
        .{ "y + 1", "y + 2", "apart closure" },
        .{ "i32 = 3", "i32 = 4", "area" },
        .{ "[5, 6]", "[5, 7]", "listed" },
        .{ "fn apart", "fn new() {}\nfn apart", "" },
        .{
            "impl Shape for Square { fn area(&self) -> i32 { self.side }",
            "impl Shape for Square { fn area(&self) -> i32 { self.side } fn twice(&self) -> i32 { 1 }",
            "area start total twice",
        },
        .{ "apart(x) +", "apart(x) + apart(2) +", "start" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, program, case[0]));
        const source = try std.mem.replaceOwned(u8, a, program, case[0], case[1]);
        const whole: Built = try .of(a, lease.pool, source, .{}, .asked);
        const again: Built = try .of(a, lease.pool, source, first.left, .asked);
        if (!std.mem.eql(u8, whole.code, first.code)) try t.expect(!again.held);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(case[2], again.made);
        try t.expect(again.taken != 0);
        const back: Built = try .of(a, lease.pool, program, again.left, .asked);
        try t.expectEqualSlices(u8, first.code, back.code);
    }
}

test "rust.kept the instances of a file are the same bytes however many threads write them" {
    const lease = try work.acquirePool(t.io, 4);
    defer lease.release();
    const two = try work.WorkPool.init(t.allocator, t.io, 2);
    defer two.deinit();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    writers = &.{ two, lease.pool };
    defer writers = &.{};
    const built: Built = try .of(arena.allocator(), lease.pool, program, .{}, .asked);
    try t.expect(Kept.Part.of(built.left.instances[0]).rows.len != 0);
}

test "rust.kept a build that puts its code into the file while it walks leaves the file and the program of one that does not" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const first: Built = try .of(a, lease.pool, program, .{}, .asked);
    const edited = try std.mem.replaceOwned(u8, a, program, "{ s.side }", "{ s.side + 1 }");
    const whole: Built = try .of(a, lease.pool, edited, .{}, .asked);
    for ([_]usize{ 1, 3, 1000 }) |at_once| {
        for ([_]usize{ 0, 1, 2, std.math.maxInt(usize) }) |room| {
            errdefer debug.print("{d} at once, {d} waves\n", .{ at_once, room });
            var e: Early = .{ .file = undefined, .at_once = at_once, .room = room };
            early = &e;
            defer early = null;
            const same: Built = try .of(a, lease.pool, program, .{}, .asked);
            // The program has fewer than 1000 instances.
            const least: usize = if (at_once == 1000) 0 else if (at_once == 1) 3 else 1;
            try t.expect(e.given.items.len >= @min(room, least) and (least != 0 or e.given.items.len == 0));
            try t.expectEqualSlices(u8, first.code, same.code);
            // Another build can have met more open goals on the way to an instance, which its row says.
            const one: Kept.Part = .of(first.left.instances[0]);
            const other: Kept.Part = .of(same.left.instances[0]);
            try t.expectEqualSlices(u8, one.code, other.code);
            try t.expectEqualSlices(codes.Extent, one.places, other.places);
            // The next one makes few, so it writes the second file, and at the end.
            const after: Built = try .of(a, lease.pool, edited, same.left, .asked);
            try t.expectEqual(0, e.given.items.len);
            try t.expectEqualSlices(u8, whole.code, after.code);
            try t.expectEqualStrings("small", after.made);
        }
    }
}

test "rust.kept two files are the program of one that was written at once" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const edited = try std.mem.replaceOwned(u8, a, program, "{ s.side }", "{ s.side + 1 }");
    const first: Built = try .of(a, lease.pool, program, .{}, .asked);
    const whole: Built = try .of(a, lease.pool, edited, .{}, .asked);
    const after: Built = try .of(a, lease.pool, edited, first.left, .asked);
    // The large file is still that of the first build.
    try t.expectEqual(first.left.instances[0].ptr, after.left.instances[0].ptr);
    try t.expect(after.left.instances[1].len != 0 and !after.held);
    var left = after.left;
    // What it is, whether it is the last one, and the functions of which an instance is made.
    for ([_]struct { S, S, bool }{
        .{ edited, whole.code, true },  .{ program, first.code, false }, .{ program, first.code, true },
        .{ edited, whole.code, false }, .{ edited, whole.code, true },
    }, 0..) |case, i| {
        errdefer debug.print("step {d}\n", .{i});
        const next: Built = try .of(a, lease.pool, case[0], left, .asked);
        try t.expectEqualSlices(u8, case[1], next.code);
        try t.expectEqual(case[2], next.held);
        try t.expectEqualStrings(if (i == 3) "small" else "", next.made);
        left = next.left;
    }
    // All that the second file has holds, and something that only the first has does not. What the program read says
    // so, and so do the instances by themselves.
    const both = try std.mem.replaceOwned(u8, a, edited, "= TABLE; b }", "= TABLE; b + 1 }");
    const fresh: Built = try .of(a, lease.pool, both, .{}, .asked);
    for ([_]Built.Mode{ .instances, .omit_both }) |mode| {
        const one: Built = try .build(a, lease.pool, program, .{}, false, mode);
        const two: Built = try .build(a, lease.pool, edited, one.left, false, mode);
        try t.expect((try Built.build(a, lease.pool, edited, two.left, false, mode)).held);
        const inside: Built = try .build(a, lease.pool, both, two.left, false, mode);
        try t.expectEqualSlices(u8, fresh.code, inside.code);
        try t.expectEqualStrings("listed", inside.made);
        try t.expect(!inside.held);
    }
    // Who writes the first file can end before the second one is gone. The rows that the second one names are then
    // others: `listed` is where `small` was, of which it says that nobody uses it.
    try t.expectEqual(1, std.mem.count(u8, edited, "{ small("));
    const turned = try std.mem.replaceOwned(u8, a, edited, "{ small(", "{ listed() + small(");
    const below: Built = try .build(
        a,
        lease.pool,
        edited,
        (try Built.build(a, lease.pool, program, .{}, false, .omit_both)).left,
        false,
        .omit_both,
    );
    const third: Built = try .build(a, lease.pool, turned, .{}, false, .omit_both);
    const torn: Left = .{
        .checked = third.left.checked,
        .instances = .{ third.left.instances[0], below.left.instances[1] },
    };
    const last = try std.mem.replaceOwned(u8, a, turned, "= TABLE; b }", "= TABLE; b + 1 }");
    for ([_]S{ program, edited, turned, last }, 0..) |source, n| {
        errdefer debug.print("source {d}\n", .{n});
        const next: Built = try .build(a, lease.pool, source, torn, false, .omit_both);
        try t.expectEqualSlices(u8, (try Built.of(a, lease.pool, source, .{}, .asked)).code, next.code);
        try t.expect(!next.held);
    }
}

test "rust.kept an instance that is taken still says what it does for each constant that a call passes" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = try std.mem.concat(a, u8, &.{
        try std.mem.replaceOwned(
            u8,
            a,
            program,
            "small(&Square { side: x }) +",
            "small(&Square { side: x }) + near() +",
        ),
        \\enum Way { Here, There }
        \\extern "C" { fn away(); }
        \\fn go(way: Way) { match way { Way::Here => {} Way::There => unsafe { away() } } }
        \\fn through(way: Way) { go(way) }
        \\#[blaze::limit(io)] fn near() -> i32 { through(Way::Here); 1 }
        \\
    });
    const first: Built = try .of(a, lease.pool, source, .{}, .asked);
    const edited = try std.mem.replaceOwned(u8, a, source, "{ s.side }", "{ s.side + 1 }");
    const again: Built = try .of(a, lease.pool, edited, first.left, .asked);
    try t.expectEqual(null, std.mem.find(u8, again.made, "through"));
    try t.expectEqualSlices(u8, (try Built.of(a, lease.pool, edited, .{}, .asked)).code, again.code);
    const far = try std.mem.replaceOwned(u8, a, source, "through(Way::Here)", "through(Way::There)");
    try t.expectError(error.EffectViolation, Built.of(a, lease.pool, far, first.left, .asked));
}

test "rust.kept an instance with the identity or the name of a type is kept until what names the type changes" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_intrinsic] const fn type_id<T: PointeeSized>() -> Id;
        \\#[rustc_intrinsic] const fn type_name<T: PointeeSized>() -> &'static str;
        \\#[rustc_intrinsic] const unsafe fn transmute<T, U>(x: T) -> U;
        \\struct Id { data: [*const (); 2] } struct Text { at: *const u8, len: usize }
        \\mod inner { pub struct Deep<T>(pub T); }
        \\use inner::Deep;
        \\struct One(i32); struct Two(i32);
        \\struct Of<T>(T); impl<T> Of<T> { const ID: u128 = unsafe { transmute(type_id::<T>()) }; }
        \\fn direct<T>() -> u128 { unsafe { transmute(type_id::<T>()) } }
        \\fn constant<T>() -> u128 { Of::<T>::ID }
        \\fn long<T>() -> usize { let text: Text = unsafe { transmute(type_name::<T>()) }; text.len }
        \\fn within<F>(_: &F) -> u128 { constant::<F>() }
        \\impl Two { fn near(&self) -> u128 { let f = |x: i32| x; within(&f) } }
        \\fn small(x: i32) -> i32 { x }
        \\fn start(x: i32) -> i32 { small(x) + long::<Deep<i32>>() as i32 + (direct::<Deep<One>>() + constant::<Deep<One>>() + Two(x).near()) as i32 }
        \\
    ;
    // What a crate depends on is a part of its identity.
    const through: Built = try .build(a, lease.pool, source, .{}, false, .through);
    const direct: Built = try .build(a, lease.pool, source, through.left, false, .direct);
    const afresh: Built = try .build(a, lease.pool, source, .{}, false, .direct);
    try t.expectEqualSlices(u8, afresh.code, direct.code);
    try t.expect(!std.mem.eql(u8, through.code, direct.code));
    const first: Built = try .of(a, lease.pool, source, .{}, .asked);
    for ([_][3]S{
        .{ "fn small", "/// Said.\nfn small", "" },
        .{ "-> i32 { x }", "-> i32 { x + 1 }", "small" },
        // An impl has no name, so its place among all of them is a part of what stands in it.
        .{ "impl Two", "impl One {} impl Two", "constant" },
        .{ "fn small", "struct Three; fn small", "constant" },
        .{ "Deep<T>(", "Deep<T = i32>(", "long start" },
        .{ "One(i32)", "One(i64)", "start" },
    }) |case| {
        errdefer debug.print("{s} -> {s}\n", .{ case[0], case[1] });
        try t.expectEqual(1, std.mem.count(u8, source, case[0]));
        const edited = try std.mem.replaceOwned(u8, a, source, case[0], case[1]);
        const whole: Built = try .of(a, lease.pool, edited, .{}, .asked);
        const again: Built = try .of(a, lease.pool, edited, first.left, .asked);
        try t.expectEqual(0, again.lost);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(case[2], again.made);
    }
}

test "rust.kept an instance that names a symbol is kept until who defines the symbol changes" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = prelude ++
        \\#[lang="copy"] trait Copy {} #[lang="drop"] trait Drop { fn drop(&mut self); }
        \\#[rustc_builtin_macro] macro_rules! global_asm { () => {} }
        \\extern "C" { fn near(x: i32) -> i32; fn far(x: i32) -> i32; }
        \\mod gives { #[unsafe(no_mangle)] extern "C" fn near(x: i32) -> i32 { x } }
        \\fn asks(x: i32) -> i32 { unsafe { near(x) } }
        \\fn leaves(x: i32) -> i32 { unsafe { far(x) } }
        \\fn apart(x: i32) -> i32 { x + 1 }
        \\fn start(x: i32) -> i32 { asks(x) + leaves(x) + apart(x) }
        \\const N: i32 = 3;
        \\
    ;
    const text_only = source ++ "global_asm!(\".globl far\", \"far:\", \"ret\");";
    const with_item = source ++ "global_asm!(\".globl far\", \"far:\", \"mov eax, {}\", \"ret\", const N);";
    for ([_]struct { S, S, S, S, u32 }{
        .{ source, "fn apart", "/// Said.\nfn apart", "", 0 },
        .{ source, "{ x + 1 }", "{ x + 2 }", "apart", 0 },
        // No record is of a function with the convention of C.
        .{ source, "-> i32 { x }", "-> i32 { x + 5 }", "", 0 },
        .{
            source,
            "fn apart",
            "mod also { #[unsafe(no_mangle)] extern \"C\" fn far(x: i32) -> i32 { x + 3 } } fn apart",
            "asks leaves",
            0,
        },
        .{ source, "#[unsafe(no_mangle)] extern", "extern", "asks leaves", 0 },
        .{ source, "fn apart", "fn other() {} fn apart", "", 0 },
        .{ source, source, text_only, "asks leaves", 0 },
        .{ text_only, "{ x + 1 }", "{ x + 2 }", "apart", 0 },
        .{ text_only, "\"ret\"", "\"nop\", \"ret\"", "asks leaves", 0 },
        .{ with_item, "N: i32 = 3", "N: i32 = 4", "asks leaves", 2 },
    }) |case| {
        const before, const from, const to, const made, const lost = case;
        errdefer debug.print("{s} -> {s}\n", .{ from, to });
        try t.expectEqual(1, std.mem.count(u8, before, from));
        const edited = try std.mem.replaceOwned(u8, a, before, from, to);
        const first: Built = try .of(a, lease.pool, before, .{}, .asked);
        const whole: Built = try .of(a, lease.pool, edited, .{}, .asked);
        const again: Built = try .of(a, lease.pool, edited, first.left, .asked);
        try t.expectEqual(lost, again.lost);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(made, again.made);
        const back: Built = try .of(a, lease.pool, before, again.left, .asked);
        try t.expectEqualSlices(u8, first.code, back.code);
    }
}

test "rust.mono native program reads reject a reached edit and expose a missing owner" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source = prelude ++
        "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop { fn drop(&mut self); }" ++
        "fn other(x:i32)->i32{x+3} fn start(x:i32)->i32{x+4}";
    // A private body has no instance row to invalidate the program for us.
    const first: Built = try .build(a, lease.pool, source, .{}, false, .program_only);
    const outside = try std.mem.replaceOwned(u8, a, source, "+3", "+77");
    const same: Built = try .build(a, lease.pool, outside, first.left, false, .program_only);
    try t.expect(same.held);
    try t.expectEqualSlices(u8, first.code, same.code);
    const inside = try std.mem.replaceOwned(u8, a, source, "+4", "+8");
    const changed: Built = try .build(a, lease.pool, inside, first.left, false, .program_only);
    try t.expect(!changed.held);
    const broken: Built = try .build(a, lease.pool, source, .{}, false, .omit_owners);
    const missed: Built = try .build(a, lease.pool, inside, broken.left, false, .program_only);
    try t.expect(missed.held and !std.mem.eql(u8, broken.code, missed.code));
}

test "rust.mono native two programs share a new instance and save its original reads" {
    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    const pool = lease.pool;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    text = program;
    var s: Session = try .init(a, &.{});
    const c = try s.add(.{
        .symbols = s.symbols,
        .id = @fromBackingInt(0),
        .name = "small",
        .file = "small.rs",
        .read = read,
        .edition = .rust2024,
    });
    var db = try s.queries(@intCast(pool.threadCount()));
    var past: reuse.Past = .{ .key = @splat(7) };
    const found = try check.program(
        a,
        t.allocator,
        &db,
        &.{.{ .crate = c, .known = false }},
        .{ .pool = pool },
        &past,
        .graph,
        null,
    );
    try t.expectEqual(0, found.status());
    var shared: Kept.Shared = .{};
    var last: Left = .{};
    for (0..2) |i| {
        const k = try Kept.open(a, a, t.allocator, &db, &past, @splat(9), @splat(&.{}), .{ .pool = pool });
        defer k.close();
        shared.join(k, .{ .panic = try c.options.panics(), .target = null, .code = true });
        var product: mono.Product = .{
            .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            .kept = try k.keeper(),
        };
        try mono.fromDatabase(a, &db, c, pool, &product, null);
        k.watch(product.owners);
        try t.expect(k.used.items.len > 0);
        for (k.used.items) |x| {
            try t.expectEqual(i == 1, x.from.made.lane < past.lanes.len);
            // The next program has other numbers.
            try t.expectEqual(i == 0, Built.inPlace(&product, &x));
        }
        past.known = try k.known();
        past.lanes = try k.finish(a);
        if (i == 1) last.instances[0] = (try Built.saved(a, a, k, 0)).?;
    }
    const edited = try std.mem.replaceOwned(u8, a, program, "i32 = 3", "i32 = 4");
    const after: Built = try .of(a, pool, edited, last, .asked);
    const fresh: Built = try .of(a, pool, edited, .{}, .asked);
    try t.expectEqualStrings("area", after.made);
    try t.expectEqualSlices(u8, fresh.code, after.code);
}

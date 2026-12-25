const std = @import("std");
const general = @import("../../fast/general.zig").general;
const Allocator = std.mem.Allocator;
const ssa = @import("../../ir/ssa/mod.zig");
const common = @import("../common.zig");
const saved = @import("../native_store.zig");
const tables = @import("../unwind_tables.zig");
const work_pool = @import("../../fast/work_pool.zig");
const Team = @import("../../fast/team.zig").Team;
const Bodies = @import("../bodies.zig").Bodies;
const decode = @import("regalloc_decode.zig");
const Moves = @import("../../ir/opt.zig").reached.Moves;
const program = @import("program.zig");
const Program = program.Program;
const x86 = @import("../x86_64.zig");
const CodegenMode = x86.CodegenMode;
const frequency = ssa.frequency;
const explain = @import("../../ir/explain.zig");
const ArrayList = std.ArrayList;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const math = std.math;
const mem = std.mem;
pub const Mode = CodegenMode;
const CodegenError = x86.CodegenError;

pub const CompiledModule = struct {
    bytes: ArrayListUnmanaged(u8) = .empty,
    code_len: u32 = 0,
    fn_byte_offsets: ArrayListUnmanaged(u32) = .empty,
    fn_byte_lens: ArrayListUnmanaged(u32) = .empty,
    fn_frame_sizes: ArrayListUnmanaged(u32) = .empty,
    /// One for each function, or none at all. The caller keeps them.
    names: []const []const u8 = &.{},
    /// The libraries of Linux that the image loads besides the C library's and those of `libraries`. The caller keeps
    /// them.
    needed: []const common.Needed = &.{},
    /// What the image loads besides what its imports name: paths for macOS, and for Linux files of
    /// `fast/system_libraries.zig`, of which it names those that it uses. The caller keeps them.
    libraries: []const []const u8 = &.{},
    // Embedders can supply borrowed initializers for externally laid out globals.
    globals: []const u8 = &.{},
    globals_alignment: u32 = 1,
    owned_globals: []u8 = &.{},
    threads: ssa.Threads = .{},
    sections: []const ssa.Section = &.{},
    global_patches: ArrayListUnmanaged(common.GlobalPatch) = .empty,
    extern_patches: ArrayListUnmanaged(common.ExternPatch) = .empty,
    extern_syms: ArrayListUnmanaged([]u8) = .empty,
    fields: ArrayList(ssa.Machine.Field) = .empty,
    failed_field: ?*?ssa.Machine.Field.Origin = null,
    data_pointers: []const common.DataPointer = &.{},
    unwind: tables.Tables = .{},

    pub fn deinit(self: *CompiledModule, a: Allocator) void {
        a.free(self.owned_globals);
        a.free(self.data_pointers);
        self.fields.deinit(a);
        a.free(self.unwind.entries);
        a.free(self.threads.offsets);
        ssa.Section.free(self.sections, a);
        self.global_patches.deinit(a);
        self.extern_patches.deinit(a);
        for (self.extern_syms.items) |name| a.free(name);
        self.extern_syms.deinit(a);
        self.bytes.deinit(a);
        self.fn_byte_offsets.deinit(a);
        self.fn_byte_lens.deinit(a);
        self.fn_frame_sizes.deinit(a);
        self.* = .{};
    }

    pub fn asBytes(self: *const CompiledModule) []const u8 {
        return self.bytes.items;
    }

    pub fn functionBytes(self: *const CompiledModule, id: ssa.FnId) []const u8 {
        return self.bytes.items[self.fn_byte_offsets.items[id]..][0..self.fn_byte_lens.items[id]];
    }
};

/// The bytes that the address of a thread-local takes, whatever the system: Windows needs all of them.
/// The code there may change rcx and the flags, and leaves the address in rax.
pub const thread_site = 26;
const thread_lost: u32 = (1 << 0) | (1 << 1);

pub fn fullCallerSaved(mode: CodegenMode) u32 {
    return ssa.convention.of(if (mode == .native_windows) .win64 else .sysv).clobbers.gp;
}

const Bytes = ArrayListUnmanaged(u8);
// The patch index counts output elements (bytes here, u32 words on Arm).
// For rel32 it names the first byte of the displacement, for a thread-local the first byte of `thread_site`.
pub const Relocation = union(enum) {
    call: common.CallPatch,
    function: common.FnAddrPatch,
    data: common.RodataPatch,
    global: common.GlobalPatch,
    external: common.ExternPatch,
};

pub fn patch(b: *Bytes, end: usize, target: usize) CodegenError!void {
    if (end < 4) return error.BranchOutOfRange;
    try point(b.items, end - 4, 0, target);
}

/// Writes the distance at `at` in `code`, which starts at `start` in the image. x86 measures it from the end of the
/// instruction, and these four bytes are its last.
fn point(code: []u8, at: usize, start: usize, target: usize) CodegenError!void {
    if (at > code.len or code.len - at < 4) return error.BranchOutOfRange;
    const delta = @as(i128, target) - @as(i128, start + at + 4);
    const rel = math.cast(i32, delta) orelse return error.BranchOutOfRange;
    mem.writeInt(i32, code[at..][0..4], rel, .little);
}

pub const FunctionCode = struct {
    bytes: Bytes = .empty,
    refs: ArrayListUnmanaged(Relocation) = .empty,
    landings: ArrayListUnmanaged(common.Landing) = .empty,
    frame: CodegenError!u32 = undefined,
    unwinding: ?tables.Frame = null,

    pub const Saved = struct {
        bytes: []u8,
        refs: []Relocation,
        landings: []common.Landing,
        frame: u32,
        unwinding: ?saved.Frame,

        pub fn rebind(x: Saved, callees: common.Callees) bool {
            for (x.refs) |*ref| {
                if (ref.* == .call and !ref.call.rebind(callees)) return false;
            }
            return true;
        }
    };

    pub fn deinit(r: *FunctionCode, a: Allocator) void {
        r.bytes.deinit(a);
        r.refs.deinit(a);
        r.landings.deinit(a);
    }

    pub fn place(r: *FunctionCode, callees: common.Callees) void {
        for (r.refs.items) |*ref| if (ref.* == .call) ref.call.settle(callees);
    }

    pub fn save(r: *const FunctionCode, size: u32) Saved {
        return .{
            .bytes = r.bytes.items,
            .refs = r.refs.items,
            .landings = r.landings.items,
            .frame = size,
            .unwinding = saved.Frame.of(&r.unwinding),
        };
    }

    pub fn restore(r: *FunctionCode, x: Saved) void {
        r.* = .{
            .bytes = .fromOwnedSlice(x.bytes),
            .refs = .fromOwnedSlice(x.refs),
            .landings = .fromOwnedSlice(x.landings),
            .frame = x.frame,
            .unwinding = if (x.unwinding) |u| u.unpack() else null,
        };
    }

    /// The registers that this body loses for its caller, if it calls nothing.
    fn summarize(r: *const FunctionCode, full_mask: u32) u32 {
        // A return through a landing pad passed the unwinder, which keeps no volatile registers.
        if (r.bytes.items.len == 0 or r.landings.items.len != 0) return full_mask;
        for (r.refs.items) |ref| {
            if (ref == .external) return full_mask;
        }
        var mask = decode.clobberMask(r.bytes.items, r.refs.items, full_mask);
        for (r.refs.items) |ref| switch (ref) {
            .call => return full_mask,
            .global => |p| if (p.target == .thread) {
                mask |= thread_lost;
            } else {
                mask |= @as(u32, 1) << p.rd;
            },
            inline .function, .data => |p| mask |= @as(u32, 1) << p.rd,
            .external => unreachable,
        };
        return mask & full_mask;
    }
};

const CpuFeatures = @import("../../cpu_features.zig").CpuFeatures;

pub const CompileFn = *const fn (
    Allocator,
    *const ssa.Function,
    CodegenMode,
    ?[]const u32,
    CpuFeatures,
    *FunctionCode,
    ?*explain.Trace,
) CodegenError!u32;

/// Makes the code of each group of functions once.
const Batch = struct {
    module: *const ssa.Module,
    bodies: Bodies,
    mode: CodegenMode,
    cpu: CpuFeatures,
    /// By group.
    results: []FunctionCode,
    order: []u32,
    lower: CompileFn,
    /// By function, what a call of it loses.
    masks: ?[]const u32,
    store: ?*saved.Store,
    /// Of the results.
    backing: Allocator,

    fn function(self: *const Batch, group: usize) *const ssa.Function {
        return &self.module.functions.items[self.bodies.first[group]];
    }

    fn heavier(self: *const Batch, i: u32, j: u32) bool {
        return self.function(i).insts.len > self.function(j).insts.len;
    }

    /// Makes the code of the groups in `order`.
    fn all(self: *const Batch, team: Team) void {
        mem.sortUnstable(u32, self.order, self, heavier);
        team.few(self.order.len, self, run);
    }

    fn run(self: *const Batch, _: usize, job: usize) void {
        const group = self.order[job];
        const result = &self.results[group];
        self.emit(group, result) catch |err| {
            result.frame = err;
        };
    }

    fn emit(self: *const Batch, group: usize, result: *FunctionCode) CodegenError!void {
        const f = self.function(group);
        if (self.store) |store| {
            var callees: common.Callees = .{};
            defer callees.deinit(general);
            try callees.read(general, f);
            if (try store.take(self.backing, group, f, callees, self.masks, result)) return;
        }
        return lowerInto(
            self.backing,
            self.module,
            f,
            self.mode,
            self.masks,
            self.cpu,
            self.lower,
            result,
            explain.Trace.get(self.module, self.bodies.first[group]),
        );
    }
};

fn leaf(f: *const ssa.Function) bool {
    for (f.insts.items(.op)) |op| if (op == .call or op == .call_indirect) return false;
    return true;
}

/// Makes the code of one function of `m`. `a` can be used by many threads if they do this at once.
pub fn lowerInto(
    a: Allocator,
    m: *const ssa.Module,
    f: *const ssa.Function,
    mode: CodegenMode,
    masks: ?[]const u32,
    cpu: CpuFeatures,
    lower: CompileFn,
    result: *FunctionCode,
    trace: ?*explain.Trace,
) CodegenError!void {
    result.frame = try lower(a, f, mode, masks, cpu, result, trace);
    // Compiled C has no instructions here, and names its callees by their numbers.
    if (f.machine == null) {
        var callees: common.Callees = .{};
        defer callees.deinit(general);
        try callees.read(general, f);
        result.place(callees);
    }
    // Windows raises structured exceptions, for which nothing writes tables yet.
    if (result.landings.items.len != 0 and (m.personality == null or mode != .native)) return error.NoUnwindTables;
}

/// Puts the code of the functions into the image. Each part is some neighbours, and what it finds goes behind that of
/// the part before it, so the order of the workers does not matter.
const Placement = struct {
    program: *const Program,
    /// Null if the module's data lies where the code says.
    moves: ?*const Moves,
    image: *CompiledModule,
    parts: []Part,

    const together = 2048;
    const Part = struct {
        globals: ArrayList(common.GlobalPatch) = .empty,
        externs: ArrayList(common.ExternPatch) = .empty,
        unwind: ArrayList(tables.Function) = .empty,
        failure: ?CodegenError = null,
    };

    fn init(a: Allocator, p: *const Program, moves: ?*const Moves, image: *CompiledModule) Allocator.Error!Placement {
        const parts = try a.alloc(
            Part,
            math.divCeil(usize, image.fn_byte_offsets.items.len, together) catch unreachable,
        );
        @memset(parts, .{});
        return .{ .program = p, .moves = moves, .image = image, .parts = parts };
    }

    fn deinit(self: *const Placement, a: Allocator) void {
        for (self.parts) |*part| {
            part.globals.deinit(general);
            part.externs.deinit(general);
            part.unwind.deinit(general);
        }
        a.free(self.parts);
    }

    fn all(self: *const Placement, team: Team) CodegenError!void {
        team.few(self.parts.len, self, run);
        for (self.parts) |part| if (part.failure) |err| return err;
    }

    fn run(self: *const Placement, _: usize, at: usize) void {
        const start = at * together;
        const part = &self.parts[at];
        for (start..@min(start + together, self.image.fn_byte_offsets.items.len)) |i| self.put(part, i) catch |err| {
            part.failure = err;
            return;
        };
    }

    fn put(self: *const Placement, part: *Part, i: usize) CodegenError!void {
        const p = self.program;
        const group = p.groupOf(p.at(i)) orelse return;
        const starts = self.image.fn_byte_offsets.items;
        const code = p.code.of(group.code);
        const start = starts[i];
        const before = if (i == 0) 0 else starts[i - 1] + self.image.fn_byte_lens.items[i - 1];
        @memset(self.image.bytes.items[before..start], 0x90); // NOP
        @memcpy(self.image.bytes.items[start..][0..code.len], code);
        try self.link(part, i, group, self.image.bytes.items[start..][0..code.len]);
        if (code.len != 0) try part.unwind.append(general, .{
            .start = start,
            .end = start + @as(u32, @intCast(code.len)),
            .frame = if (group.unwinding == program.none) null else &p.frames.from(group.unwinding)[0],
            .landings = p.landings.of(group.landings),
        });
    }

    fn link(self: *const Placement, part: *Part, i: usize, group: *const program.Group, code: []u8) CodegenError!void {
        const p = self.program;
        const starts = self.image.fn_byte_offsets.items;
        const start = starts[i];
        const callees = if (p.lists(p.at(i))) |x| x.callees else &.{};
        const numbers = if (group.machine != 0) null else p.numbers;
        for (p.refs.of(group.refs)) |ref| switch (ref.kind) {
            .call => {
                const callee: program.Ref = .{ .kind = .function, .value = callees[ref.value] };
                const to = callee.now(numbers) orelse return error.UnsupportedOp;
                if (to >= starts.len) return error.UnsupportedOp;
                try point(code, ref.at, start, starts[to]);
            },
            .function => {
                const to = ref.now(numbers) orelse return error.UnsupportedOp;
                if (to >= starts.len) return error.UnsupportedOp;
                point(code, ref.at, start, starts[to]) catch return error.RipOutOfRange;
            },
            .constant => {
                const offset = try self.now(.constant, ref, numbers);
                if (offset > self.image.bytes.items.len - self.image.code_len) return error.RipOutOfRange;
                point(code, ref.at, start, @as(usize, self.image.code_len) + offset) catch return error.RipOutOfRange;
            },
            .global => try part.globals.append(general, .{
                .word_idx = start + ref.at,
                .target = .{ .global = try self.now(.global, ref, numbers) },
                .rd = 0,
            }),
            .thread => try part.globals.append(general, .{
                .word_idx = start + ref.at,
                .target = .{ .thread = try self.now(.thread, ref, numbers) },
                .rd = 0,
            }),
            .import => {
                const sym = try self.now(.import, ref, numbers);
                if (sym >= self.image.extern_syms.items.len) return error.UnsupportedOp;
                try part.externs.append(general, .{ .word_idx = start + ref.at, .sym_id = sym, .rd = 0 });
            },
        };
    }

    fn now(
        self: *const Placement,
        what: Moves.What,
        ref: program.Ref,
        numbers: ?*const ssa.numbers.Both,
    ) error{UnsupportedOp}!u32 {
        const value = ref.now(numbers) orelse return error.UnsupportedOp;
        return if (self.moves) |x| x.of(what, value) else value;
    }
};

/// C code reaches an import through its slot. What the program defines itself after that has none, so the instruction
/// before the distance at `at` goes to the thing itself. One that did so already stays.
fn direct(bytes: []u8, at: u32) void {
    if (at < 2) return;
    const before = bytes[at - 2 ..][0..2];
    if (mem.eql(u8, before, "\xff\x15")) {
        before.* = .{ 0x67, 0xE8 };
    } else if (mem.eql(u8, before, "\xff\x25")) {
        before.* = .{ 0x90, 0xE9 };
    } else if (before[0] == 0x8B and before[1] & 0xC7 == 5) before[0] = 0x8D;
}

/// Makes the references to what the module itself defines direct: `mov rax, [rip + slot]` becomes a `lea`, and
/// `call [rip + slot]` a call with a prefix that means nothing to it.
fn settle(out: *CompiledModule, a: Allocator, settled: common.Settled) CodegenError!void {
    var kept: usize = 0;
    for (out.extern_patches.items) |p| {
        const place = settled.places[p.sym_id];
        if (place == .import) {
            out.extern_patches.items[kept] = p;
            out.extern_patches.items[kept].sym_id = place.import;
            kept += 1;
            continue;
        }
        if (p.word_idx < 3) return error.UnsupportedOp;
        const before = out.bytes.items[p.word_idx - 3 ..][0..3];
        const called = before[1] == 0xFF and before[2] == 0x15;
        if (called and place == .code) {
            before[1..3].* = .{ 0x67, 0xE8 };
        } else if (!called and mem.eql(u8, before, "\x48\x8b\x05")) {
            before[1] = 0x8D;
        } else return error.UnsupportedOp;
        switch (place) {
            .import => unreachable,
            .code => |at| patch(&out.bytes, p.word_idx + 4, at) catch return error.RipOutOfRange,
            .global => |at| try out.global_patches.append(a, .{
                .word_idx = p.word_idx,
                .target = .{ .global = at },
                .rd = 0,
            }),
        }
    }
    out.extern_patches.items.len = kept;
}

/// What a build knows of the module besides its functions.
pub const With = struct {
    /// Where its data lies now, if the functions still say where it lay before.
    moves: ?*const Moves = null,
    /// Keeps the program for the next build.
    keep: ?struct { of: *LastProgram, original: *const ssa.Module, recipes: Recipes } = null,
    cpu: CpuFeatures = .{},
    /// Every callee loses all that its convention lets it.
    full_abi: bool = false,
};
const LastProgram = @import("kept.zig").Session;
const Recipes = @import("recipes.zig").Recipes;

pub fn compile(
    a: Allocator,
    m: *const ssa.Module,
    mode: CodegenMode,
    lower: CompileFn,
    store: ?*saved.Store,
    with: With,
) CodegenError!CompiledModule {
    const lease = if (m.functions.items.len >= 8) work_pool.acquireSharedPool() catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.WorkerPoolUnavailable,
    } else null;
    defer if (lease) |l| l.release();
    const team: Team = .{ .pool = if (lease) |l| l.pool else null };
    var arena: std.heap.ArenaAllocator = .init(a);
    defer arena.deinit();
    var made = try generate(a, arena.allocator(), team, m, mode, lower, store, with);
    return assemble(a, team, m, &made, mode, with.moves);
}

/// Makes the code of all functions.
fn generate(
    a: Allocator,
    arena: Allocator,
    team: Team,
    m: *const ssa.Module,
    mode: CodegenMode,
    lower: CompileFn,
    store: ?*saved.Store,
    with: With,
) CodegenError!Program {
    var bodies: Bodies = try .of(a, team, m);
    defer bodies.deinit(a);
    const functions = m.functions.items;
    const backing = if (team.pool != null) general else a;
    var results: []FunctionCode = try a.alloc(FunctionCode, bodies.first.len);
    defer {
        for (results) |*result| result.deinit(backing);
        a.free(results);
    }
    @memset(results, .{});
    var order: ArrayList(u32) = .empty;
    defer order.deinit(a);
    const masks: ?[]u32 = if (mode.isSfi() or with.full_abi) null else try a.alloc(u32, functions.len);
    defer if (masks) |table| a.free(table);
    var batch: Batch = .{
        .store = store,
        .module = m,
        .bodies = bodies,
        .mode = mode,
        .masks = masks,
        .cpu = with.cpu,
        .results = results,
        .order = &.{},
        .lower = lower,
        .backing = backing,
    };
    if (masks) |table| {
        const full = fullCallerSaved(mode);
        for (table, functions) |*mask, *f| {
            mask.* = full | if (f.attrs.cold or f.attrs.noreturn_) frequency.rare else 0;
        }
        // What calls nothing comes first, because its callers can keep what it leaves alone. All others can lose
        // everything.
        for (0..bodies.first.len) |group| if (leaf(batch.function(group))) try order.append(a, @intCast(group));
        batch.order = order.items;
        batch.all(team);
        const lost = try a.alloc(u32, bodies.first.len);
        defer a.free(lost);
        @memset(lost, full);
        for (order.items) |group| {
            const f = batch.function(group);
            const result = &results[group];
            if (f.machine == null and f.convention == .system and !std.meta.isError(result.frame)) {
                lost[group] = result.summarize(full);
            }
        }
        for (table, bodies.group) |*mask, group| if (group != Bodies.none) {
            mask.* = mask.* & frequency.rare | lost[group];
        };
        const before = results.len;
        try bodies.part(a, team, m, table);
        results = try a.realloc(results, bodies.first.len);
        @memset(results[before..], .{});
        batch.bodies = bodies;
        batch.results = results;
        order.clearRetainingCapacity();
        for (0..results.len) |group| {
            if (group >= before or !leaf(batch.function(group))) try order.append(a, @intCast(group));
        }
    } else for (0..results.len) |group| try order.append(a, @intCast(group));
    batch.order = order.items;
    batch.all(team);
    // The first function with an error names it, whatever the order of the workers.
    for (bodies.group) |group| {
        if (group != Bodies.none) {
            _ = try results[group].frame;
        }
    }
    if (store) |s| try s.capture(m, bodies, results);

    var out = if (with.keep) |k|
        try k.of.build(arena, team, m, k.original, bodies, results, k.recipes)
    else
        try Program.of(arena, team, m, null, bodies, results, null);
    for (bodies.first, results) |i, *result| {
        if (m.functions.items[i].machine != null) try out.put(arena, i, true, result);
    }
    return out;
}

/// The program of all that `code` has. The rest of the module comes from `m`.
pub fn assemble(
    a: Allocator,
    team: Team,
    m: *const ssa.Module,
    code: *const Program,
    mode: CodegenMode,
    moves: ?*const Moves,
) CodegenError!CompiledModule {
    var out = try begin(a, m);
    errdefer out.deinit(a);
    try layout(a, &out, m, code);
    var placement: Placement = try .init(a, code, moves, &out);
    defer placement.deinit(a);
    try placement.all(team);
    for (placement.parts) |part| {
        try out.global_patches.appendSlice(a, part.globals.items);
        try out.extern_patches.appendSlice(a, part.externs.items);
    }
    try linkData(a, &out, m);
    if (m.personality) |id| {
        if (mode == .native and m.functions.items.len != 0) {
            if (id >= m.functions.items.len) return error.UnsupportedOp;
            const parts = try a.alloc([]const tables.Function, placement.parts.len);
            defer a.free(parts);
            for (parts, placement.parts) |*to, part| to.* = part.unwind.items;
            out.unwind = tables.write(a, team, &out.bytes, 0, .x86_64, out.fn_byte_offsets.items[id], parts) catch |err|
                return switch (err) {
                    error.InvalidLanding => error.WrongAllocation,
                    else => |e| e,
                };
        }
    }
    return out;
}

/// The data of the module and the names in it.
fn begin(a: Allocator, m: *const ssa.Module) CodegenError!CompiledModule {
    var out: CompiledModule = .{};
    errdefer out.deinit(a);
    out.owned_globals = try a.dupe(u8, m.globals.items);
    out.globals = out.owned_globals;
    out.globals_alignment = m.globals_alignment;
    out.threads = try m.threads.dupe(a);
    out.sections = try ssa.Section.dupe(m.sections.items, a);
    try out.extern_syms.ensureTotalCapacity(a, m.extern_syms.items.len);
    for (m.extern_syms.items) |name| out.extern_syms.appendAssumeCapacity(try a.dupe(u8, name));
    return out;
}

/// Where each function lies, and the literals behind them. The bytes of the functions are undefined after this.
fn layout(a: Allocator, out: *CompiledModule, m: *const ssa.Module, code: *const Program) CodegenError!void {
    const count = m.functions.items.len;
    try out.fn_byte_offsets.ensureTotalCapacity(a, count);
    try out.fn_byte_lens.ensureTotalCapacity(a, count);
    try out.fn_frame_sizes.ensureTotalCapacity(a, count);
    var total: u32 = 0;
    for (0..count) |i| {
        const group = code.groupOf(code.at(i)) orelse &program.Group{};
        out.fn_frame_sizes.appendAssumeCapacity(group.frame);
        if (group.machine != 0) {
            if (m.functions.items[i].machine) |x| {
                total = math.cast(u32, mem.alignForward(u64, total, x.alignment)) orelse return error.BranchOutOfRange;
                try fields(a, out, x.*, total);
            }
        }
        out.fn_byte_offsets.appendAssumeCapacity(total);
        const len = group.code.to - group.code.from;
        total = math.add(u32, total, len) catch return error.BranchOutOfRange;
        out.fn_byte_lens.appendAssumeCapacity(len);
    }
    const start = mem.alignForward(usize, total, m.rodata_alignment);
    out.code_len = math.cast(u32, start) orelse return error.BranchOutOfRange;
    try out.bytes.ensureTotalCapacityPrecise(
        a,
        math.add(usize, start, m.rodata.items.len) catch return error.RipOutOfRange,
    );
    out.bytes.items.len = start;
    @memset(out.bytes.items[total..], 0x90); // NOP
    out.bytes.appendSliceAssumeCapacity(m.rodata.items);
}

/// The places in compiled C and assembly that only the finished image can fill. `base` is where that code lies.
fn fields(a: Allocator, out: *CompiledModule, machine: ssa.Machine, base: u32) CodegenError!void {
    for (machine.fields) |field| {
        var p = field;
        if (!p.data) p.at = math.add(u32, base, p.at) catch return error.RipOutOfRange;
        if (p.target == .code) p.target.code = math.add(u32, base, p.target.code) catch return error.RipOutOfRange;
        if (p.target == .symbol and p.target.symbol >= out.extern_syms.items.len) return error.UnsupportedOp;
        try out.fields.append(a, p);
    }
}

/// The addresses in the data, and what the program defines for itself.
fn linkData(a: Allocator, out: *CompiledModule, m: *const ssa.Module) CodegenError!void {
    const count = m.functions.items.len;
    const pointers = try a.alloc(common.DataPointer, m.data_pointers.items.len);
    out.data_pointers = pointers;
    for (pointers, m.data_pointers.items) |*to, from| to.* = .{ .at = from.at, .target = switch (from.target) {
        .rodata => |offset| .{ .image = math.add(u32, out.code_len, offset) catch return error.RipOutOfRange },
        .global => |offset| .{ .global = offset },
        .external => |place| .{ .external = place },
        .function => |id| .{ .image = if (id < count) out.fn_byte_offsets.items[id] else return error.UnsupportedOp },
    } };
    if (m.definitions.items.len != 0) {
        const settled = try common.Settled.init(a, m.definitions.items, &out.extern_syms, out.fn_byte_offsets.items);
        defer a.free(settled.places);
        settled.pointers(pointers);
        for (out.fields.items) |*p| {
            if (p.target == .symbol) {
                const place = settled.places[p.target.symbol];
                if (place != .import and !p.data and p.kind == .pc32) direct(out.bytes.items, p.at);
                p.target = switch (place) {
                    .import => |i| .{ .symbol = i },
                    .code => |at| .{ .code = at },
                    .global => |at| .{ .global = at },
                };
            }
        }
        try settle(out, a, settled);
    }
    // Vtable entries hold signed offsets relative to the slot itself.
    const rodata = out.bytes.items[out.code_len..];
    for (m.vtable_entries.items) |slot| {
        if (slot.callee >= count or slot.rodata_offset > rodata.len or rodata.len - slot.rodata_offset < 4) {
            return error.UnsupportedOp;
        }
        const delta = @as(i64, out.fn_byte_offsets.items[slot.callee]) - out.code_len - slot.rodata_offset;
        mem.writeInt(
            i32,
            rodata[slot.rodata_offset..][0..4],
            math.cast(i32, delta) orelse return error.RipOutOfRange,
            .little,
        );
    }
}

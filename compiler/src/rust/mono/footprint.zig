//! What each test of a program can reach: the content of every function, constant and static, whatever its number or
//! its address, and whether any of it asks something that is not in the program. Two equal keys mean that a test does
//! the same again, as long as `outside` is null and the file answers in `passed.zig` still hold.
//!
//! It goes by what code could do, never by what a run did, so what nobody here knows counts as outside. Three things
//! are left out, because no test that passes can tell: the runtime's own part of a panic and of captured output
//! (`hidden`, whose arguments still count), what the unwinder does, and where a panic says that it is
//! (`Kind.location`), as long as the test does not read that itself. An address as a number is not seen: a test that
//! depends on one is not repeatable.
const std = @import("std");
const ids = @import("../ids.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const digest = ssa.digest;
const names = @import("../names/crate.zig");
const show = @import("../types/show.zig");
const walk = @import("footprint/walk.zig");
const Team = @import("../../fast/team.zig").Team;
const Worker = @import("../items/mod.zig").CrateDatabase.Worker;
const Timer = @import("../../accel/platform.zig").Timer;
const Blake3 = std.crypto.hash.Blake3;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;

pub const Key = walk.Key;
pub const Test = walk.Test;
pub const Graph = walk.Graph;

pub const Span = @import("../code/constants.zig").Span;

const Role = @import("../effect.zig").Footprint;
const effects = @import("../items/effects.zig");
const ArrayList = std.ArrayList;
const mem = std.mem;

/// System symbols have no declaration here. Only the first row is
/// independent of outside state on a given version of the system.
const System = struct { outside: ?S = null, sets: bool = false };
const system = std.StaticStringMap(System).initComptime(blk: {
    const Row = struct { names: S, outside: ?S = null, sets: bool = false };
    const rows = [_]Row{
        .{
            .names = "malloc calloc realloc reallocf free posix_memalign aligned_alloc memcpy memmove memset memcmp bcmp memchr memrchr strlen abort " ++
                "strerror_r __xpg_strerror_r __error __errno_location " ++
                "_tlv_atexit __cxa_thread_atexit_impl _Unwind_RaiseException _Unwind_Resume _Unwind_DeleteException " ++
                "acos asin atan atan2 cbrt ceil copysign cos cosh erf erfc exp exp2 expm1 fabs fdim floor fma fmax fmin fmod hypot ldexp log log10 log1p log2 pow rint round sin sinh sqrt tan tanh tgamma trunc " ++
                "acosf asinf atanf atan2f cbrtf ceilf copysignf cosf coshf erff erfcf expf exp2f expm1f fabsf fdimf floorf fmaf fmaxf fminf fmodf hypotf ldexpf logf log10f log1pf log2f powf rintf roundf sinf sinhf sqrtf tanf tanhf tgammaf truncf",
        },
        .{ .outside = "it asks for the limits of the system", .names = "sysconf" },
        .{
            .outside = "it reads the clock",
            .names = "clock_gettime clock_gettime_nsec_np gettimeofday mach_absolute_time time",
        },
        .{ .outside = "it uses random numbers", .names = "CCRandomGenerateBytes getrandom getentropy arc4random_buf" },
        .{
            .outside = "it uses threads",
            .names = "pthread_create pthread_join dispatch_semaphore_create dispatch_semaphore_wait dispatch_semaphore_signal __ulock_wait __ulock_wake_any __ulock_wake_all os_sync_wait_on_address os_sync_wake_by_address_any pthread_self",
        },
        .{ .outside = "it reads environment variables", .names = "getenv environ _NSGetEnviron" },
        .{ .outside = "it changes the current directory", .names = "chdir fchdir" },
        .{ .outside = "it maps memory", .names = "mmap mmap64" },
        .{
            .outside = "it uses files",
            .names = "open open64 openat stat stat64 fstat fstat64 lstat statx mkdir unlink unlinkat rename opendir readdir_r readdir64 realpath getcwd read write writev close",
        },
        .{ .outside = "it uses the network", .names = "socket connect bind getaddrinfo" },
        .{ .outside = "it starts programs", .names = "fork posix_spawnp posix_spawn execvp" },
        .{ .outside = "it asks who runs it", .names = "getuid geteuid getpwuid_r gethostname" },
        .{ .outside = "it asks where the program is", .names = "_NSGetExecutablePath" },
        .{ .outside = "it changes environment variables", .sets = true, .names = "setenv unsetenv putenv clearenv" },
    };
    @setEvalBranchQuota(50_000);
    var out: []const struct { S, System } = &.{};
    for (rows) |row| {
        var it = mem.tokenizeScalar(u8, row.names, ' ');
        while (it.next()) |w| out = out ++ .{.{ w, System{ .outside = row.outside, .sets = row.sets } }};
    }
    break :blk out;
});

const Edge = struct { to: u32, distance: u32 };
const Node = struct { is: walk.Is = .{}, outside: ?S = null };
/// What the parts of a graph are made from. All threads read it.
const Module = struct {
    m: *const ssa.Module,
    /// By function, what its item promises.
    roles: []const Role,
    /// By function, its place in `names`, or 0.
    owners: []const u32,
    names: []const S,
    /// By place. Those of threads are not here but in `threads`.
    spans: []const Span,
    /// By span, what its static promises.
    statics: []const Role,
    threads: []const Span,
    tables: []const ssa.VtableEntry,
    schedules: bool = false,
    child: bool = false,
    darwin: bool = false,

    fn functions(g: *const Module) u32 {
        return @intCast(g.m.functions.items.len);
    }

    fn count(g: *const Module) usize {
        return g.m.functions.items.len + g.spans.len + g.threads.len + g.m.extern_syms.items.len;
    }

    fn span(g: *const Module, global: bool, at: u32) ?Edge {
        const n = std.sort.partitionPoint(
            Span,
            g.spans,
            Span{ .at = at, .len = std.math.maxInt(u32), .global = global, .kind = .shared },
            struct {
                fn before(x: Span, s: Span) bool {
                    return !Span.less({}, x, s);
                }
            }.before,
        );
        if (n == 0) return null;
        const s = g.spans[n - 1];
        // One past the end is still an address of it.
        if (s.global != global or at - s.at > s.len) return null;
        return .{ .to = g.functions() + @as(u32, @intCast(n - 1)), .distance = at - s.at };
    }

    const Part = union(enum) { function: u32, data: Span, import: u32 };

    fn part(g: *const Module, node: u32) Part {
        const n = g.functions();
        if (node < n) return .{ .function = node };
        const s = node - n;
        if (s < g.spans.len) return .{ .data = g.spans[s] };
        const t = s - g.spans.len;
        if (t < g.threads.len) return .{ .data = g.threads[t] };
        return .{ .import = @intCast(t - g.threads.len) };
    }

    /// The addresses in a static.
    fn pointers(g: *const Module, s: Span) []const ssa.DataPointer {
        return within(ssa.DataPointer, "at", g.m.data_pointers.items, s);
    }

    /// The functions in a constant.
    fn entries(g: *const Module, s: Span) []const ssa.VtableEntry {
        return within(ssa.VtableEntry, "rodata_offset", g.tables, s);
    }

    fn within(comptime T: type, comptime place: []const u8, all: []const T, s: Span) []const T {
        const from = std.sort.partitionPoint(T, all, s.at, struct {
            fn before(at: u32, x: T) bool {
                return @field(x, place) < at;
            }
        }.before);
        var to = from;
        while (to < all.len and @field(all[to], place) < s.at + s.len) to += 1;
        return all[from..to];
    }

    /// All that a node says but for what its edges lead to. `words`: how many words those take.
    fn own(g: *const Module, node: u32, words: u32) !Key {
        const i = switch (g.part(node)) {
            .function => |i| i,
            .data => |s| return g.ownOfData(s),
            .import => |sym| return keyOf(g.m.extern_syms.items[sym]),
        };
        const f = &g.m.functions.items[i];
        const role = g.calleeRole(i);
        var h: Blake3 = .init(.{});
        digest.add(&h, role);
        if (role == .hidden) {
            digest.add(&h, if (i < g.owners.len) g.names[g.owners[i]] else "");
            return end(&h);
        }
        if (f.machine) |machine| return keyOf(machine.code);
        if (g.child or role == .instruction) {
            for (f.insts.items(.op), 0..) |op, index| {
                if (op != .call and op != .extern_addr) continue;
                switch (try g.instead(f, role, @intCast(index)) orelse continue) {
                    inline else => |x| digest.add(&h, x),
                }
            }
        }
        digest.add(&h, words);
        digest.placeless(&h, f.*);
        return end(&h);
    }

    fn ownOfData(g: *const Module, s: Span) Key {
        const all = if (s.global) g.m.globals.items else g.m.rodata.items;
        // The module leaves out the zeros at the end of a thread's block. `len` counts them.
        const bytes = if (s.kind == .thread)
            all[@min(s.at, all.len)..@min(s.at + s.len, all.len)]
        else
            all[s.at..][0..s.len];
        var h: Blake3 = .init(.{});
        h.update(@tagName(s.kind));
        digest.add(&h, @as(u64, s.len));
        h.update(bytes);
        if (s.global) {
            for (g.pointers(s)) |p| {
                digest.add(&h, p.at - s.at);
                if (p.target == .external) digest.add(&h, p.target.external.distance);
            }
        } else for (g.entries(s)) |e| digest.add(&h, e.rodata_offset - s.at);
        return end(&h);
    }

    /// What a call or the address of an import says itself, so that no edge has to lead to it.
    const Instead = union(enum) { role: Role, code: S, name: S };

    fn instead(g: *const Module, f: *const ssa.Function, role: Role, i: u32) !?Instead {
        const x = f.insts.get(i);
        if (x.op == .extern_addr) {
            return if (try g.observedImport(f, i)) .{ .name = g.m.extern_syms.items[x.lhs] } else null;
        }
        if (try g.descriptorCall(f, i)) return .{ .role = g.calleeRole(x.aux) };
        // The library calls its instructions by functions that the compiler makes.
        if (role != .instruction) return null;
        const machine = g.m.functions.items[x.aux].machine orelse return null;
        return if (machine.refs.len == 0) .{ .code = machine.code } else null;
    }

    fn import(g: *const Module, sym: u32) Edge {
        return .{ .to = @intCast(g.functions() + g.spans.len + g.threads.len + sym), .distance = 0 };
    }

    fn calleeRole(g: *const Module, id: u32) Role {
        return if (id < g.roles.len) g.roles[id] else .ordinary;
    }

    fn importName(g: *const Module, f: *const ssa.Function, id: u32) !S {
        const x = f.insts.get(id);
        if (x.op != .extern_addr) return "";
        return bareName(try ssa.Import.parse(g.m.extern_syms.items[x.lhs]));
    }

    // The number must not escape to a store, phi, return or second argument.
    fn onlyUse(f: *const ssa.Function, value: u32, allowed: ?usize) bool {
        for (f.phi_incomings.items) |p| if (p.value == value) return false;
        var found = false;
        for (0..f.insts.len) |i| {
            const x = f.insts.get(i);
            switch (x.op.operands()) {
                .none => {},
                .lhs => if (x.lhs == value) return false,
                .pair, .triple => {
                    if (x.rhs == value or (x.op.operands() == .triple and x.aux == value)) return false;
                    if (x.lhs == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                },
                .arguments, .indirect => {
                    if (x.op == .call_indirect and x.aux == value) {
                        if (allowed != i or found) return false;
                        found = true;
                    }
                    for (f.callArgsOf(i)) |arg| {
                        if (arg == value) {
                            if (allowed != i or found) return false;
                            found = true;
                        }
                    }
                },
            }
        }
        return found == (allowed != null);
    }

    fn constant(f: *const ssa.Function, v: u32) ?u64 {
        const x = f.insts.get(v);
        return if (x.op == .const_u64) x.constVal() else null;
    }

    // Darwin passes a C int sign extended to a machine word.
    fn intSource(f: *const ssa.Function, v: u32) u32 {
        const right = f.insts.get(v);
        if (right.op != .asr or constant(f, right.rhs) != 32) return v;
        const left = f.insts.get(right.lhs);
        if (left.op != .shl or constant(f, left.rhs) != 32) return v;
        return left.lhs;
    }

    // File::open already recorded all bytes before it returned. Only accept
    // a direct borrow from File, never a numeric descriptor or user AsRawFd.
    fn mappedFile(g: *const Module, f: *const ssa.Function, i: usize) !bool {
        const args = f.physicalArgs(i);
        if (args.len != 6 or constant(f, intSource(f, args[2])) != 1 or constant(f, intSource(f, args[3])) != 2) {
            return false;
        }
        const source = intSource(f, args[4]);
        if (source != args[4]) {
            const shift = f.insts.get(args[4]).lhs;
            if (!onlyUse(f, source, shift) or !onlyUse(f, shift, args[4])) return false;
        }
        const fd = f.insts.get(source);
        if (fd.op != .call or !onlyUse(f, args[4], i)) return false;
        return g.calleeRole(fd.aux) == .file_fd;
    }

    fn observedImport(g: *const Module, f: *const ssa.Function, symbol: u32) !bool {
        if (!g.child or !g.darwin) return false;
        const name = try g.importName(f, symbol);
        const eql = mem.eql;
        if (eql(u8, name, "gethostname") or eql(u8, name, "munmap")) return true;
        if (!eql(u8, name, "mmap") and !eql(u8, name, "sysconf")) return false;
        for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, i| {
            if (op != .call_indirect or callee != symbol) continue;
            if (!onlyUse(f, symbol, i)) return false;
            if (eql(u8, name, "mmap")) return g.mappedFile(f, i);
            const args = f.physicalArgs(i);
            // Darwin page size, configured and online CPUs, hostname limit.
            return args.len == 1 and switch (constant(f, intSource(f, args[0])) orelse return false) {
                29, 57, 58, 72 => true,
                else => false,
            };
        }
        return false;
    }

    fn descriptorCall(g: *const Module, f: *const ssa.Function, i: u32) !bool {
        if (!g.child or !g.schedules) return false;
        const role_ = g.calleeRole(f.insts.get(i).aux);
        if (role_ == .release_fd) return onlyUse(f, i, null);
        if (g.darwin and role_ == .file_fd) {
            for (f.insts.items(.op), f.insts.items(.aux), 0..) |op, callee, j| {
                if (op != .call_indirect or !mem.eql(u8, try g.importName(f, callee), "mmap")) continue;
                if (try g.mappedFile(f, j) and intSource(f, f.physicalArgs(j)[4]) == i) return true;
            }
        }
        if (role_ == .take_fd) {
            const args = f.physicalArgs(i);
            return args.len == 1 and (constant(f, args[0]) orelse return false) <= 2;
        }
        return false;
    }
};

/// The memory of one thread. What it makes of a node lies in the arrays of all, its edges and reasons here.
const Lane = struct {
    g: *const Module,
    arena: std.heap.ArenaAllocator,
    edges: ArrayList(u32) = .empty,
    outside: ArrayList(Reason) = .empty,
    /// The first node that has none, so that each number of threads says the same.
    failed: ?struct { node: u32, err: anyerror } = null,

    const Reason = struct { node: u32, why: S };

    fn edge(l: *Lane, e: Edge) !void {
        std.debug.assert(e.to < walk.far);
        const words = [_]u32{ if (e.distance == 0) e.to else e.to | walk.far, e.distance };
        try l.edges.appendSlice(l.arena.allocator(), words[0..if (e.distance == 0) 1 else 2]);
    }

    fn node(l: *Lane, i: u32) !Node {
        return switch (l.g.part(i)) {
            .function => |f| l.function(f),
            .data => |s| l.data(s),
            .import => |sym| l.imported(sym),
        };
    }

    fn imported(l: *Lane, sym: u32) !Node {
        const text = l.g.m.extern_syms.items[sym];
        var out: Node = .{};
        const bare = bareName(ssa.Import.parse(text) catch return error.InvalidSymbol);
        if (system.get(bare)) |entry| {
            out.is.does.sets = entry.sets;
            out.outside = entry.outside;
        } else out.outside = try std.fmt.allocPrint(l.arena.allocator(), "it calls `{s}` of the system", .{bare});
        return out;
    }

    fn data(l: *Lane, s: Span) !Node {
        const g = l.g;
        var out: Node = .{ .is = .{ .location = s.kind == .location } };
        if (s.global) {
            for (g.pointers(s)) |p| {
                const to: ?Edge = switch (p.target) {
                    .rodata => |at| g.span(false, at),
                    .global => |at| g.span(true, at),
                    .function => |f| .{ .to = f, .distance = 0 },
                    .external => |x| g.import(x.sym),
                };
                if (to) |e| try l.edge(e) else out.outside = lost;
            }
        } else for (g.entries(s)) |e| try l.edge(.{ .to = e.callee, .distance = 0 });
        return out;
    }

    const lost = "it uses data that the compiler cannot place";

    /// What the item of a function promises about it, before its code is read.
    fn promised(g: *const Module, role: Role, is: *walk.Is) ?S {
        is.* = .{
            .looks = role == .location,
            .does = .{ .hooks = role == .hooks, .sets = role == .sets, .traces = role == .traces },
        };
        switch (role) {
            .clock => return "it reads the clock",
            .environment => return "it reads environment variables",
            .files => return "it uses files",
            .random => return "it uses random numbers",
            .thread => return "it reads a native thread identifier",
            .process => return "it depends on the host process",
            .file_time => return "it reads a file time",
            .native_process, .inode, .other_metadata => {
                is.does.native_process = role == .native_process;
                is.does.inode = role == .inode;
                is.does.metadata = role == .other_metadata;
                is.boundary = true;
            },
            .child_input, .child_stream => {
                is.does.streams = role == .child_stream;
                if (!g.child or !g.schedules) return "the harness does not supply this input";
                is.boundary = true;
            },
            .file_fd, .take_fd, .release_fd, .descriptor => return "it uses a raw file descriptor or custom open flags",
            .world_clock, .world_environment, .world_files, .world_random, .scheduled, .sets, .traces => {
                if (role == .scheduled and !g.schedules) return "it uses threads";
                is.boundary = true;
            },
            .ordinary, .hidden, .location, .instruction, .hooks, .settled, .sentinel, .compares => {},
        }
        return null;
    }

    fn function(l: *Lane, i: u32) !Node {
        const g = l.g;
        const f = &g.m.functions.items[i];
        const role = g.calleeRole(i);
        const name = if (i < g.owners.len) g.names[g.owners[i]] else "";
        var out: Node = .{};
        out.outside = promised(g, role, &out.is);
        if (role == .hidden) return out;
        if (f.machine != null) {
            out.outside = "it runs assembly or C";
            return out;
        }
        for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.aux), 0..) |op, place, aux, index| {
            const to: ?Edge = switch (op) {
                .call, .fn_ptr => to: {
                    if (op == .call) if (try g.instead(f, role, @intCast(index))) |x| {
                        if (x == .role and x.role == .take_fd) out.is.does.streams = true;
                        continue;
                    };
                    break :to .{ .to = aux, .distance = 0 };
                },
                .str_ptr => g.span(false, place),
                .global_addr => g.span(true, place),
                .thread_addr => if (place < g.threads.len)
                    .{ .to = @intCast(g.functions() + g.spans.len + place), .distance = 0 }
                else
                    null,
                .extern_addr => if (try g.instead(f, role, @intCast(index)) != null) continue else g.import(place),
                .syscall => {
                    // The same instruction stands for vectors.
                    if (aux == ssa.SMULH or ssa.VectorOp.decode(aux) != null) continue;
                    out.outside = "it calls the system";
                    continue;
                },
                .vector,
                .v128,
                .encoded,
                .load128,
                .store128,
                .const_u64,
                .param,
                .add,
                .sub,
                .mul,
                .udiv,
                .sdiv,
                .urem,
                .bit_and,
                .bit_or,
                .bit_xor,
                .shl,
                .lsr,
                .asr,
                .ror,
                .ror32,
                .cmp_eq,
                .cmp_ne,
                .cmp_lt,
                .cmp_le,
                .cmp_ult,
                .cmp_ule,
                .select,
                .stack_alloc,
                .load8,
                .load32,
                .load64,
                .store8,
                .store32,
                .store64,
                .gep,
                .block,
                .jump,
                .branch,
                .phi,
                .ret,
                .memchr,
                .peek128,
                .sfi_load8,
                .sfi_store8,
                .sfi_load64,
                .sfi_store64,
                .copy,
                .nop,
                .umulh,
                .smulh,
                .adds_c,
                .subs_b,
                .call_indirect,
                .fadd,
                .fsub,
                .fmul,
                .fdiv,
                .fcmp_eq,
                .fcmp_ne,
                .fcmp_lt,
                .fcmp_le,
                .fneg,
                .fsqrt,
                .u64_to_f64,
                .i64_to_f64,
                .f64_to_u64,
                .f64_to_i64,
                .atomic_load,
                .atomic_store,
                .atomic_rmw_add,
                .atomic_rmw_sub,
                .atomic_rmw_xchg,
                .atomic_rmw_and,
                .atomic_rmw_or,
                .atomic_rmw_xor,
                .atomic_cas,
                .atomic_fence,
                .load16,
                .store16,
                .float_resize,
                .reinterpret,
                .argument_area,
                .trap,
                .unwind,
                .caught,
                => continue,
            };
            const e = to orelse {
                out.outside = try std.fmt.allocPrint(
                    l.arena.allocator(),
                    "`{s}` uses data that the compiler cannot place ({t} at {d})",
                    .{ if (name.len == 0) "made code" else name, op, place },
                );
                continue;
            };
            // An address comparison alone does not share the sentinel's contents.
            if (op == .global_addr and role == .compares and g.statics[e.to - g.functions()] == .sentinel) continue;
            try l.edge(e);
        }
        if (out.is.boundary) out.outside = null;
        return out;
    }
};

fn bareName(i: ssa.Import) S {
    return i.name[0 .. mem.findScalar(u8, i.name, '$') orelse i.name.len];
}

fn end(h: *Blake3) Key {
    var out: Key = undefined;
    h.final(&out);
    return out;
}

fn keyOf(text: S) Key {
    var h: Blake3 = .init(.{});
    h.update(text);
    return end(&h);
}

/// The nodes of a graph in the arrays of all threads. `edges` says where those of a node lie.
const Parts = struct {
    lanes: []Lane,
    is: []walk.Is,
    edges: []At,

    const At = struct { lane: u32, at: u32, len: u32 };

    fn one(p: Parts, lane: usize, i: usize) void {
        const l = &p.lanes[lane];
        if (l.failed) |x| if (x.node < i) return;
        const start: u32 = @intCast(l.edges.items.len);
        p.make(l, @intCast(i)) catch |err| {
            l.failed = .{ .node = @intCast(i), .err = err };
        };
        p.edges[i] = .{ .lane = @intCast(lane), .at = start, .len = @intCast(l.edges.items.len - start) };
    }

    fn make(p: Parts, l: *Lane, i: u32) !void {
        const node = try l.node(i);
        p.is[i] = node.is;
        const why = node.outside orelse return;
        p.is[i].outside = true;
        try l.outside.append(l.arena.allocator(), .{ .node = i, .why = why });
    }
};

/// Text that a graph refers to, each one once.
const Texts = struct {
    a: A,
    bytes: ArrayList(u8) = .empty,
    known: std.StringHashMapUnmanaged(walk.Text) = .empty,

    fn add(t: *Texts, s: S) !walk.Text {
        if (s.len == 0) return .{};
        const slot = try t.known.getOrPut(t.a, s);
        if (!slot.found_existing) {
            slot.key_ptr.* = try t.a.dupe(u8, s);
            slot.value_ptr.* = .{ .at = @intCast(t.bytes.items.len), .len = @intCast(s.len) };
            try t.bytes.appendSlice(t.a, s);
        }
        return slot.value_ptr.*;
    }
};

/// What the items of a module's functions and statics say. Each thread asks for its own, and what it is told lies here.
const Items = struct {
    arena: std.heap.ArenaAllocator,
    q: Worker,
    /// Modules that items inherit from.
    modules: std.AutoHashMapUnmanaged(Def, Role) = .empty,

    const Said = struct { role: Role = .ordinary, path: S = "", fault: ?Fault = null };
    const Fault = error{ OutOfMemory, GapEffectArguments };
    const All = struct {
        lanes: []Items,
        defs: []const Def,
        said: []Said,
        /// The functions belong to the first so many, and only those need a path.
        named: usize,

        fn one(x: All, lane: usize, i: usize) void {
            x.said[i] = x.lanes[lane].say(x.defs[i], i < x.named) catch |err| .{ .fault = err };
        }
    };

    fn say(x: *Items, d: Def, named: bool) Fault!Said {
        x.q.a = x.arena.allocator();
        return .{ .role = try x.role(d), .path = if (named) try x.path(d) else "" };
    }

    // Only modules supply defaults. A nested function does not inherit a
    // promise made about its enclosing function.
    fn role(x: *Items, d: Def) Fault!Role {
        if (d == Def.none or d.isMade()) return .ordinary;
        const module = x.q.kind(d) == .module;
        if (module) if (x.modules.get(d)) |r| return r;
        const result = try effects.footprint(&x.q, d) orelse inherited: {
            var parent = x.q.parent(d);
            while (parent) |p| : (parent = x.q.parent(p)) {
                if (x.q.kind(p) != .module) continue;
                break :inherited try x.role(p);
            }
            break :inherited .ordinary;
        };
        if (module) try x.modules.put(x.arena.allocator(), d, result);
        return result;
    }

    /// The path of an item, or nothing for one without a name.
    fn path(x: *Items, d: Def) Fault!S {
        if (d == Def.none or d.isMade() or x.q.text(x.q.name(d)).len == 0) return "";
        var out: std.Io.Writer.Allocating = .init(x.arena.allocator());
        show.path(&out.writer, &x.q, d) catch return error.OutOfMemory;
        return out.written();
    }
};

/// What a program is made of, as `mono.Product` has it. `owners`: by function, the item that it is code of. The
/// compiler makes some without one, and those come last.
pub const Program = struct {
    module: *const ssa.Module,
    owners: []const Def,
    spans: []const Span,
    threads: []const Span,
    begins: bool,
};

/// The graph of a program whose crate is `root`: a harness, or a program that a test starts. `a` has it, and it stands
/// for itself once `p` is gone.
pub fn graph(a: A, q: *Worker, root: *const names.Crate, p: Program, team: Team) !Graph {
    var timer: Timer = .start();
    std.debug.assert(root.tests.len == root.cases.len);
    std.debug.assert(p.owners.len <= p.module.functions.items.len);
    const backing = @import("../../fast/general.zig").general;
    var arena = std.heap.ArenaAllocator.init(backing);
    defer arena.deinit();
    const work = arena.allocator();
    const items = try work.alloc(Items, team.size());
    for (items, 0..) |*x, lane| {
        x.* = .{ .arena = .init(backing), .q = q.db.worker(undefined, @intCast(lane)) };
    }
    defer for (items) |*x| x.arena.deinit();
    var texts: Texts = .{ .a = work };
    const g = try indexed(a, work, items, root, p, team, &timer);
    timer.lap("footprint index");
    const n = g.count();
    if (n >= walk.far) return error.TooManyFootprints;
    const parts: Parts = .{
        .lanes = try work.alloc(Lane, team.size()),
        .is = try a.alloc(walk.Is, n),
        .edges = try work.alloc(Parts.At, n),
    };
    for (parts.lanes) |*l| l.* = .{ .g = &g, .arena = .init(backing) };
    defer for (parts.lanes) |*l| l.arena.deinit();
    team.each(n, parts, Parts.one);
    var failed: ?@typeInfo(@FieldType(Lane, "failed")).optional.child = null;
    for (parts.lanes) |*l| {
        if (l.failed) |x| {
            if (failed == null or x.node < failed.?.node) failed = x;
        }
    }
    if (failed) |x| return x.err;
    timer.lap("footprint nodes");
    var shared: ArrayList(walk.Named) = .empty;
    for (g.spans, g.statics, g.functions()..) |s, role, node| {
        if (s.kind != .shared or role == .settled) continue;
        parts.is[node].shared = true;
        const name = if (s.def == Def.none) "memory" else q.text(q.name(s.def));
        try shared.append(a, .{ .node = @intCast(node), .text = try texts.add(name) });
    }
    const cases, const roots = try entries(a, &texts, q, root, p);
    const first, const edges = try joined(a, parts, team);
    const listed = try a.alloc(walk.Text, g.names.len);
    for (listed, g.names) |*to, name| to.* = try texts.add(name);
    const outside = try reasons(a, parts.lanes, &texts);
    const flags = try a.alloc(Graph.Flags, 1);
    flags[0] = .{ .child = root.harness == Def.none, .begins = p.begins };
    const own = try a.alloc(Key, n);
    @memset(own, @splat(0));
    const out: Graph = .{
        .own = own,
        .is = parts.is,
        .first = first,
        .edges = edges,
        .owners = g.owners,
        .names = listed,
        .outside = outside,
        .shared = shared.items,
        .tests = cases,
        .roots = roots,
        .flags = flags,
        .text = try a.dupe(u8, texts.bytes.items),
    };
    timer.lap("footprint graph");
    // The content of what only tests reach that run every time is in no key.
    const wanted = try out.wanted(work);
    const faults = try work.alloc(?anyerror, team.size());
    @memset(faults, null);
    const Own = struct {
        g: *const Module,
        first: []const u32,
        wanted: []const u32,
        own: []Key,
        is: []walk.Is,
        faults: []?anyerror,
    };
    team.each(wanted.len, Own{
        .g = &g,
        .first = first,
        .wanted = wanted,
        .own = own,
        .is = parts.is,
        .faults = faults,
    }, struct {
        fn one(x: Own, lane: usize, i: usize) void {
            const node = x.wanted[i];
            x.own[node] = x.g.own(node, x.first[node + 1] - x.first[node]) catch |err| {
                x.faults[lane] = err;
                return;
            };
            x.is[node].known = true;
        }
    }.one);
    for (faults) |x| if (x) |err| return err;
    timer.report("footprint contents");
    return out;
}

fn indexed(
    a: A,
    work: A,
    lanes: []Items,
    root: *const names.Crate,
    p: Program,
    team: Team,
    timer: *Timer,
) !Module {
    const m = p.module;
    const spans = try work.dupe(Span, p.spans);
    mem.sortUnstable(Span, spans, {}, Span.less);
    const tables = try work.dupe(ssa.VtableEntry, m.vtable_entries.items);
    mem.sortUnstable(ssa.VtableEntry, tables, {}, struct {
        fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
            return x.rodata_offset < y.rodata_offset;
        }
    }.less);
    // Many functions belong to one item, which is asked once.
    var defs: std.AutoArrayHashMapUnmanaged(Def, void) = .empty;
    const owners = try a.alloc(u32, p.owners.len);
    for (p.owners, owners) |d, *owner| owner.* = @intCast((try defs.getOrPut(work, d)).index);
    const named = defs.count();
    const places = try work.alloc(u32, spans.len);
    for (spans, places) |s, *at| at.* = @intCast((try defs.getOrPut(work, s.def)).index);
    const said = try work.alloc(Items.Said, defs.count());
    timer.lap("footprint owners");
    team.each(
        said.len,
        Items.All{ .lanes = lanes, .defs = defs.keys(), .said = said, .named = named },
        Items.All.one,
    );
    for (said) |x| if (x.fault) |err| return err;
    timer.lap("footprint items");
    var paths: ArrayList(S) = .empty;
    try paths.append(work, "");
    const numbers = try work.alloc(u32, named);
    for (numbers, said[0..named]) |*n, x| {
        n.* = if (x.path.len == 0) 0 else @intCast(paths.items.len);
        if (x.path.len != 0) try paths.append(work, x.path);
    }
    const roles = try work.alloc(Role, p.owners.len);
    for (roles, owners) |*role, *owner| {
        role.* = said[owner.*].role;
        owner.* = numbers[owner.*];
    }
    const statics = try work.alloc(Role, spans.len);
    for (statics, places) |*to, at| to.* = said[at].role;
    var g: Module = .{
        .m = m,
        .roles = roles,
        .owners = owners,
        .names = paths.items,
        .spans = spans,
        .statics = statics,
        .threads = p.threads,
        .tables = tables,
        .child = root.harness == Def.none,
    };
    if (root.options.os) |os| {
        g.darwin = mem.eql(u8, os, "macos");
        g.schedules = g.darwin or mem.eql(u8, os, "linux");
    }
    return g;
}

/// Where the walks of `root` start: its tests, and the harness or `main`.
fn entries(
    a: A,
    texts: *Texts,
    q: *Worker,
    root: *const names.Crate,
    p: Program,
) !struct { []const walk.Case, []const u32 } {
    var starts: ArrayList(u32) = .empty;
    if (root.harness == Def.none) {
        const main = try @import("../items/entry.zig").find(q, root) orelse return error.MissingMain;
        if (mem.findScalar(Def, p.owners, main)) |i| try starts.append(a, @intCast(i));
        return .{ &.{}, starts.items };
    }
    var by: std.AutoHashMapUnmanaged(Def, u32) = .empty;
    for (root.tests) |d| try by.put(texts.a, d, walk.none);
    for (p.owners, 0..) |d, i| {
        if (d == root.harness) try starts.append(a, @intCast(i));
        if (by.getPtr(d)) |to| to.* = @intCast(i);
    }
    const cases = try a.alloc(walk.Case, root.tests.len);
    for (cases, root.tests, root.cases) |*to, d, case| {
        to.* = .{
            .path = try texts.add(case.path),
            .how = try texts.add(case.how),
            .node = by.get(d).?,
            .ignored = @intFromBool(case.ignored),
        };
    }
    return .{ cases, starts.items };
}

/// The edges of all threads by node.
fn joined(a: A, parts: Parts, team: Team) !struct { []const u32, []const u32 } {
    const first = try a.alloc(u32, parts.edges.len + 1);
    first[0] = 0;
    for (parts.edges, first[0..parts.edges.len], first[1..]) |at, start, *next| {
        next.* = std.math.add(u32, start, at.len) catch return error.TooManyFootprints;
    }
    const edges = try a.alloc(u32, first[parts.edges.len]);
    const Copy = struct { parts: Parts, first: []const u32, edges: []u32 };
    team.each(parts.edges.len, Copy{ .parts = parts, .first = first, .edges = edges }, struct {
        fn one(x: Copy, _: usize, i: usize) void {
            const at = x.parts.edges[i];
            @memcpy(x.edges[x.first[i]..][0..at.len], x.parts.lanes[at.lane].edges.items[at.at..][0..at.len]);
        }
    }.one);
    return .{ first, edges };
}

fn reasons(a: A, lanes: []const Lane, texts: *Texts) ![]const walk.Named {
    var all: ArrayList(walk.Named) = .empty;
    for (lanes) |*l| for (l.outside.items) |x| try all.append(a, .{ .node = x.node, .text = try texts.add(x.why) });
    mem.sortUnstable(walk.Named, all.items, {}, struct {
        fn less(_: void, x: walk.Named, y: walk.Named) bool {
            return x.node < y.node;
        }
    }.less);
    return all.items;
}

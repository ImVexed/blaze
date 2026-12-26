//! Where the instances of a program's own crates lie between two builds: see `rust/kept.zig`. One file for each
//! program, and one for what was made since, among a fixed number that programs share, so they need no cleaning. One
//! that finds another's starts from nothing.
const std = @import("std");
const builtin = @import("builtin");
const session = @import("../rust/session.zig");
const reuse = @import("../rust/reuse.zig");
const names = @import("../rust/names/crate.zig");
const mono = @import("../rust/mono/mod.zig");
const files_of = @import("../store/instance_files.zig");
const publication = @import("../store/publication.zig");
const heap_image = @import("../store/heap_image.zig");
const last = @import("../rust/last.zig");
const Program = last.Program;
const Kept = @import("../rust/kept.zig").Kept;
const Team = @import("../fast/team.zig").Team;
const Sink = @import("../fast/sink.zig").Sink;
const codes = @import("../rust/codes.zig");
const Arena = @import("../fast/arena.zig");
const general = @import("../fast/general.zig").general;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
const mem = std.mem;

/// For the programs of one build, one after the other.
pub const Shelf = struct {
    io: Io,
    home: []const u8,
    own: *const verdicts.Own,
    /// Of the check, then of the programs before: who made an answer says what it was made from.
    past: ?reuse.Past = null,
    shared: Kept.Shared = .{},
    /// Gets the files whose memory the programs use, for whoever knows when nobody asks these any more.
    maps: *std.ArrayList(publication.Mapping),
    /// What the programs know of each other. It goes when the last of them is made, which is before its machine code.
    room: Arena = .init(general),
    last: bool = false,

    pub fn deinit(s: *Shelf) void {
        s.room.deinit();
    }

    pub const Place = struct {
        shelf: *Shelf,
        path: []const u8,
        kept: *Kept,
        key: verdicts.Key,
        last: ?Image = null,
        early: *Early,
        /// `kept.proof` after `close`.
        proof: ?reuse.Key = null,
    };
    /// The program that was linked last.
    const Image = heap_image.Image(Program, error{}, 5);

    /// Null where nobody says what the package is made from.
    /// `linked` is of what the program links beside its own code.
    pub fn open(
        s: *Shelf,
        a: A,
        backing: A,
        db: *session.Database,
        root: *const names.Crate,
        product: *const mono.Product,
        linked: [32]u8,
        team: Team,
    ) !?Place {
        const from = s.own.place orelse return null;
        // Who is the last reader of a body frees it, so its instances are made one by one.
        if (db.passing) |p| if (p.until == .readers) return null;
        var h = Blake3.init(.{});
        h.update("instances 2");
        h.update(&from.name);
        h.update(mem.asBytes(&@as(u64, root.options.name.len)));
        h.update(root.options.name);
        h.update(mem.asBytes(&@as(u32, @backingInt(root.options.id))));
        h.update(if (product.target) |t| @tagName(t) else "");
        h.update(&.{ @backingInt(try root.options.panics()), @intFromBool(db.obligations) });
        var name: verdicts.Key = undefined;
        h.final(&name);
        h = .init(.{});
        h.update(&name);
        h.update(&sources.instances);
        h.update(&from.key);
        var key: verdicts.Key = undefined;
        h.final(&key);
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/" ++ files_of.directory ++ "/{x:0>2}", .{
            s.home, name[0],
        });
        comptime std.debug.assert(files_of.slots == 1 << 8);
        try s.maps.ensureUnusedCapacity(a, 2);
        var files: Kept.Files = @splat(&.{});
        for (&files, 0..) |*to, i| {
            if (try publication.map(s.io, Io.Dir.cwd(), try fileOf(a, path, @intCast(i)))) |memory| {
                s.maps.appendAssumeCapacity(memory);
                to.* = memory;
            }
        }
        if (s.past == null) s.past = s.own.past orelse .{ .key = from.key };
        const kept = try Kept.open(a, s.room.allocator(), backing, db, &s.past.?, key, files, team);
        const early = try s.room.allocator().create(Early);
        early.* = .{ .a = a, .io = s.io, .path = path, .maps = s.maps };
        kept.early = early.interface();
        s.shared.join(kept, .{
            .target = product.target,
            .panic = try root.options.panics(),
            .code = true,
            .obligations = db.obligations,
        });
        h = .init(.{});
        for ([_][]const u8{
            "program 1",
            heap_image.layout_rules,
            mem.asBytes(&comptime @import("../fast/shape.zig").all(&.{Program})),
            &key,
            &kept.reuse.key,
            &linked,
            &.{@intFromBool(product.test_child)},
        }) |x| {
            h.update(x);
        }
        for (product.roots) |x| {
            h.update(x.name);
            h.update("\x00");
        }
        var p: Place = .{ .shelf = s, .path = path, .kept = kept, .key = undefined, .early = early };
        h.final(&p.key);
        var timer = @import("../accel/platform.zig").Timer.start();
        // Only a hint: whoever cannot use it makes the program from its instances.
        p.last = Image.open(s.io, Io.Dir.cwd(), try programOf(a, path), p.key, a) catch |err| blk: {
            kept.walked = @errorName(err);
            break :blk null;
        };
        timer.lap("last program");
        if (p.last) |x| {
            errdefer x.close();
            try kept.attach(x.root);
        }
        return p;
    }

    fn programOf(a: A, path: []const u8) ![]const u8 {
        return mem.concat(a, u8, &.{ path, files_of.program });
    }

    fn fileOf(a: A, path: []const u8, n: u1) ![]const u8 {
        return if (n == 0) path else mem.concat(a, u8, &.{ path, files_of.since });
    }

    /// After the program is linked, or was refused. Null for `product` if it was.
    pub fn close(p: *Place, a: A, product: ?*mono.Product) !void {
        const s = p.shelf;
        defer if (s.last) {
            if (product) |x| {
                if (x.apart) {
                    s.past, s.shared = .{ null, .{} };
                    s.room.reset(0);
                }
            }
        };
        defer p.proof = p.kept.proof;
        defer p.kept.close();
        // One that the walk began and nobody finished goes.
        defer if (p.early.file) |*f| f.tmp.deinit(s.io);
        defer if (p.last) |x| x.close();
        if (product == null) p.kept.shared = null;
        s.past.?.known = try p.kept.known();
        const room = s.room.allocator();
        s.past.?.lanes = try p.kept.finish(room);
        const made = product orelse return;
        p.kept.tell();
        const n = p.kept.choice();
        var timer = @import("../accel/platform.zig").Timer.start();
        const rewritten: [2]bool = .{ n == 0, n != null };
        var program: ?Program = if (builtin.os.tag == .windows)
            null
        else if (p.kept.followed == null)
            try last.capture(p.kept, room, made, rewritten)
        else if (n == 0)
            p.kept.next orelse p.kept.last.?.*
        else
            p.kept.next;
        if (program) |*x| {
            if (p.kept.followed == null) p.kept.callers = x.files_of_sites;
            p.kept.numbers = x.id;
            p.kept.root = x.root;
            for (&x.files, p.kept.heads, rewritten) |*to, head, new| to.* = if (new) @splat(0) else head[0];
        }
        timer.lap("last capture");
        const written = if (n) |x| try leave(p, room, x) else null;
        // The files are as they were, and so is the program beside them.
        if (n == 0 and written == null and p.kept.followed != null) program = null;
        if (program) |*x| {
            if (p.kept.followed == null or n == 0) {
                try last.locateRows(p.kept, room, x, if (written) |left| left.rows else null);
            }
        }
        made.standing = try last.standingIn(p.kept, a, made, written, if (program) |*x| x else null);
        timer.lap("kept save");
        var strange: ?anyerror = null;
        if (program) |*x| {
            _ = try Image.save(
                {},
                &strange,
                &.{},
                p.kept.backing,
                s.io,
                Io.Dir.cwd(),
                try programOf(a, p.path),
                p.key,
                x,
                0,
            );
        }
        timer.lap("last save");
    }

    /// The file is never in memory as a whole.
    fn leave(p: *Place, a: A, n: u1) !?Kept.Left {
        const io = p.shelf.io;
        // The walk can have begun the first one.
        if (p.early.file == null) p.early.file = try .open(io, try fileOf(a, p.path, n));
        const file = &p.early.file.?;
        const left = try p.kept.save(a, n, file.sink()) orelse return null;
        const failed = file.failed.load(.monotonic);
        if (failed != 0) return @as(Io.File.WritePositionalError, @errorCast(@errorFromInt(failed)));
        try publication.replace(io, &file.tmp, false);
        if (left.file == 0) {
            Io.Dir.cwd().deleteFile(io, try fileOf(a, p.path, 1)) catch |err| if (err != error.FileNotFound) return err;
        }
        return left;
    }

    const File = struct {
        io: Io,
        tmp: Io.File.Atomic,
        failed: std.atomic.Value(u16) = .init(0),

        /// `path` outlives it.
        fn open(io: Io, path: []const u8) !File {
            return .{
                .io = io,
                .tmp = try publication.stage(io, Io.Dir.cwd(), path, &.{}, .{ .kind = .private, .make_path = true }),
            };
        }

        fn sink(f: *File) Sink {
            return .{ .of = f, .put = put };
        }

        fn put(context: *anyopaque, at: u64, bytes: []const u8) void {
            const f: *File = @ptrCast(@alignCast(context));
            f.tmp.file.writePositionalAll(f.io, bytes, at) catch |err| f.failed.store(@intFromError(err), .monotonic);
        }
    };

    /// The new first file while the program is walked. See `codes.zig`.
    const Early = struct {
        a: A,
        io: Io,
        path: []const u8,
        maps: *std.ArrayList(publication.Mapping),
        file: ?File = null,

        /// None where a file that is open cannot be memory as well.
        fn interface(e: *Early) ?codes.Early {
            return if (builtin.os.tag == .windows) null else .{ .of = e, .open = open_, .map = map };
        }

        fn open_(of: *anyopaque) ?Sink {
            const e: *Early = @ptrCast(@alignCast(of));
            // Whoever saves the program tries again, and says why it cannot be done.
            if (e.file == null) e.file = File.open(e.io, e.path) catch return null;
            return e.file.?.sink();
        }

        fn map(of: *anyopaque, at: u64, len: usize) ?codes.Bytes {
            const e: *Early = @ptrCast(@alignCast(of));
            const f = &e.file.?;
            if (f.failed.load(.monotonic) != 0) return null;
            e.maps.ensureUnusedCapacity(e.a, 1) catch return null;
            const memory, const bytes = publication.mapPart(f.tmp.file, at, len) orelse return null;
            e.maps.appendAssumeCapacity(memory);
            return @alignCast(bytes);
        }
    };
};

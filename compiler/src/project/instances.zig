//! Where the instances of a program's own crates lie between two builds: see `rust/kept.zig`. One file for each
//! program, and one for what was made since, among a fixed number that programs share, so they need no cleaning. One that
//! finds another's starts from nothing.
const std = @import("std");
const session = @import("../rust/session.zig");
const reuse = @import("../rust/reuse.zig");
const names = @import("../rust/names/crate.zig");
const mono = @import("../rust/mono/mod.zig");
const publication = @import("../store/publication.zig");
const Kept = @import("../rust/kept.zig").Kept;
const Team = @import("../fast/team.zig").Team;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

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

    const slots = 1 << 8;

    pub const Place = struct { shelf: *Shelf, path: []const u8, kept: *Kept };

    /// Null where nobody says what the package is made from.
    pub fn open(s: *Shelf, a: A, backing: A, db: *session.Database, root: *const names.Crate, product: *const mono.Product, team: Team) !?Place {
        const from = s.own.place orelse return null;
        // Who is the last reader of a body frees it, so its instances are made one by one.
        if (db.passing) |p| if (p.until == .readers) return null;
        var h = Blake3.init(.{});
        h.update("instances 2");
        h.update(&from.name);
        h.update(std.mem.asBytes(&@as(u64, root.options.name.len)));
        h.update(root.options.name);
        h.update(std.mem.asBytes(&@as(u32, @backingInt(root.options.id))));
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
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/instances-2/{x:0>2}", .{ s.home, name[0] });
        comptime std.debug.assert(slots == 1 << 8);
        try s.maps.ensureUnusedCapacity(a, 2);
        var files: Kept.Files = @splat(&.{});
        for (&files, 0..) |*to, i| if (try publication.map(s.io, Io.Dir.cwd(), try fileOf(a, path, @intCast(i)))) |memory| {
            s.maps.appendAssumeCapacity(memory);
            to.* = memory;
        };
        if (s.past == null) s.past = s.own.past orelse .{ .key = from.key };
        const kept = try Kept.open(a, backing, db, &s.past.?, key, files, team);
        s.shared.join(kept, .{ .target = product.target, .panic = try root.options.panics(), .code = true, .obligations = db.obligations });
        return .{ .shelf = s, .path = path, .kept = kept };
    }

    fn fileOf(a: A, path: []const u8, n: u1) ![]const u8 {
        return if (n == 0) path else std.mem.concat(a, u8, &.{ path, "-since" });
    }

    /// After the program is linked, or was refused.
    pub fn close(p: Place, a: A, whole: bool) !void {
        const s = p.shelf;
        defer p.kept.close();
        if (!whole) p.kept.shared = null;
        s.past.?.facts = p.kept.reuse.facts;
        s.past.?.lanes = try p.kept.finish(a);
        if (!whole) return;
        const left = try p.kept.save(a) orelse return;
        try publication.write(s.io, Io.Dir.cwd(), try fileOf(a, p.path, left.file), left.parts, .{ .kind = .private, .make_path = true });
        if (left.file == 0) Io.Dir.cwd().deleteFile(s.io, try fileOf(a, p.path, 1)) catch |err| if (err != error.FileNotFound) return err;
    }
};

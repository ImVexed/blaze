//! What Zig builds the first time it links: its runtime library, the start files and the names of the C library. A
//! script begins with an empty cache, so each script would build them again. They are built once for each kind of link,
//! from an empty program of ours, so nothing of a script gets into them. A script's cache then gets a copy: a script
//! that names a file there as an output spoils only its own.
//!
//!   DIR/cache   Zig's cache: `h` has the records, `o` what they stand for, and `b` sources that Zig wrote
//!   DIR/KIND    says that the cache has what this kind of link needs
//!
//! Zig writes the paths of its cache and of the directory it starts in into what it builds. They are the same for all
//! kinds, so a program does not depend on which kind came first.
const std = @import("std");
const cache = @import("cache.zig");
const Io = std.Io;
const Dir = Io.Dir;
const A = std.mem.Allocator;
const mem = std.mem;
const S = []const u8;
const join = std.fs.path.join;

pub const Kind = struct {
    /// What starts the tool.
    words: []const S,
    /// The name of its file in DIR.
    name: S,

    /// Null if `command` links nothing. Zig compares all that a library depends on, so a flag that is missing here
    /// costs time and nothing else: Zig then builds a library of its own.
    pub fn of(a: A, command: []const S) error{OutOfMemory}!?Kind {
        if (command.len < 3 or !mem.eql(u8, command[1], "-target")) return null;
        for ([_]S{ "cc", "c++" }) |name| {
            if (mem.eql(u8, command[0], name)) break;
        } else return null;
        var words: std.ArrayList(S) = .empty;
        try words.appendSlice(a, command[0..3]);
        var level: ?S = null;
        for (command[3..]) |arg| {
            for ([_]S{ "-c", "-S", "-E", "-M", "-MM", "-r", "-v", "-?", "-dumpversion", "-dumpmachine" }) |other| {
                if (mem.eql(u8, arg, other)) return null;
            }
            // Zig has one runtime for all levels that make a program fast.
            if (mem.startsWith(u8, arg, "-O")) level = if (arg.len != 3) null else switch (arg[2]) {
                '1', '2', '3' => "-O2",
                's', 'z' => "-Os",
                else => null,
            };
            for ([_]S{ "-m", "-fsanitize", "-fno-sanitize" }) |start| {
                if (mem.startsWith(u8, arg, start)) break;
            } else continue;
            try words.append(a, arg);
        }
        if (level) |arg| try words.append(a, arg);
        var h = std.crypto.hash.Blake3.init(.{});
        for (words.items) |word| cache.add(&h, word);
        return .{ .words = words.items, .name = try a.dupe(u8, std.fmt.bytesToHex(cache.finish(&h), .lower)[0..32]) };
    }
};

/// Copies to the cache at `to` what `kind` needs and it lacks, and builds that first if no link was of this kind
/// before. Other tools may use `to` meanwhile. `tool.link(a, source, out, store, command)` runs a command and says
/// whether it ended well. If it did not, this says so, and a script's own command will tell what is wrong.
pub fn give(a: A, io: Io, dir: S, kind: Kind, to: S, tool: anytype) !bool {
    const cwd = Dir.cwd();
    const store = try join(a, &.{ dir, "cache" });
    const source = try join(a, &.{ dir, "source" });
    const out = try join(a, &.{ dir, "out" });
    for ([_]S{ store, source, out }) |path| try cwd.createDirPath(io, path);
    // Another script may want the same at this moment.
    const lock = try cwd.createFile(io, try join(a, &.{ dir, "lock" }), .{ .lock = .exclusive });
    defer lock.close(io);
    const mark = try join(a, &.{ dir, kind.name });
    cwd.access(io, mark, .{}) catch |err| {
        if (err != error.FileNotFound) return err;
        const program = "empty.c";
        try cwd.writeFile(io, .{
            .sub_path = try join(a, &.{ source, program }),
            .data = "int main(void) { return 0; }\n",
        });
        const command = try mem.concat(a, S, &.{ kind.words, &.{ program, "-o", try join(a, &.{ out, "empty" }) } });
        if (!try tool.link(a, source, out, store, command)) return false;
        try cwd.writeFile(io, .{ .sub_path = mark, .data = "" });
    };
    // A record comes after all that it names.
    for ([_]S{ "b", "o", "h" }) |name| {
        const place = try join(a, &.{ to, name });
        try cwd.createDirPath(io, place);
        var new = try cwd.openDir(io, place, .{});
        defer new.close(io);
        var old = cwd.openDir(io, try join(a, &.{ store, name }), .{ .iterate = true }) catch |err|
            if (err == error.FileNotFound) continue else return err;
        defer old.close(io);
        var it = old.iterate();
        while (try it.next(io)) |entry| switch (entry.kind) {
            .file => {
                const part = try mem.concat(a, u8, &.{ entry.name, ".part-", kind.name });
                try old.copyFile(entry.name, new, part, io, .{});
                new.renamePreserve(part, new, entry.name, io) catch |err| {
                    if (err != error.PathAlreadyExists) return err;
                    try new.deleteFile(io, part);
                };
            },
            .directory => {
                new.createDir(io, entry.name, .default_dir) catch |err|
                    if (err == error.PathAlreadyExists) continue else return err;
                var one = try old.openDir(io, entry.name, .{ .iterate = true });
                defer one.close(io);
                var files = one.iterate();
                while (try files.next(io)) |file| {
                    const path = try join(a, &.{ entry.name, file.name });
                    try old.copyFile(path, new, path, io, .{});
                }
            },
            else => {},
        };
    }
    return true;
}

test "rust.host a link has the kind of its target, its processor and its level" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = [_]S{ "cc", "-target", "x86_64-linux-gnu" };
    for ([_]struct { []const S, ?[]const S }{
        .{ &.{ "a.c", "-o", "a" }, &.{} },
        .{ &.{ "-O1", "-g", "a.o", "-O3", "-lm", "-MMD" }, &.{"-O2"} },
        .{ &.{ "-O2", "-Oz", "-mavx2", "a.c" }, &.{ "-mavx2", "-Os" } },
        .{ &.{ "-O2", "-O0", "a.c" }, &.{} },
        .{ &.{ "-O2", "-c", "a.c" }, null },
        .{ &.{ "-E", "a.c" }, null },
    }) |case| {
        const kind = try Kind.of(a, try mem.concat(a, S, &.{ &start, case[0] }));
        const want = case[1] orelse {
            try t.expect(kind == null);
            continue;
        };
        const words = try mem.concat(a, S, &.{ &start, want });
        try t.expectEqual(words.len, kind.?.words.len);
        for (words, kind.?.words) |one, two| try t.expectEqualStrings(one, two);
    }
    try t.expect(try Kind.of(a, &.{ "ar", "rcs", "liba.a", "a.o" }) == null);
}

//! The crates of the program itself, as the last whole check without a fault read them, in one file that the next check
//! or build maps. Edited bodies and new functions go into them (`names/splice.zig`), and a crate with any other edit is
//! read again into them (`renewal.zig`). Where the crates themselves are others, or most of them would be read again,
//! all are read from their sources as if this file was not there. It lies on the names of the library and of the
//! dependencies, so only their files are in its key. It holds no terms and no answers. So the images of what builds
//! found out about these can get other bytes, and it does not need them: a first build leaves one too.
const std = @import("std");
const dense = @import("../store/dense.zig");
const heap_image = @import("../store/heap_image.zig");
const publication = @import("../store/publication.zig");
const session = @import("../rust/session.zig");
const names = @import("../rust/names/crate.zig");
const check = @import("../rust/check.zig");
const reuse = @import("../rust/reuse.zig");
const facts = @import("../rust/facts.zig");
const reads = @import("../rust/types/reads.zig");
const verdicts = @import("verdicts.zig");
const splice = @import("../rust/names/splice.zig");
const no = splice.no;
const library_names = @import("library_names.zig");
const library_image = @import("library_image.zig");
const mono = @import("../rust/mono/mod.zig");
const ssa = @import("../ir/ssa/mod.zig");
const files = @import("files.zig");
const Settled = @import("settled.zig").Settled;
const Library = @import("library.zig").Library;
const Global = @import("../rust/types/ty.zig").Global;
const Key = @import("../rust/items/index.zig").Key;
const Renewal = @import("renewal.zig").Renewal;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const sources = @import("sources");
const Place = library_names.Place;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const Io = std.Io;
const debug = std.debug;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const meta = std.meta;
const kept = @import("../rust/kept.zig");
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;

/// A file that the check read, or did not find, and the crates that asked for it, by their place among the program's
/// own.
const File = struct { path: S, is: ?files.Witness.Identity, in: []const u32 };

pub const Root = struct {
    symbols: heap_image.Grown(names.Symbols),
    on: On,
    global: *Global,
    /// Nobody asked it anything. It knows where impls are.
    db: *session.Database,
    files: []const File,
    base: reuse.Base,
    /// By the place of a crate.
    written: []const splice.Written,
};
/// Symbols keep their numbers in a row of images of the library (`library_image.Root.row`), and there these have a
/// place.
const On = struct {
    /// The image that they came from, or null where there was none.
    above: ?u64,
    /// Each image of the library with this number in its row has them.
    in: u64,
};
pub const Image = heap_image.Image(Root, sources.library_errors || library_names.usual_errors, 4);

/// So many bodies that differ from an image of `bodies` cost more than a new one: each edit asks for all of them again,
/// and a new one asks for all bodies once. A small image is soon made, but not for each of a few edits.
fn most(bodies: usize) usize {
    return @max(32, bodies / 4);
}

/// How many new methods the index has room for before it copies all.
const methods_ahead = 32;

pub const Program = struct {
    /// Only the latest plan in a record's slot has a comparison for the next check.
    pub const Record = struct {
        key: [32]u8,
        slot: u16,

        pub fn of(record: *const Settled) Record {
            return .{ .key = record.key, .slot = record.slot };
        }
    };

    record: Record,
    /// What was edited since the last check without a fault. Null where nobody knows all of it: no image is used then.
    compared: ?Settled.Compared,
    /// Why nobody knows it.
    against: Settled.Against = .{},
    witness: *files.Witness,
    /// How many of the files of `witness` are of what lies below, which has a key, and how many the crates are read
    /// from. A build looks for more after them.
    below: usize = 0,
    read: ?usize = null,
    /// Why the crates are read from their sources.
    whole: S = "",
    /// What `keep` needs once nobody waits for this build.
    left: ?Left = null,
    /// By unit of the plan, once they are read.
    built: []const ?*const names.Crate = &.{},
    db: ?*session.Database = null,
    image: ?Image = null,
    /// Why there is an image, and it was not used, though nothing is wrong with the program.
    refused: ?anyerror = null,
    own: verdicts.Own = .{},
    /// Crates whose source lists were searched for edits.
    scanned: usize = 0,
    /// See `instances.Shelf`.
    maps: ArrayList(publication.Mapping) = .empty,

    pub const Left = struct { front: session.Session, db: *const session.Database, report: check.Report, lanes: usize };

    pub fn format(p: *const Program, w: *Io.Writer) Io.Writer.Error!void {
        if (p.own.edit) |e| {
            try w.print("put {d} edited function{s} into the crates of an earlier build", .{
                e.edited.len,
                if (e.edited.len == 1) "" else "s",
            });
            if (e.crates.len != 0) try w.print(" and read {d} of them again", .{e.crates.len});
            return;
        }
        try w.writeAll("read all of the package: ");
        if (p.compared == null) try p.against.format(w) else try w.writeAll(p.whole);
    }

    /// The crates are checked, and `witness` has their files.
    pub fn checked(p: *Program) void {
        p.read = p.witness.files.count();
    }

    /// Nothing of the program is asked any more.
    pub fn close(p: *Program) void {
        if (p.image) |x| x.close();
        p.image = null;
        for (p.maps.items) |memory| publication.unmap(memory);
        p.maps = .empty;
    }

    /// Null where the names below are in no image.
    fn placeOf(p: *const Program, l: *const Library, lanes: usize) ?Place {
        var place = l.place orelse return null;
        const lower = l.names orelse return null;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("program 3");
        h.update(&sources.library);
        h.update(&p.record.key);
        const under: [2]u64 = .{
            lower.identity(),
            if (l.dependencies) |d| (d.names orelse return null).identity() else 0,
        };
        h.update(dense.one(&under));
        h.update(dense.one(&@as(u64, lanes)));
        h.final(&place.key);
        place.kind = .{ .program = p.record.slot };
        return place;
    }

    /// Gives `plan` and `front` all crates that they still lack. False where those have to be read.
    pub fn put(
        p: *Program,
        a: A,
        backing: A,
        l: *Library,
        plan: *session.Plan,
        front: *session.Session,
        reader: files.Reader,
        pool: *WorkPool,
    ) !bool {
        p.below = p.witness.files.count();
        const compared = p.compared orelse return false;
        p.whole = "the names of the library or the dependencies have no image";
        const place = p.placeOf(l, pool.threadCount()) orelse return false;
        p.whole = "its image is refused";
        const image = place.map(Image, a) catch |err| {
            p.refused = err;
            return false;
        } orelse {
            p.whole = "it has no image on what lies below it now";
            return false;
        };
        const row = l.row();
        const known = std.mem.findScalar(u64, row, image.root.on.in) != null;
        if (!known and (row.len == 0 or image.root.on.above != row[row.len - 1])) {
            p.whole = "another program gave names to the library since its image was written";
            image.close();
            return false;
        }
        const symbols = front.symbols;
        const before = symbols.*;
        if (!known) symbols.* = image.root.symbols.it.*;
        p.edit(compared, a, backing, image.root, plan, front, reader, pool) catch |err| {
            // Those of the library can have more by now, and keep them.
            if (!known) symbols.* = before;
            image.close();
            if (err != error.NotSpliced) return err;
            p.whole = splice.refusal;
            return false;
        };
        if (!known) l.mounted = image.root.on.in;
        p.whole = "";
        p.image = image;
        p.db = image.root.db;
        return true;
    }

    fn edit(
        p: *Program,
        compared: Settled.Compared,
        a: A,
        backing: A,
        root: *Root,
        plan: *session.Plan,
        front: *session.Session,
        reader: files.Reader,
        pool: *WorkPool,
    ) !void {
        const db = root.db;
        const lower = front.base.?;
        const own = db.crates.unkept[lower.crates.unkept.len..];
        db.scratch = backing;
        db.base = lower;
        db.index.base = &lower.index;
        db.above = &@import("../rust/mono/mod.zig").above;
        try db.memo.staff(@intCast(pool.threadCount()));
        root.global.mount(lower.types.global);
        var witness: files.Witness = .{ .a = a, .io = reader.io };
        var again = reader;
        again.witness = &witness;
        var texts: StringHashMapUnmanaged(S) = .empty;
        var r: Renewal = try .init(a, reader.io, db, plan, own, root.written, &texts);
        const unknown = try changed(compared, a, root, again, &texts, &r);
        const before = try a.dupe(?*const names.Crate, plan.built);
        errdefer @memcpy(plan.built, before);
        const crates = front.crates.items.len;
        errdefer front.crates.items.len = crates;
        try files.renew(plan, front, again, pool, &r);
        p.scanned = r.scanned;
        for (unknown) |file| {
            if (!witness.files.contains(file)) {
                return no("the last build read other files than the one that left the image");
            }
        }
        if (r.edited.items.len > most(root.base.bodies)) {
            return no("too many functions changed since the image was written");
        }
        const asked = try a.create(reads.Reads);
        asked.* = .{ .a = a, .offsets = db.offsets, .below = lower.definitions.len, .width = reuse.width };
        const sought = if (r.crates.items.len == 0)
            try spliced(a, backing, db, asked, &r)
        else
            try rebuilt(a, backing, db, asked);
        // Nothing fails from here on but for memory.
        for (root.files) |file| {
            if (!texts.contains(file.path) or !witness.files.contains(file.path)) {
                const row = compared.files.get(file.path).?;
                const gone = row.kind == .missing or compared.edited.contains(file.path);
                try p.witness.files.put(p.witness.a, file.path, if (gone) null else row.is);
            }
        }
        for (witness.files.keys(), witness.files.values()) |file, is| try p.witness.files.put(p.witness.a, file, is);
        const refresh = r.crates.items.len != 0 and !r.has_position_only_splice;
        if (refresh) {
            // Keep the readers of untouched files as well as the new reads. The next edit
            // needs both, including the crates that looked for a file and did not find it.
            for (root.files) |file| {
                for (file.in) |at| {
                    const id = own[at].options.id;
                    if (std.mem.findScalar(@TypeOf(id), r.crates.items, id) == null)
                        try p.witness.asked(file.path, @intCast(r.units[at]));
                }
            }
            for (witness.units.keys()) |x| try p.witness.asked(witness.files.keys()[x.file], x.unit);
        }
        if (witness.unsure) p.witness.unsure = true;
        // What an edited crate asks its macros now comes on top.
        for (compared.trees.keys(), compared.trees.values()) |dir, is| try p.witness.tree(dir, is);
        front.global = root.global;
        p.own.edit = .{
            .base = &root.base,
            .edited = r.edited.items,
            .added = r.added.items,
            .gone = r.gone.items,
            .around = r.around.items,
            .crates = r.crates.items,
            .refresh = refresh,
            .sought = sought,
            .reads = asked,
        };
    }

    /// Reads the sources that changed since the image was written, and marks the crates that asked for another file
    /// that did. Gives the changed files that the image does not know.
    fn changed(
        compared: Settled.Compared,
        a: A,
        root: *const Root,
        again: files.Reader,
        texts: *StringHashMapUnmanaged(S),
        r: *Renewal,
    ) ![]const S {
        var known: StringHashMapUnmanaged(void) = .empty;
        for (root.files) |file| {
            try known.put(a, file.path, {});
            const row = compared.files.get(file.path) orelse
                return no("the last build read other files than the one that left the image");
            const is: ?files.Witness.Identity = if (row.kind == .missing) null else row.is;
            if (!compared.edited.contains(file.path)) {
                if (meta.eql(is, file.is)) continue;
                if (compared.rewritten.get(file.path)) |then| {
                    if (meta.eql(file.is, @as(?files.Witness.Identity, then))) continue;
                }
            }
            if (file.in.len == 0) return no("a file changed that no crate asked for");
            const text: ?S = if (!row.kind.editable()) null else again.ofAny(a, file.path) catch |err| switch (err) {
                error.OutOfMemory => return err,
                // Whoever still asks for it says why it cannot be read.
                else => null,
            };
            if (text) |src| try texts.put(a, file.path, src);
            for (file.in) |at| {
                if (text == null or !source(root.db.crates.unkept[root.db.base.?.crates.unkept.len + at], file.path)) {
                    r.must.set(at);
                } else r.touched.set(at);
            }
        }
        var out: ArrayList(S) = .empty;
        var it = compared.edited.keyIterator();
        while (it.next()) |file| if (!known.contains(file.*)) try out.append(a, file.*);
        return out.items;
    }

    fn source(c: *const names.Crate, file: S) bool {
        var it = c.texts.valueIterator();
        while (it.next()) |text| if (std.mem.eql(u8, text.file, file)) return true;
        return false;
    }

    /// What the index says else now, where only bodies and new functions came into the crates.
    fn spliced(a: A, backing: A, db: *session.Database, asked: *reads.Reads, r: *const Renewal) ![]const Key {
        var methods: ArrayList(@import("../rust/items/index.zig").New) = .empty;
        var new: std.AutoHashMapUnmanaged(session.Def, void) = .empty;
        for (r.added.items) |d| try new.put(a, d, {});
        for (r.added.items) |d| {
            const row = db.crates.unkept[d.crate].row(d);
            if (row.kind == .assoc_fn and !new.contains(row.parent)) {
                try methods.append(a, .{ .impl = row.parent, .item = d, .name = row.name });
            }
        }
        const named = try db.index.extend(a, methods.items) orelse return no("there is no room for more methods");
        return std.mem.concat(a, Key, &.{ named, try renewed(a, backing, db, asked, r.gone.items, r.added.items) });
    }

    /// The same where a crate was read again. Any of its impls can have another header now, so the index is made anew,
    /// and all that it said or says is sought: `reuse.zig` compares it.
    fn rebuilt(a: A, backing: A, db: *session.Database, asked: *reads.Reads) ![]const Key {
        const old = db.index;
        db.index = .{ .base = old.base };
        db.indexed = false;
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        q.reads = asked;
        defer asked.finish();
        defer @import("../rust/body/mod.zig").stored.release(&q);
        q.buildIndexOf(db.definitions[db.base.?.definitions.len..]) catch |err|
            return if (err == error.OutOfMemory) err else no("an impl has a fault");
        if (q.faults.items.len != 0) return no("an impl has a fault");
        var keys: ArrayList(Key) = .empty;
        try keys.append(a, .providers);
        for ([_]*const @TypeOf(old){ &old, &db.index }) |index| {
            var it = index.ranges.keyIterator();
            while (it.next()) |key| {
                if (index == &old or !old.ranges.contains(key.*)) try keys.append(a, key.*);
            }
        }
        return keys.items;
    }

    /// What the index says else now, for impls and traits in bodies. An impl whose header has a fault says so in a new
    /// crate.
    fn renewed(
        a: A,
        backing: A,
        db: *session.Database,
        asked: *reads.Reads,
        gone: []const session.Def,
        added: []const session.Def,
    ) ![]const Key {
        // The key of the index for these is of all of them at once.
        for ([_][]const session.Def{ gone, added }) |list| {
            for (list) |d| {
                if (facts.provides(db.crates.unkept[d.crate], d)) {
                    return no("a function that defines a symbol came or went");
                }
            }
        }
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        q.reads = asked;
        defer asked.finish();
        defer @import("../rust/body/mod.zig").stored.release(&q);
        const keys = db.index.renew(&q, gone, added) catch |err|
            return if (err == error.OutOfMemory) err else no("an impl in an edited body has a fault");
        return if (q.faults.items.len != 0)
            no("an impl in an edited body has a fault")
        else
            keys orelse no("an impl in an edited body changes how impls are found");
    }

    /// By file from `below` on, the crates that asked for it. `first` is the first of the program's own.
    fn askers(p: *const Program, a: A, read: usize, first: @import("../rust/ids.zig").Crate) ![]const ArrayList(u32) {
        const out = try a.alloc(ArrayList(u32), read - p.below);
        @memset(out, .empty);
        for (p.witness.units.keys()) |x| {
            if (x.file < p.below or x.file >= read) continue;
            const c = p.built[x.unit] orelse continue;
            const at = @backingInt(c.options.id) - @backingInt(first);
            try out[x.file - p.below].append(a, at);
        }
        return out;
    }

    /// Whether the next check gets more from a new image. Not while those below it are about to change.
    fn wanted(p: *const Program, l: *const Library) bool {
        if (p.image != null and !p.own.edit.?.refresh) return false;
        return l.names != null and (l.dependencies == null or l.dependencies.?.names != null);
    }

    /// After a check that found and skipped nothing. `db` is what it asked.
    pub fn keep(
        p: *const Program,
        a: A,
        backing: A,
        l: *Library,
        front: *session.Session,
        db: *const session.Database,
        report: *const check.Report,
        lanes: usize,
    ) !void {
        if (!p.wanted(l) or p.witness.unsure) return;
        const place = p.placeOf(l, lanes) orelse return;
        var timer = @import("../accel/platform.zig").Timer.start();
        const base = try check.base(a, backing, db, &(p.own.past orelse return), report) orelse return;
        timer.lap("names base");
        const own = db.crates.unkept[front.base.?.crates.unkept.len..];
        var raw: StringHashMapUnmanaged(void) = .empty;
        for (own) |c| for (c.raw.items) |file| try raw.put(a, file, {});
        for (own) |c| {
            if (p.own.edit) |e| {
                if (std.mem.findScalar(@TypeOf(c.options.id), e.crates, c.options.id) == null) continue;
            }
            try splice.prepare(backing, @constCast(c), &raw);
        }
        timer.lap("names ready");
        // One that has no answers and no terms.
        front.global = null;
        const fresh = try a.create(session.Database);
        fresh.* = try session.emptyLike(front, @intCast(lanes), db);
        fresh.index = db.index;
        // They come from terms.
        for (fresh.index.shapes) |*shape| shape.store(0, .monotonic);
        fresh.indexed = true;
        // So that a new method does not copy all.
        fresh.index.ranges = try db.index.ranges.clone(a);
        try fresh.index.ranges.ensureUnusedCapacity(a, 2 * methods_ahead);
        // An edited closure stands elsewhere, and growing copies all of its crate.
        for (fresh.places[front.base.?.offsets.len..]) |*places| try places.ensureUnusedCapacity(a, 64);
        const read = p.read orelse p.witness.files.count();
        const list = try a.alloc(File, read - p.below);
        const asked_by = try p.askers(a, read, own[0].options.id);
        for (
            list,
            p.witness.files.keys()[p.below..read],
            p.witness.files.values()[p.below..read],
            asked_by,
        ) |*to, file, is, in| to.* = .{ .path = file, .is = is, .in = in.items };
        const row = l.row();
        const on: On = .{ .above = if (row.len == 0) null else row[row.len - 1], .in = l.upcoming(place.io) };
        const written = try a.alloc(splice.Written, own.len);
        for (written, own) |*to, c| to.* = try .of(a, c);
        const root: Root = .{
            .symbols = .{ .it = front.symbols },
            .on = on,
            .global = front.global.?,
            .db = fresh,
            .files = list,
            .base = base,
            .written = written,
        };
        timer.lap("names queries");
        var strange: ?anyerror = null;
        const below = [_]S{ l.names.?.memory, if (l.dependencies) |d| d.names.?.memory else &.{} };
        _ = try place.save(Image, library_image.Above{ .bodies = true }, &strange, &below, backing, &root, 0);
        timer.lap("names save");
    }
};

/// What stands in the three files of a program, and how many functions are edited, or null for one that is read again
/// as a whole. `again` are its crates that are.
const Step = struct {
    lib: S,
    part: S,
    main: S = "fn main() {}",
    edited: ?usize,
    again: usize = 0,
    faults: ?bool = null,
};

/// `own` are the bodies that an edited function has inside it at most.
/// Each step says the same as a check from nothing.
fn compareSteps(own: usize, steps: []const Step) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    for (steps, 0..) |step, n| {
        for ([_][2]S{
            .{ "app/src/lib.rs", step.lib },
            .{ "app/src/part.rs", step.part },
            .{ "app/src/main.rs", step.main },
        }) |f|
            try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        const whole = try rig.check(a, false);
        const kept_ = try rig.check(a, true);
        errdefer debug.print("step {d}: {?t}, {?d}, {d} bodies\n{s}\n", .{
            n,
            kept_.refused,
            kept_.edited,
            kept_.bodies,
            kept_.text,
        });
        try t.expect(kept_.refused == null);
        try t.expectEqual(step.edited, kept_.edited);
        try t.expectEqual(step.again, kept_.again);
        if (step.faults) |yes| try t.expectEqual(yes, whole.faults);
        // The rest is not asked again.
        if (step.again == 0) if (step.edited) |k| try t.expect(kept_.bodies <= k + own);
        try t.expectEqualStrings(whole.text, kept_.text);
    }
}

/// A program over a small library, checked by all that a command does.
const Rig = struct {
    const t = std.testing;
    const project = @import("package.zig");
    const graph = @import("../rust/package/mod.zig");
    const Uses = @import("replay.zig").Uses;
    const core =
        \\#![feature(no_core,lang_items)] #![no_core] #[prelude_import] use prelude::rust_2021::*; pub mod prelude { pub mod rust_2021 { pub use crate::{Copy,Sized,Fn,FnMut,FnOnce}; } }
        \\#[lang="pointee_sized"] pub trait PointeeSized {} #[lang="meta_sized"] pub trait MetaSized: PointeeSized {} #[lang="sized"] pub trait Sized: MetaSized {}
        \\#[lang="copy"] pub trait Copy {} impl Copy for i32 {} impl Copy for bool {} impl<T> Copy for &T {} #[lang="tuple_trait"] pub trait Tuple {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] pub trait FnOnce<A:Tuple> { #[lang="fn_once_output"] type Output; extern "rust-call" fn call_once(self,a:A)->Self::Output; }
        \\#[lang="fn_mut"] #[rustc_paren_sugar] pub trait FnMut<A:Tuple>: FnOnce<A> { extern "rust-call" fn call_mut(&mut self,a:A)->Self::Output; }
        \\#[lang="fn"] #[rustc_paren_sugar] pub trait Fn<A:Tuple>: FnMut<A> { extern "rust-call" fn call(&self,a:A)->Self::Output; } #[lang="drop"] pub trait Drop { fn drop(&mut self); } pub fn same(x:i32)->i32 {x}
    ;
    const Maker = struct {
        dir: S,

        pub fn read(m: @This(), memory: A) !library_names.Read {
            var made = try @import("../rust/front.zig").Names.init(memory, &.{});
            const before = files.enter(.{ .io = t.io, .roots = &.{m.dir} });
            defer _ = files.enter(before);
            _ = try made.add(.{
                .id = @fromBackingInt(0),
                .symbols = made.symbols,
                .edition = .rust2021,
                .name = "core",
                .file = try fs.path.join(memory, &.{ m.dir, "lib.rs" }),
                .read = files.Reader.read,
            });
            return .{ .front = made, .plan = null };
        }

        pub fn current(_: @This(), _: Uses) !bool {
            return true;
        }
    };

    root: S,
    pool: *WorkPool,
    lanes: u32,
    app: S = "app",
    archives: []const mono.Archive = &.{},
    /// Links what the root exports, and not `start`.
    library: bool = false,
    watch: bool = false,
    compare_link: bool = false,
    test_child: bool = false,
    /// By file and row, the body that `mono.Product.standing` said to be there, in lasting numbers.
    stood: *std.AutoHashMapUnmanaged(struct { [32]u8, u32 }, u64),

    fn init(a: A, dir: Io.Dir, jobs: u16) !Rig {
        for ([_]S{ "core", "app/src", "src/dep-1.0.0/src", "home" }) |name| try dir.createDirPath(t.io, name);
        try dir.writeFile(t.io, .{ .sub_path = "core/lib.rs", .data = core });
        try dir.writeFile(t.io, .{
            .sub_path = "app/Cargo.toml",
            .data = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../src/dep-1.0.0'}\n",
        });
        try dir.writeFile(t.io, .{
            .sub_path = "src/dep-1.0.0/Cargo.toml",
            .data = "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n",
        });
        // From an image of its own.
        try dir.writeFile(t.io, .{
            .sub_path = "src/dep-1.0.0/src/lib.rs",
            .data = "pub fn one()->i32 {1} pub fn two()->i32 {one()}",
        });
        const stood = try a.create(meta.Child(@FieldType(Rig, "stood")));
        stood.* = .empty;
        return .{
            .stood = stood,
            .root = try dir.realPathFileAlloc(t.io, ".", a),
            .pool = try WorkPool.init(t.allocator, t.io, jobs),
            .lanes = jobs,
        };
    }

    /// `edited` is null for a check that did not use the image, and `bodies` is how many it asked for.
    const Said = struct {
        text: S,
        faults: bool = true,
        edited: ?usize = null,
        /// Crates that are read again beside those.
        again: usize = 0,
        refused: ?anyerror = null,
        bodies: usize = 0,
        instructions: u64 = 0,
        scanned: usize = 0,
        whole: S = "",
        code: S = "",
        linked: S = "",
        data: S = "",
        stands: bool = false,
        made: usize = 0,
        second: usize = 0,
        lost: u32 = 0,
        walked: ?S = null,
        grown: bool = false,
        grew: bool = false,
        /// The first file of instances is written again.
        renewed: bool = false,
        /// `mono.Standing.file`, and how many functions are as a row there.
        about: [32]u8 = @splat(0),
        standing: usize = 0,
        bodies_without_rows: usize = 0,
    };

    /// What is left for the next check, and what an earlier one left, only when `keeping`.
    fn check(rig: Rig, a: A, keeping: bool) !Said {
        return rig.run(a, keeping, false);
    }

    /// With `building`, also the code of `start` in the program, by the instances of the last build when `keeping`.
    fn run(rig: Rig, a: A, keeping: bool, building: bool) !Said {
        const meter = @import("../fast/meter.zig").Meter.start(.process);
        var held = heap.ArenaAllocator.init(t.allocator);
        defer held.deinit();
        const mem = held.allocator();
        const dir = try fs.path.join(mem, &.{ rig.root, "core" });
        const place: Place = try .of(mem, t.io, try fs.path.join(mem, &.{ rig.root, "home" }), dir, .own, "");
        var l: Library = try .on(mem, mem, place, Maker{ .dir = dir }, rig.lanes);
        defer l.close();
        var cache: graph.Cache = .{
            .until = null,
            .a = mem,
            .io = t.io,
            .src_dir = try fs.path.join(mem, &.{ rig.root, "src" }),
            .index_dir = rig.root,
        };
        const app = try fs.path.join(mem, &.{ rig.root, rig.app });
        var options: project.Options = .{
            .dir = app,
            .goal = .targets,
            .backing = t.allocator,
            .pool = rig.pool,
            .kept = .{ .library = &l, .published = cache.src_dir },
        };
        const ready: project.Ready = try .of(mem, &cache, null, options);
        var witness: files.Witness = .{ .a = mem, .io = t.io };
        var record: Settled = .of(t.io, rig.root, @splat(0), @splat(0), &ready, app, null, "");
        const compared: ?Settled.Compared = if (keeping)
            switch (try record.holds(mem, rig.root, ready.reader(t.io), .{ .pool = rig.pool })) {
                .no, .yes => null,
                .edited => |x| x,
            }
        else
            null;
        // Its own record, as in a build.
        const lines: ?@import("settled.zig").Programs = if (building) .{} else null;
        var program: Program = .{ .record = .of(&record), .compared = compared, .witness = &witness };
        defer program.close();
        if (keeping) options.program = &program;
        var p = ready.open(mem, &l, t.io, options, &witness) catch |err|
            return .{ .text = @errorName(err), .refused = program.refused };
        defer p.release();
        const db = program.db orelse blk: {
            const db = try mem.create(session.Database);
            db.* = try p.front.queries(rig.lanes);
            break :blk db;
        };
        // Each can wait for an answer of another.
        try t.expectEqual(rig.lanes, db.memo.waiting.items.len);
        const at: ?verdicts.At = if (keeping)
            .{ .home = rig.root, .base = place.key, .contents = if (l.dependencies) |d| d.contents else &.{} }
        else
            null;
        const report = try verdicts.judge(
            mem,
            t.allocator,
            t.io,
            db,
            try p.crates(mem),
            &p.plan,
            p.keys,
            at,
            if (keeping) &program.own else null,
            .{ .pool = rig.pool },
            if (building) .graph else .flow,
            null,
            null,
        );
        var out: Io.Writer.Allocating = .init(a);
        try @import("report.zig").write(mem, &out.writer, rig.root, "app", report);
        const bodies = db.memo.bodies.load(.monotonic);
        program.checked();
        var said: Said = .{
            .text = out.written(),
            .faults = report.status() != 0,
            .edited = if (program.own.edit) |e| e.edited.len else null,
            .again = if (program.own.edit) |e| e.crates.len else 0,
            .refused = program.refused,
            .bodies = bodies,
            .instructions = meter.spent(),
            .scanned = program.scanned,
        };
        said.whole = try a.dupe(u8, program.whole);
        if (building and report.status() == 0) {
            try rig.make(a, mem, db, p.plan.built[p.plan.built.len - 1].?, if (keeping) &program else null, &said);
        }
        if (keeping) {
            if (report.status() == 0) {
                var front = p.front;
                try record.keep(mem, l.uses, &witness, try p.made(mem), lines);
                try program.keep(mem, t.allocator, &l, &front, db, &report, rig.lanes);
            }
            said.grew = try l.keep(t.allocator) != null;
        }
        return said;
    }

    /// All that a program has beside the bodies of its functions.
    fn dataOf(a: A, product: *const mono.Product) !S {
        var out: Io.Writer.Allocating = .init(a);
        const w = &out.writer;
        inline for (comptime meta.fieldNames(@TypeOf(product.module))) |name| {
            if (comptime for ([_]S{ "functions", "extern_sym_map", "traces" }) |x| {
                if (std.mem.eql(u8, x, name)) break true;
            } else false) continue;
            const x = &@field(product.module, name);
            const list = @typeInfo(@TypeOf(x.*)) == .@"struct" and @hasField(@TypeOf(x.*), "items");
            try w.print("{s} {any}\n", .{ name, if (list) x.items else x.* });
        }
        try w.print("{any}\n{any}\n{any}\n{any}\n", .{ product.entry, product.begins, product.spans, product.threads });
        for (product.module.functions.items) |*f| try w.print("{any} {any}\n", .{ f.attrs, f.system_heap });
        return out.written();
    }

    /// What an edit brought up to date is what somebody finds who reads all.
    fn expectKnown(a: A, k: *kept.Kept, team: @import("../fast/team.zig").Team) !void {
        const f = &k.reuse.facts;
        const whole = try f.buckets(a);
        const known = try k.known();
        try t.expectEqual(whole.count(), known.buckets.count());
        var it = whole.iterator();
        while (it.next()) |e| {
            try t.expectEqual(e.value_ptr.*, known.buckets.get(e.key_ptr.*) orelse return error.TestUnexpectedResult);
        }
        try t.expectEqualSlices(
            @import("../rust/said.zig").Said,
            try @import("../rust/said.zig").each(a, f, team),
            known.said,
        );
    }

    fn make(rig: Rig, a: A, mem: A, db: *session.Database, root: *const names.Crate, by: ?*Program, said: *Said) !void {
        var product: mono.Product = .{
            .archives = rig.archives,
            .library = rig.library,
            .test_child = rig.test_child,
            .roots = if (rig.library)
                &.{}
            else
                &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
        };
        var shelf: ?@import("instances.zig").Shelf = if (by) |x|
            .{ .io = t.io, .home = rig.root, .own = &x.own, .maps = &x.maps }
        else
            null;
        defer if (shelf) |*s| s.deinit();
        if (shelf) |*s| s.last = true;
        var place = if (shelf) |*s|
            (try s.open(mem, t.allocator, db, root, &product, @splat(0), .{ .pool = rig.pool })).?
        else
            null;
        const kept_ = if (place) |x|
            x.kept
        else
            try kept.Kept.open(mem, mem, t.allocator, db, null, @splat(9), @splat(&.{}), .{
                .pool = rig.pool,
            });
        defer if (place == null) kept_.close();
        kept_.at_once = 3;
        said.stands = kept_.proof != null;
        try expectKnown(mem, kept_, .{ .pool = rig.pool });
        product.kept = try kept_.keeper();
        errdefer debug.print("fault {?s}\n", .{product.fault});
        try mono.fromDatabase(mem, db, root, rig.pool, &product, null);
        product.kept = null;
        if (product.linked) |*l| {
            if (l.notes == .none and kept_.followed == null) {
                debug.print("notes: {s}\n", .{l.notes.none});
                return error.TestUnexpectedResult;
            }
        }
        said.data = try dataOf(a, &product);
        if (rig.compare_link) {
            const native_build = @import("../codegen/native.zig");
            const image = try native_build.emit(mem, .x86_64_linux, &product.module, .build);
            said.linked = try image.link(a, 0, "app");
        }
        said.code = try a.dupe(
            u8,
            (try @import("../codegen/x86_64.zig").compileModule(mem, &product.module, .native)).bytes.items,
        );
        if (place) |*x| {
            // An instance finds what it read by name, so nothing that is gone has one.
            const called = &x.kept.reuse.facts;
            for (called.names, db.definitions[called.below..]) |name, d| {
                try t.expect(d != @TypeOf(d).none or name == 0);
            }
            if (rig.watch) x.kept.watch(product.owners);
            said.lost = x.kept.lost;
            said.walked = if (x.kept.followed == null) x.kept.walked else null;
            said.grown = x.kept.next != null;
            said.renewed = x.kept.many();
            for (x.kept.used.items) |i| switch (i.from) {
                .made => said.made += 1,
                .held => |at| said.second += at.file,
            };
            try meta.Child(@TypeOf(shelf)).close(x, mem, &product);
            // What comes next needs nothing of what the walk left.
            if (!rig.library) try t.expectEqual(0, shelf.?.room.capacity());
            try rig.native(a, mem, &product);
            if (product.standing) |s| {
                said.about = s.file;
                for (s.rows) |row| said.standing += @intFromBool(row != std.math.maxInt(u32));
                said.bodies_without_rows = product.module.functions.items.len - said.standing;
            }
        }
    }

    /// Changes a byte of each body in the first file of instances.
    fn damage(rig: Rig, a: A) !void {
        const store = try fs.path.join(a, &.{ rig.root, ".blaze", "store" });
        var dir = try Io.Dir.cwd().openDir(t.io, store, .{ .iterate = true });
        defer dir.close(t.io);
        var walker = try dir.walk(a);
        defer walker.deinit();
        var found: usize = 0;
        while (try walker.next(t.io)) |e| {
            if (!std.mem.startsWith(u8, e.path, "instances") or e.kind != .file) continue;
            const name = e.basename;
            if (std.mem.endsWith(u8, name, "-since") or std.mem.find(u8, name, "-program") != null) continue;
            const bytes = try dir.readFileAlloc(t.io, e.path, a, .limited(1 << 30));
            const aligned = try a.alignedAlloc(u8, .@"16", bytes.len);
            @memcpy(aligned, bytes);
            const part: kept.Kept.Part = .of(aligned);
            for (part.places) |x| {
                if (x.len != 0) @constCast(part.code)[@intCast(x.at + x.len - 1)] ^= 1;
            }
            try dir.writeFile(t.io, .{ .sub_path = e.path, .data = aligned });
            found += part.places.len;
        }
        try t.expect(found > 1);
    }

    /// The native part makes only the functions that this build has in no row, and those that see them.
    fn native(rig: Rig, a: A, mem: A, product: *const mono.Product) !void {
        const build = @import("../codegen/native.zig");
        const m = &product.module;
        if (product.standing) |x| {
            const own: ssa.Numbers = .{
                .functions = &.{},
                .symbols = &.{},
                .threads = &.{},
                .rodata = .{},
                .globals = .{},
            };
            const both: ssa.numbers.Both = try .init(
                mem,
                x.numbers orelse &own,
                m.functions.items.len,
                m.extern_syms.items.len,
                m.threads.offsets.len,
            );
            const back: @import("../rust/mono/renumber.zig").Map = .{
                .numbers = both.lasting,
                .pieces = &.{},
                .wanted = &.{},
                .places = &.{},
                .askers = &.{},
                .ends = @splat(0),
                .first = @splat(0),
            };
            for (x.rows, 0..) |row, i| {
                if (row != std.math.maxInt(u32)) {
                    var body = try m.functions.items[if (x.numbers) |n| n.functions[i] else i].clone(mem);
                    if (x.numbers != null) try back.body(&body);
                    // These come later, from the definition of the function.
                    body.attrs = .{};
                    body.system_heap = .unknown;
                    const digest = ssa.digest.of(&body);
                    const slot = try rig.stood.getOrPutValue(a, .{ x.file, row }, digest);
                    try t.expectEqual(slot.value_ptr.*, digest);
                }
            }
        }
        var hits: usize = 0;
        const target = @import("../codegen/executable.zig").Target.host orelse return;
        const own = try build.build(mem, t.io, rig.root, target, m, &hits, .{
            .name = "app",
            .origin = if (product.standing) |x| .{ .file = x.file, .rows = x.rows, .numbers = x.numbers } else null,
        });
        const fresh = try build.emit(mem, target, m, .build);
        try t.expectEqualSlices(u8, try fresh.link(mem, 0, "app"), try own.link(mem, 0, "app"));
    }
};

test "rust.reuse a check of edited bodies in the image of a program says the same as one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part; pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} }\npub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn some()->impl Of {";
    const tail =
        "}\npub fn uses()->i32 {some().of()} pub fn takes(x:&'static i32)->&'static i32 {x}\npub fn last()->i32 {";
    const part = "pub fn inner()->i32 {crate::uses()}";
    const same = head ++ "One(1)" ++ tail ++ "3}";
    const main = "use app::Of; fn main() { let _x=app::some().of(); }";
    const Row = struct { lib: S = same, part: S = part, main: S = main, edited: ?usize, again: usize = 0 };
    const rows = [_]Row{
        // Nothing was edited, so nobody looks for an image.
        .{ .edited = null },
        .{ .edited = null },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 4)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "/* moved */ with(|x| x)}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}", .edited = 1 },
        // Closures and constants more than the image has, and fewer.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| x))}", .edited = 1 },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| const { 1 })) ; let a=[1; 2]; with(|z| 1)}",
            .edited = 1,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| const { true })) ; let a=[1; 2]; with(|z| z.no)}",
            .edited = 1,
        },
        .{ .lib = head ++ "One(1)" ++ tail ++ "3}", .edited = 0 },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| 2)}",
            .part = "pub fn inner()->i32 { let f=|x:i32| x; f(crate::with(f))}",
            .edited = 2,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y| y))}",
            .part = "pub fn inner()->i32 { 7}",
            .edited = 2,
        },
        // Faults, with where they are.
        .{ .lib = head ++ "One(1)" ++ tail ++ "with(|x| with(|y|\n  true))}", .edited = 1 },
        // A refusal that names a closure which comes before those of the image: it cannot say the number of a
        // definition.
        .{ .lib = head ++ "let _n: i32 = |z: i32| z; One(1)" ++ tail ++ "with(|x| 2)}", .edited = 2 },
        // A name that is not there.
        .{ .lib = head ++ "One(1)" ++ tail ++ "nothing(); with(|x| with(|y| 1))}", .edited = 1 },
        // And a wrong type in a crate that uses this one, which nobody looks at then.
        .{
            .lib = head ++ "One(1)" ++ tail ++ "nothing(); with(|x| with(|y| 1))}",
            .main = "use app::Of; fn main() { let _x: bool=app::some().of(); }",
            .edited = 2,
        },
        .{
            .lib = head ++ "One(1)" ++ tail ++ "let z=3; let _y=takes(&z); with(|x| with(|y| 1))}",
            .main = "use app::Of; fn main() { let _x: bool=app::some().of(); }",
            .edited = 2,
        },
        // The type behind `impl Of` is what others read of this body.
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "One(1)" ++ tail ++ "3}",
            .edited = 0,
            .again = 1,
        },
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "Two" ++ tail ++ "3}",
            .edited = 0,
            .again = 1,
        },
        .{
            .lib = "pub struct Two; impl Of for Two { fn of(&self)->i32 {2} }" ++ head ++ "3" ++ tail ++ "3}",
            .edited = 0,
            .again = 1,
        },
        // More than bodies.
        .{ .lib = same ++ " pub fn new()->i32 {uses()}", .edited = 1 },
        .{ .lib = same ++ " pub fn new()->i32 {part::inner()}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "struct In; 3}", .edited = 1 },
        .{ .lib = head ++ "One(1)" ++ tail ++ "3", .edited = null },
        .{ .edited = 0 },
    };
    var steps: [rows.len]Step = undefined;
    for (&steps, rows) |*to, x| {
        to.* = .{ .lib = x.lib, .part = x.part, .main = x.main, .edited = x.edited, .again = x.again };
    }
    try compareSteps(4, &steps);
}

test "rust.reuse a build of edited bodies in the image of a program gives the code of one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const head =
        \\#![feature(lang_items,intrinsics)] mod part; #[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\#[lang="unsize"] pub trait Unsize<T:?Sized> {} #[lang="coerce_unsized"] pub trait CoerceUnsized<T> {} impl<'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'a T {}
        \\pub trait Of { fn of(&self)->i32; fn or(&self)->i32 {self.of()} } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} }
        \\pub struct Wide<T>(pub T); impl<T:Of> Of for Wide<T> { fn of(&self)->i32 {self.0.or()} } pub static STEP:i32=3; pub const fn far()->i32 {5} pub const FAR:i32=far();
        \\pub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn both(_a:i32,b:i32)->i32 {b} pub fn spare<T:Of>(x:T)->i32 {x.of()}
        \\pub fn total<T:Of>(x:T)->i32 {
    ;
    const tail =
        \\}
        \\pub fn moved()->i32 {caller_location().line as i32}
        \\pub fn last()->i32 {
    ;
    const part = "use super::*; pub fn inner()->i32 {with(|x| x)}";
    const lib = head ++ "x.of()" ++ tail ++ "part::inner()}";
    const main =
        "fn main() {} fn start(x:i32)->i32 { app::both(app::total(app::Wide(app::One(x))), app::both(app::moved(), app::last())) }";
    // `made` are the instances that neither file has. One that is made goes to the second file, more write the first
    // again. `second` are those that the second file gave. An impl more is something that all have read who looked for
    // one.
    const rows = [_]struct {
        lib: S = lib,
        part: S = part,
        main: S = main,
        edited: ?usize,
        again: usize = 0,
        made: usize,
        second: usize = 0,
    }{
        .{ .edited = null, .made = 12 },
        .{ .lib = head ++ "x.or()" ++ tail ++ "part::inner()}", .edited = 1, .made = 2 },
        // The image has the first text.
        .{ .edited = 0, .made = 1 },
        // The lines of what comes after it.
        .{ .lib = head ++ "\n\nx.of()" ++ tail ++ "part::inner()}", .edited = 1, .made = 0, .second = 1 },
        // An instance that was not there, and one that is not any more.
        .{ .lib = head ++ "spare(x)" ++ tail ++ "part::inner()}", .edited = 1, .made = 2 },
        .{ .lib = head ++ "spare(One(2))" ++ tail ++ "part::inner()}", .edited = 1, .made = 2 },
        .{ .edited = 0, .made = 3 },
        // A static, a constant and a table.
        .{ .lib = head ++ "both(STEP, x.of())" ++ tail ++ "part::inner()}", .edited = 1, .made = 1 },
        .{
            .lib = head ++ "both(FAR, { let d:&dyn Of=&One(4); d.of() })" ++ tail ++ "part::inner()}",
            .edited = 1,
            .made = 1,
        },
        // Closures: another body, one before the old one, and none.
        .{ .part = "use super::*; pub fn inner()->i32 {with(|_x| 8)}", .edited = 1, .made = 3 },
        .{ .part = "use super::*; pub fn inner()->i32 {both(with(|_x| 9), with(|x| x))}", .edited = 1, .made = 6 },
        .{ .part = "use super::*; pub fn inner()->i32 {9}", .edited = 1, .made = 1 },
        .{ .edited = 0, .made = 3 },
        // New functions, one of them generic, and gone again.
        .{
            .part = part ++ " pub fn fresh<T:Of>(x:T)->i32 {both(1, x.of())}",
            .lib = head ++ "part::fresh(x)" ++ tail ++ "part::inner()}",
            .edited = 2,
            .made = 2,
        },
        .{
            .part = part ++ " pub fn fresh<T:Of>(x:T)->i32 {both(2, x.of())}",
            .lib = head ++ "part::fresh(x)" ++ tail ++ "part::inner()}",
            .edited = 2,
            .made = 1,
        },
        .{ .edited = 0, .made = 1 },
        // An item in a body.
        .{
            .lib = head ++ "x.of()" ++ tail ++ "struct In; impl Of for In { fn of(&self)->i32 {6} } spare(In)}",
            .edited = 1,
            .made = 3,
            .second = 1,
        },
        .{
            .lib = head ++ "x.of()" ++ tail ++ "struct In; impl Of for In { fn of(&self)->i32 {7} } spare(In)}",
            .edited = 1,
            .made = 1,
        },
        // One in the image, and one in its place that is called the same.
        .{
            .lib = head ++
                "x.of()" ++
                tail ++
                "struct In; impl Of for In { fn of(&self)->i32 {8} } spare(In)} pub struct New;",
            .edited = 0,
            .again = 1,
            .made = 1,
        },
        .{
            .lib = head ++
                "x.of()" ++
                tail ++
                "struct In; impl Of for In { fn of(&self)->i32 {9} } spare(In)} pub struct New;",
            .edited = 0,
            .again = 1,
            .made = 1,
        },
        .{ .lib = head ++ "x.of()" ++ tail ++ "part::inner()} pub struct New;", .edited = 0, .again = 1, .made = 5 },
        // More than bodies: a type and its impl, a method of the impl, and neither.
        .{
            .lib = head ++
                "x.of()" ++
                tail ++
                "spare(More)} pub struct More; impl Of for More { fn of(&self)->i32 {1} }",
            .edited = 0,
            .again = 1,
            .made = 3,
        },
        .{
            .lib = head ++
                "x.of()" ++
                tail ++
                "More.or()} pub struct More; impl Of for More { fn of(&self)->i32 {1} fn or(&self)->i32 {2} }",
            .edited = 0,
            .again = 1,
            // Two that the last program had are made before it is known that nobody asks for them.
            .made = 4,
        },
        .{ .edited = 0, .made = 5 },
        .{ .main = "fn main() {} fn start(x:i32)->i32 { app::total(app::One(x)) }", .edited = 1, .made = 2 },
        // The last build wrote the first file again without what it did not ask for.
        .{ .edited = 0, .made = 11 },
        // The second file gets one instance after the other, and the first one all of them.
        .{ .lib = head ++ "both(STEP, x.of())" ++ tail ++ "part::inner()}", .edited = 1, .made = 1 },
        .{
            .lib = head ++ "both(STEP, x.of())" ++ tail ++ "part::inner()}",
            .part = "use super::*; pub fn inner()->i32 {9}",
            .edited = 2,
            .made = 1,
            .second = 1,
        },
        .{
            .lib = head ++ "both(STEP, x.of())" ++ tail ++ "part::inner()}",
            .part = "use super::*; pub fn inner()->i32 {both(with(|_x| 9), with(|x| x))}",
            .edited = 2,
            .made = 6,
            .second = 1,
        },
        .{
            .lib = head ++ "both(STEP, x.of())" ++ tail ++ "part::inner()}",
            .part = "use super::*; pub fn inner()->i32 {9}",
            .edited = 2,
            .made = 1,
        },
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    for (rows, 0..) |row, n| {
        for ([_][2]S{
            .{ "app/src/lib.rs", row.lib },
            .{ "app/src/part.rs", row.part },
            .{ "app/src/main.rs", row.main },
        }) |f|
            try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        const whole = try rig.run(a, false, true);
        const kept_ = try rig.run(a, true, true);
        errdefer debug.print("step {d}: {?t}, {?d} edited, {d} made, {d} lost, {s}\n{s}\n", .{
            n,
            kept_.refused,
            kept_.edited,
            kept_.made,
            kept_.lost,
            kept_.whole,
            kept_.text,
        });
        try t.expect(!whole.faults and kept_.refused == null);
        try t.expectEqualStrings(whole.text, kept_.text);
        try t.expectEqualSlices(u8, whole.code, kept_.code);
        try t.expectEqualStrings(whole.data, kept_.data);
        try t.expectEqual(row.edited, kept_.edited);
        try t.expectEqual(row.again, kept_.again);
        try t.expectEqual(row.made, kept_.made);
        try t.expectEqual(row.second, kept_.second);
        try t.expectEqual(0, kept_.lost);
    }
}

test "rust.reuse an image stays when a build finds out more about the library, and not when another program gave it names" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    var second = rig;
    second.app = "other";
    try tmp.dir.createDirPath(t.io, "other/src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "other/Cargo.toml",
        .data = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "other/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::f(x) }",
    });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::f(x) }",
    });
    const taken = "another program gave names to the library since its image was written";
    const Row = struct { lib: S, edited: ?usize, whole: S = "", grew: bool, by: enum { first, second } = .first };
    for ([_]Row{
        .{ .lib = "pub fn f(x:i32)->i32 {x}", .edited = null, .grew = true },
        // Nobody read the names of the dependency before.
        .{
            .lib = "pub fn f(x:i32)->i32 {let one_more=dep::one(); one_more}",
            .edited = null,
            .whole = "an edited body names a crate that nothing named before",
            .grew = true,
        },
        // The next image has all names of this program, also those that this one does not.
        .{ .lib = "pub fn f(x:i32)->i32 {let another=dep::two(); another}", .edited = 1, .grew = true },
        .{ .lib = "pub fn f(x:i32)->i32 {let the_last=x; the_last}", .edited = 1, .grew = false },
        // The image of these has names that the library lacks when the other program gives it more.
        .{ .lib = "pub struct More; pub fn f(x:i32)->i32 {let the_last=x; the_last}", .edited = null, .grew = false },
        .{
            .lib = "pub fn f(strange:i32)->i32 {let names=|here:i32| here; core::same(names(strange))}",
            .edited = null,
            .grew = true,
            .by = .second,
        },
        .{
            .lib = "pub struct More; pub fn f(x:i32)->i32 {let one_more=x; one_more}",
            .edited = null,
            .whole = taken,
            .grew = false,
        },
        .{ .lib = "pub struct More; pub fn f(x:i32)->i32 {let the_last=x; the_last}", .edited = 1, .grew = false },
    }, 0..) |row, n| {
        const by = if (row.by == .first) rig else second;
        try tmp.dir.writeFile(t.io, .{
            .sub_path = if (row.by == .first) "app/src/lib.rs" else "other/src/lib.rs",
            .data = row.lib,
        });
        const whole = try by.run(a, false, true);
        const said = try by.run(a, true, true);
        errdefer debug.print("step {d}: {?d} edited, {s}, {any}\n{s}\n", .{
            n,
            said.edited,
            said.whole,
            said.grew,
            said.text,
        });
        try t.expect(!said.faults and said.refused == null);
        try t.expectEqualStrings(whole.text, said.text);
        try t.expectEqualStrings(whole.code, said.code);
        try t.expectEqual(row.edited, said.edited);
        try t.expectEqual(row.grew, said.grew);
        if (row.whole.len != 0) try t.expectEqualStrings(row.whole, said.whole);
    }
}

test "rust.reuse a build follows the last program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const items =
        \\#![feature(lang_items,intrinsics,thread_local)] mod part; #[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,pub col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\#[lang="unsize"] pub trait Unsize<T:?Sized> {} #[lang="coerce_unsized"] pub trait CoerceUnsized<T> {} impl<'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'a T {}
        \\pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} } pub struct Two(pub i32); impl Of for Two { fn of(&self)->i32 {both(self.0, 2)} }
        \\pub static STEP:i32=3; pub static FAR:[i32;2]=[4,5]; pub const N:i32=7;
        \\#[track_caller] pub fn here()->i32 {both(caller_location().line as i32, caller_location().col as i32)}
        \\macro_rules! pair { ()=>{both(here(), here())} }
        \\pub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn both(_a:i32,b:i32)->i32 {b} pub fn any<T:Of>(x:T)->i32 {x.of()} pub fn dynamic(x:&dyn Of)->i32 {x.of()} pub fn object(f:&dyn Fn(i32)->i32)->i32 {f(1)}
        \\#[cold] #[inline(never)] pub fn spare(x:i32)->i32 {both(x, 9)}
        \\#[thread_local] pub static TICK:i32=11; #[thread_local] pub static TOCK:i32=12; pub struct Far(pub i32, pub &'static Far, pub fn(i32)->i32); pub static HELD:(One,Far)=(One(1),Far(1,&HELD.1,deep)); pub fn deep(x:i32)->i32 {both(x, 10)}
        \\pub fn text(_s:&str)->i32 {1} pub fn kept(x:i32)->i32 {both(deep(x), here())}
        \\// Enough that few of them change.
        \\macro_rules! many { ($($n:ident)*)=>{$(pub fn $n(x:i32)->i32 {both(x, x)})* pub fn all()->i32 {$(both($n(1), 0);)* 1}} }
        \\many!(m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 m33 m34 m35 m36 m37 m38 m39 m40 m41 m42 m43 m44 m45 m46 m47 m48 m49 m50 m51 m52 m53 m54 m55 m56 m57 m58 m59 m60 m61 m62 m63 m64 m65 m66 m67 m68 m69 m70 m71);
        \\
    ;
    const Lib = struct {
        a: S = "x",
        b: S = "both(0, here())",
        c: S = "both(0, with(|_y| 5))",
        d: S = "pair!()",
        rest: S = "",
    };
    const line = "pub const W:i32=caller_location().line as i32; pub static V:i32=W; pub static P:&i32=&V;";
    const unput = "#[cfg_attr(any(), allow(unused))] let _z = 1; ";
    const late = "#[track_caller] pub fn late()->i32 {here()}";
    const mac = @import("builtin").os.tag == .macos;
    const bounds = "#[link_section=\"" ++
        (if (mac) "__DATA," else "") ++
        "mine\"] #[used] pub static M:i32=3; extern \"C\" { #[link_name=\"" ++
        (if (mac) "\\x01section$start$__DATA$" else "__start_") ++
        "mine\"] static START:i32; }";
    const default = "trait Extra { fn value(&self)->i32 {1} } fn read(x:&dyn Extra)->i32 {x.value()} ";
    const by_trait = default ++ "impl Extra for One {}";
    const by_type = default ++ "impl Extra for One { fn value(&self)->i32 {2} }";
    const made_for = "what the program made for itself can be another one now";
    const older = "the instances are of another program";
    const closed = "the program has a table or a shim of a closure that is another one now";
    // Why the build did not follow the last program, or null. `grown`: an edited function asks for something else than
    // it did. What differs from the usual text is in the row.
    const rows = [_]struct {
        lib: Lib = .{},
        part: S = "both(1, super::here())",
        other: [2]S = .{ "", "" },
        /// The module is in `part/mod.rs`.
        moved: bool = false,
        walked: ?S = null,
        grown: bool = false,
        made: ?usize = null,
    }{
        .{ .walked = "nobody kept the last program" },
        .{ .lib = .{ .a = "both(x, 1)" }, .grown = true },
        .{ .lib = .{ .a = "both(x, 2)" } },
        .{ .lib = .{ .a = "both(3, x)" } },
        // One more function than the last edit changed, and none.
        .{ .lib = .{ .a = "both(3, x)", .b = "both(1, here())" } },
        .{ .lib = .{ .a = "both(3, x)", .b = "both(1, here())" } },
        // Lines above others that report theirs, and in front of one in its own line.
        .{ .lib = .{ .a = "\n\nboth(3, x)", .b = "both(1, here())" } },
        .{ .lib = .{ .a = "\nboth(3, x)", .b = "\n    both(1, here())" } },
        // Back to what the first file has.
        .{ .lib = .{ .a = "both(3, x)" } },
        .{ .lib = .{ .a = "both(x, 1)" } },
        // A function that was not there moves the numbers of all behind it. Those that nobody edits are in the first
        // file.
        .{ .lib = .{ .a = "both(0, spare(x))" }, .grown = true },
        // What the first file has of it asks for what it did then.
        .{ .grown = true },
        .{ .lib = .{ .a = "both(0, spare(x))" }, .grown = true },
        .{ .lib = .{ .a = "both(1, spare(x))" } },
        .{ .lib = .{ .a = "both(1, spare(x))", .b = "both(2, here())" } },
        .{ .lib = .{ .a = "both(2, spare(x))", .b = "both(0, here())" } },
        // The new table asks for the override. Only the old table needed the default method.
        .{ .lib = .{ .a = "read(&One(x))", .rest = by_trait }, .grown = true },
        .{ .lib = .{ .a = "read(&One(x))", .rest = by_type }, .grown = true },
        .{ .lib = .{ .a = "read(&One(x))", .rest = by_trait }, .grown = true },
        .{ .grown = true },
        // A static containing the address of a closure.
        .{ .lib = .{ .a = "static CALL:fn(i32)->i32=|y| both(y,1); CALL(x)" }, .grown = true },
        .{ .lib = .{ .a = "static CALL:fn(i32)->i32=|y| both(y,2); CALL(x)" }, .grown = true },
        .{ .grown = true },
        // A static in a body, and the other static that its initializer asks for.
        .{ .lib = .{ .a = "static DATA:i32=3; static SITE:&i32=&DATA; both(x, *SITE)" }, .grown = true },
        .{ .lib = .{ .a = "static DATA:i32=7; static SITE:&i32=&DATA; both(x, *SITE)" }, .grown = true },
        .{ .lib = .{ .a = "x" }, .grown = true },
        .{ .lib = .{ .a = "static DATA:[i32;2]=[1,8]; let [_, n]=DATA; both(x, n)" }, .grown = true },
        .{ .lib = .{ .a = "x" }, .grown = true },
        // Only the edited function asked for this table. Its type goes with it.
        .{ .lib = .{
            .a = "dynamic(&Extra(x))",
            .rest = "struct Extra(i32); impl Of for Extra { fn of(&self)->i32 {self.0} }",
        }, .grown = true },
        .{ .lib = .{ .a = "x" }, .grown = true },
        // The old table has the same name but the wrong size. The next edit changes the size again.
        .{ .lib = .{
            .a = "dynamic(&Extra(x, 3))",
            .rest = "struct Extra(i32, i32); impl Of for Extra { fn of(&self)->i32 {self.0} }",
        }, .grown = true },
        .{ .lib = .{
            .a = "dynamic(&Extra(x))",
            .rest = "struct Extra(i32); impl Of for Extra { fn of(&self)->i32 {self.0} }",
        }, .grown = true },
        .{ .lib = .{ .a = "x" }, .grown = true },
        // A static, another one, a table and a constant.
        // The file still has all that the builds before did not walk to.
        .{ .lib = .{ .a = "both(x, STEP)" }, .grown = true, .made = 1 },
        .{ .lib = .{ .a = "both(STEP, x)" } },
        .{ .lib = .{ .a = "let [l, _] = FAR; both(l, x)" }, .grown = true },
        .{ .lib = .{ .a = "let [_, r] = FAR; both(x, r)" } },
        .{ .lib = .{ .a = "both(0, dynamic(&One(x)))" }, .grown = true },
        .{ .lib = .{ .a = "both(1, dynamic(&One(x)))" } },
        .{ .lib = .{ .a = "both(1, dynamic(&Two(x)))" }, .grown = true },
        .{ .lib = .{ .a = "both(1, N)" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)" } },
        // More of them at once, and in the other order. What nobody asks for any more goes, and can come back.
        .{
            .lib = .{
                .a = "both(text(\"one\"), text(\"two\"))",
                .b = "both(TICK, dynamic(&Two(1)))",
                .c = "both(STEP, with(|_y| 5))",
            },
            .walked = "a thread-local is new",
        },
        .{
            .lib = .{
                .a = "both(text(\"two\"), text(\"one\"))",
                .b = "both(dynamic(&One(1)), TICK)",
                .c = "both(STEP, with(|_y| 5))",
            },
            .grown = true,
        },
        .{
            .lib = .{
                .a = "both(text(\"two\"), 1)",
                .b = "both(TOCK, dynamic(&Two(1)))",
                .c = "both(STEP, with(|_y| 5))",
            },
            .walked = "a thread-local is new",
        },
        .{
            .lib = .{
                .a = "both(text(\"three\"), spare(STEP))",
                .b = "both(TOCK, dynamic(&One(1)))",
                .c = "both(0, with(|_y| 5))",
            },
            .grown = true,
        },
        .{
            .lib = .{
                .a = "let f: fn(i32)->i32 = spare; both(f(1), kept(x))",
                .b = "both(HELD.0.0, TOCK)",
                .c = "both(0, with(|_y| 5))",
            },
            .grown = true,
        },
        .{
            .lib = .{
                .a = "let f: fn(i32)->i32 = m1; both(f(1), kept(x))",
                .b = "both(HELD.0.0, 2)",
                .c = "both(0, with(|_y| 5))",
            },
            .grown = true,
        },
        .{ .lib = .{ .a = "both(2, N)", .b = "both(HELD.0.0, 1)" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)" }, .grown = true },
        // Around a closure, and in it.
        .{ .lib = .{ .a = "both(2, N)", .c = "both(1, with(|_y| 5))" } },
        .{ .lib = .{ .a = "both(2, N)", .c = "both(1, with(|_y| 6))" } },
        .{ .lib = .{ .a = "both(2, N)", .c = "both(with(|_y| 6), with(|_y| 5))" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)", .c = "both(with(|_y| 7), with(|_y| 5))" } },
        // A new closure is behind all others until a body that nobody can put in has the build read everything.
        .{ .lib = .{ .a = "both(2, N)", .d = unput ++ "both(1, with(|_y| 1))" }, .grown = true },
        .{
            .lib = .{ .a = "both(2, N)", .c = "both(with(|_y| 7), with(|_y| 5))", .d = "both(1, with(|_y| 1))" },
            .grown = true,
        },
        .{ .lib = .{
            .a = "both(2, N)",
            .c = "both(with(|_y| 7), with(|_y| 5))",
            .d = unput ++ "both(1, with(|_y| 1))",
        } },
        .{ .lib = .{ .a = "both(2, N)" }, .grown = true },
        // A table of a closure has the size of what it captures.
        .{ .lib = .{ .a = "both(2, N)", .c = "let k = 5; object(&|_y| k)" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)", .c = "let k = 6; object(&|_y| k)" } },
        .{ .lib = .{ .a = "both(2, N)", .c = "let k = 6; object(&move |_y| k)" }, .walked = closed },
        // Also one that captures another closure.
        .{
            .lib = .{ .a = "both(2, N)", .c = "let k = 6; let g = move |_y: i32| k; object(&move |y| g(y))" },
            .grown = true,
        },
        .{
            .lib = .{ .a = "both(2, N)", .c = "let k = 6; let g = |_y: i32| k; object(&move |y| g(y))" },
            .walked = closed,
        },
        .{ .lib = .{ .a = "both(2, N)" }, .walked = made_for },
        // A pointer to a closure.
        .{ .lib = .{ .a = "both(2, N)", .c = "let f: fn(i32)->i32 = |y| y; f(3)" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)", .c = "let f: fn(i32)->i32 = |_y| 4; f(3)" } },
        .{ .lib = .{ .a = "both(2, N)" }, .grown = true },
        // A constant that the body has a pointer to, and one that it works out.
        .{ .lib = .{ .a = "both(2, N)", .c = "let r: &'static i32 = &5; both(with(|_y| 5), *r)" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)", .c = "let r: &'static i32 = &6; both(with(|_y| 5), *r)" }, .grown = true },
        .{
            .lib = .{ .a = "both(2, N)", .c = "let r: &'static i32 = const { &7 }; both(with(|_y| 5), *r)" },
            .grown = true,
        },
        .{
            .lib = .{ .a = "both(2, N)", .c = "let r: &'static i32 = const { &8 }; both(with(|_y| 5), *r)" },
            .grown = true,
        },
        .{ .lib = .{ .a = "both(2, N)" }, .grown = true },
        // Two calls report the place of one macro, then each its own, and the other way round.
        .{ .lib = .{ .a = "both(2, N)", .d = "both(here(), here())" }, .grown = true },
        .{ .lib = .{ .a = "both(2, N)", .d = "both(here(),\nhere())" } },
        .{ .lib = .{ .a = "both(2, N)", .d = "pair!()" }, .grown = true },
        // Another module, and both.
        .{ .part = "both(2, super::here())", .lib = .{ .a = "both(2, N)" } },
        .{ .part = "\nboth(3, super::here())", .lib = .{ .a = "both(3, N)" } },
        // A generic function, and one of an impl. A crate with features can have impls that constants use.
        .{
            .other = .{ "{f(1)}", "{both(1, f(1))}" },
            .part = "both(3, super::here())",
            .lib = .{ .a = "both(3, N)" },
            .grown = true,
        },
        .{ .other = .{ "{f(1)}", "{both(2, f(1))}" }, .part = "both(3, super::here())", .lib = .{ .a = "both(3, N)" } },
        .{ .other = .{ "{f(1)}", "{f(1)}" }, .lib = .{ .a = "both(3, N)" }, .grown = true },
        // What reports a place says which file it is in. The same text in another one, and then in the first one again
        // with an edit of the function that reports it.
        .{ .lib = .{ .a = "both(3, N)" }, .moved = true, .walked = "a caller location is in another file" },
        .{ .lib = .{ .a = "both(3, N)" }, .part = "both(2, super::here())", .grown = true },
        .{ .lib = .{ .a = "both(4, N)" }, .part = "both(2, super::here())" },
        .{ .other = .{ "both(self.0, 2)", "both(self.0, 3)" }, .lib = .{ .a = "both(3, N)" }, .grown = true },
        // A static, a constant, a signature and an impl say more than their function.
        .{ .other = .{ "STEP:i32=3", "STEP:i32=4" }, .lib = .{ .a = "both(3, N)" }, .grown = true },
        .{ .other = .{ "N:i32=7", "N:i32=8" }, .lib = .{ .a = "both(3, N)" }, .grown = true },
        .{ .other = .{ "spare(x:i32)", "spare(x:i32, _y:i32)" }, .lib = .{ .a = "both(3, N)" }, .grown = true },
        .{
            .other = .{ "impl Of for One {", "impl Of for i32 { fn of(&self)->i32 {1} } impl Of for One {" },
            .lib = .{ .a = "both(3, N)" },
            .grown = true,
        },
        // Nobody keeps a function with a value that follows from a line, or the program with it, and an edit above that
        // line can change a static.
        .{ .lib = .{ .a = "both(3, N)", .b = "both(3, W)", .rest = line }, .grown = true },
        // The build before read the crate again in an image, where definitions keep their numbers. Now the package is
        // read, and their numbers follow the text.
        .{ .lib = .{ .a = "\nboth(4, N)", .b = "both(3, W)", .rest = line }, .grown = true },
        .{ .lib = .{ .a = "\n\nboth(4, N)", .b = "both(3, W)", .rest = line } },
        .{ .lib = .{ .a = "\n\n\nboth(3, N)", .b = "both(3, W)", .rest = line } },
        .{ .lib = .{ .a = "\nboth(4, N)", .b = "both(3, W)", .rest = line } },
        .{ .lib = .{ .a = "\nboth(4, N)", .b = "both(3, V)", .rest = line } },
        .{ .lib = .{ .a = "\n\nboth(4, N)", .b = "both(3, V)", .rest = line } },
        .{ .lib = .{ .a = "\n\nboth(4, N)", .b = "both(3, *P)", .rest = line } },
        .{ .lib = .{ .a = "\nboth(4, N)", .b = "both(3, *P)", .rest = line } },
        // One that is in the program although nobody asks for it. The last program that is kept is an older one then.
        .{
            .lib = .{ .a = "\nboth(4, N)", .rest = line ++ " #[used] pub static U:i32=W;" },
            .walked = "a definition that nobody asks for changed",
        },
        .{ .lib = .{ .a = "both(4, N)", .rest = line ++ " #[used] pub static U:i32=W;" }, .walked = older },
        // The same definitions in another order.
        .{ .lib = .{ .a = "both(3, N)" }, .walked = older },
        .{
            .other = .{
                "pub static STEP:i32=3; pub static FAR:[i32;2]=[4,5];",
                "pub static FAR:[i32;2]=[4,5]; pub static STEP:i32=3;",
            },
            .lib = .{ .a = "both(3, N)" },
            .grown = true,
        },
        // A pointer to a function that wants to know its caller gives the place where the function is declared.
        .{ .lib = .{ .a = "both(3, N)", .b = "let f: fn()->i32 = late; f()", .rest = late }, .grown = true },
        .{ .lib = .{ .a = "\nboth(4, N)", .b = "let f: fn()->i32 = late; f()", .rest = late } },
        // A function that asks for the ends of a section is in no file.
        .{
            .lib = .{ .a = "both(4, N)", .b = "both(1, unsafe { both(START, 2) })", .rest = bounds },
            .walked = made_for,
        },
        .{
            .lib = .{ .a = "both(4, N)", .b = "both(1, unsafe { both(START, 3) })", .rest = bounds },
            .walked = "the program makes an edited function for itself",
        },
        .{ .lib = .{ .a = "both(5, N)", .b = "both(1, unsafe { both(START, 3) })", .rest = bounds } },
        // So many that the build writes the first file again, and then on from there.
        .{ .lib = .{ .a = "both(3, N)" }, .walked = made_for },
        .{
            .other = .{ "{both(x, x)}", "{both(x, 1)}" },
            .lib = .{ .a = "both(3, N)" },
            .walked = "too many functions changed",
        },
        .{ .other = .{ "{both(x, x)}", "{both(x, 1)}" }, .lib = .{ .a = "both(4, N)" } },
        // More than a body.
        .{
            .other = .{ "{both(x, x)}", "{both(x, 1)}" },
            .lib = .{ .a = "both(4, N)", .rest = "pub fn unused()->i32 {1}" },
            .grown = true,
        },
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::both(app::a(x), app::both(app::b(), app::both(app::c(), app::both(app::d(), app::both(app::all(), app::part()))))) }",
    });
    var last: Rig.Said = .{ .text = "" };
    for (rows, 0..) |row, n| {
        const x = row.lib;
        const own = if (row.other[0].len == 0)
            items
        else
            try std.mem.replaceOwned(u8, a, items, row.other[0], row.other[1]);
        const lib = try fmt.allocPrint(
            a,
            "{s}pub fn a(x:i32)->i32 {{{s}}}\npub fn b()->i32 {{{s}}} pub fn c()->i32 {{{s}}}\npub fn d()->i32 {{{s}}} pub fn part()->i32 {{both(part::inner(), both(any(One(1)), any(Two(1))))}} {s}",
            .{ own, x.a, x.b, x.c, x.d, x.rest },
        );
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib });
        const places = [_]S{ "app/src/part.rs", "app/src/part/mod.rs" };
        try tmp.dir.createDirPath(t.io, "app/src/part");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = places[@intFromBool(row.moved)],
            .data = try fmt.allocPrint(a, "use super::*; pub fn inner()->i32 {{{s}}}", .{row.part}),
        });
        tmp.dir.deleteFile(t.io, places[@intFromBool(!row.moved)]) catch |err|
            if (err != error.FileNotFound) return err;
        errdefer debug.print("step {d}\n", .{n});
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("{?d} edited, {d} made, {d} lost, {s}\n{s}{s}\n", .{
            again.edited,                   again.made, again.lost,
            again.walked orelse "followed", whole.text, again.text,
        });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualStrings(row.walked orelse "followed", again.walked orelse "followed");
        try t.expectEqual(row.grown, again.grown);
        if (row.made) |made| try t.expectEqual(made, again.made);
        if (again.stands) {
            try t.expect(std.mem.eql(u8, last.code, again.code) and std.mem.eql(u8, last.data, again.data));
        }
        last = again;
    }
}

test "rust.reuse a build follows new data through an unchanged function in the first file" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::both(x, app::value()) }",
    });
    var previous: ?S = null;
    for ([_]S{ "3", "7", "2", "3" }) |value| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(
                a,
                "pub fn both(x:i32,y:i32)->i32 {{x^y}} pub fn value()->i32 {{*SITE}} static SITE:&i32=&DATA; static DATA:i32={s};",
                .{value},
            ),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (previous) |was| {
            try t.expect(!std.mem.eql(u8, was, whole.data));
            try t.expectEqualStrings("followed", again.walked orelse "followed");
            try t.expectEqual(0, again.made);
        }
        previous = whole.data;
    }
    // Removing the pointer moves SITE into read-only data. That changes the address instruction.
    for ([_]S{ "true", "false" }, 0..) |use, i| {
        const text = "pub fn both(x:i32,y:i32)->i32 {x^y} enum Pick { Data(&'static i32), None } " ++
            "pub fn value()->i32 {match SITE { Pick::Data(v) => *v, Pick::None => 0 }} " ++
            "static DATA:i32=3; static SITE:Pick=if USE {Pick::Data(&DATA)} else {Pick::None}; const USE:bool=";
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try std.mem.concat(a, u8, &.{ text, use, ";" }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (i == 1) try t.expectEqualStrings("a static changed segments", again.walked orelse "followed");
    }
}

test "rust.reuse a build that follows the last program can write all instances again, each in the row that it had" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::all(x) }",
    });
    var values: [40]usize = @splat(0);
    var first: Rig.Said = .{ .text = "" };
    const Files = enum { new, same, more };
    // How many functions are edited, and what one of them calls.
    for ([_]struct { usize, S, Files }{
        .{ 0, "x", .new },
        .{ 1, "x", .same },
        .{ 12, "x", .more },
        .{ 1, "x", .same },
        .{ 12, "spare(x)", .more },
        .{ 2, "spare(x)", .same },
        // Most rows would be empty.
        .{ 12, "x", .new },
        .{ 1, "far(x)", .same },
        .{ 12, "spare(x)", .more },
        .{ 1, "spare(x)", .same },
    }, 0..) |step, n| {
        errdefer debug.print("step {d}\n", .{n});
        const edits, const called, const written = step;
        for (values[0..edits]) |*x| x.* = n;
        var lib: Io.Writer.Allocating = .init(a);
        const w = &lib.writer;
        for (values, 0..) |x, i| try w.print("fn f{d}(x:i32)->i32 {{x^{d}}}\n", .{ i, x });
        try w.print(
            "fn spare(x:i32)->i32 {{far(x)}} fn far(x:i32)->i32 {{x&3}}\npub fn all(x:i32)->i32 {{{s}",
            .{called},
        );
        for (0..values.len) |i| try w.print("^f{d}(x)", .{i});
        try w.writeAll("}\n");
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.written() });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqual(written != .same, again.renewed);
        if (n != 0) try t.expectEqualStrings("followed", again.walked orelse "followed");
        try t.expectEqual(written == .new, !std.mem.eql(u8, &first.about, &again.about));
        if (written != .same) try t.expect(again.standing >= first.standing);
        if (written == .new) first = again;
    }
}

test "rust.reuse a build makes the functions again whose code in the file is damaged" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::a(x) ^ app::b() }",
    });
    for ([_]S{ "1", "2", "3", "4" }, 0..) |body, n| {
        errdefer debug.print("step {d}\n", .{n});
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "pub fn a(x:i32)->i32 {{x^77}} pub fn b()->i32 {{{s}}}", .{body}),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualStrings(
            ([_]S{
                "nobody kept the last program",
                "followed",
                "the code of a function in the file is damaged",
                "followed",
            })[n],
            again.walked orelse "followed",
        );
        if (n == 1) try rig.damage(a);
    }
}

test "rust.reuse a build that follows any edits makes the program of a build from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const core =
        \\#[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,pub col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\#[lang="unsize"] pub trait Unsize<T:?Sized> {} #[lang="coerce_unsized"] pub trait CoerceUnsized<T> {} impl<'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'a T {}
        \\pub trait Of { fn of(&self)->i32; fn twice(&self)->i32 {both(self.of(), self.of())} }
        \\pub fn both(_a:i32,b:i32)->i32 {b} pub fn any<T:Of>(x:T)->i32 {x.twice()} pub fn dynamic(x:&dyn Of)->i32 {x.of()}
        \\#[track_caller] pub fn here()->i32 {both(caller_location().line as i32, caller_location().col as i32)}
        \\pub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn object(f:&dyn Fn(i32)->i32)->i32 {f(1)}
        \\macro_rules! many { ($($n:ident)*)=>{$(pub fn $n(x:i32)->i32 {both(x, x)})* pub fn all()->i32 {$(both($n(1), 0);)* 1}} }
        \\many!(m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 m33 m34 m35 m36 m37 m38 m39);
        \\
    ;
    // Something that the crate can have, and what a function then asks of it.
    const Way = struct { items: S = "", asks: S };
    // One of each is there. The first ones stand before all other items.
    const parts = [_][]const Way{
        &.{
            .{ .asks = "0" },
            .{ .items = "pub fn front(x:i32)->i32 {both(x, 1)}", .asks = "front(x)" },
            .{ .items = "pub fn front(x:i32, y:i32)->i32 {both(x, y)}", .asks = "front(x, 1)" },
            .{ .items = "pub fn unused()->i32 {1} pub fn front<T>(_x:T)->i32 {2}", .asks = "front(x)" },
            .{ .items = "pub static NEW:i32=9; pub fn front(x:i32)->i32 {both(x, NEW)}", .asks = "front(x)" },
            .{ .items = "pub const NEW:i32=9; pub fn front(x:i32)->i32 {both(x, NEW)}", .asks = "both(1, front(x))" },
            .{ .items = "pub fn unused()->i32 {1}", .asks = "1" },
            .{ .items = "#[no_mangle] pub fn front(x:i32)->i32 {both(x, 3)}", .asks = "front(x)" },
            .{ .asks = "{ #[used] static HELD:i32=5; 6 }" },
        },
        &.{
            .{ .items = "pub struct S(pub i32); impl Of for S { fn of(&self)->i32 {self.0} }", .asks = "any(S(x))" },
            .{ .items = "pub struct S(pub i32); impl Of for S { fn of(&self)->i32 {3} }", .asks = "any(S(x))" },
            .{
                .items = "pub struct S(pub i32); impl Of for S { fn of(&self)->i32 {self.0} fn twice(&self)->i32 {4} }",
                .asks = "any(S(x))",
            },
            .{
                .items = "pub struct S(pub u8, pub i32); impl Of for S { fn of(&self)->i32 {self.1} }",
                .asks = "any(S(1, x))",
            },
            .{
                .items = "pub struct S(pub i32); impl Of for S { fn of(&self)->i32 {self.0} }",
                .asks = "dynamic(&S(x))",
            },
            .{
                .items = "pub struct S(pub u8, pub i32); impl Of for S { fn of(&self)->i32 {self.1} }",
                .asks = "dynamic(&S(1, x))",
            },
            .{
                .items = "pub struct S(pub i32); impl Of for S { fn of(&self)->i32 {self.0} fn twice(&self)->i32 {4} }",
                .asks = "dynamic(&S(x))",
            },
            .{
                .items = "struct Extra(i32); impl Of for Extra { fn of(&self)->i32 {self.0} }",
                .asks = "dynamic(&Extra(x))",
            },
            .{ .items = "impl Of for i32 { fn of(&self)->i32 {*self} }", .asks = "any(x)" },
        },
        &.{
            .{ .items = "pub static ONE:i32=5; pub static TWO:i32=6;", .asks = "both(ONE, TWO)" },
            .{ .items = "pub static ONE:i32=5; pub static TWO:i32=6;", .asks = "both(TWO, ONE)" },
            .{ .items = "pub static TWO:i32=6; pub static ONE:i32=5;", .asks = "both(ONE, TWO)" },
            .{ .items = "pub static ONE:i32=7; pub static TWO:&i32=&ONE;", .asks = "both(ONE, *TWO)" },
            .{ .items = "pub static ONE:i32=7;", .asks = "ONE" },
            .{ .asks = "{ static CALL:fn(i32)->i32=|y| both(y,1); CALL(x) }" },
            .{ .asks = "{ static CALL:fn(i32)->i32=|y| both(y,2); CALL(x) }" },
            .{ .asks = "{ static DATA:i32=3; static SITE:&i32=&DATA; both(x, *SITE) }" },
            .{ .asks = "{ static DATA:i32=7; static SITE:&i32=&DATA; both(x, *SITE) }" },
            .{ .items = "#[thread_local] pub static ONE:i32=7;", .asks = "ONE" },
            .{
                .items = "pub static ONE:i32=7; pub static TWO:[&i32;4]=[&ONE;4];",
                .asks = "{ let [_, p, _, _] = TWO; *p }",
            },
        },
        &.{
            .{ .asks = "with(|y| y)" },
            .{ .asks = "with(|y| both(y, 2))" },
            .{ .asks = "both(with(|y| y), with(|_y| 3))" },
            .{ .asks = "{let k = x; with(|_y| k)}" },
            .{ .asks = "{let k = x; object(&|_y| k)}" },
            .{ .asks = "{let k = x; object(&move |_y| k)}" },
            .{ .items = "fn inner(x:i32)->i32 {x}", .asks = "{let f: fn(i32)->i32 = inner; f(4)}" },
        },
        &.{
            .{ .items = "pub fn tail()->i32 {here()}", .asks = "tail()" },
            .{ .items = "\n\npub fn tail()->i32 {here()}", .asks = "tail()" },
            .{ .items = "#[track_caller] pub fn tail()->i32 {here()}", .asks = "tail()" },
            .{ .items = "#[cold] #[inline(never)] pub fn tail()->i32 {both(here(),\nhere())}", .asks = "tail()" },
            .{ .items = "#[track_caller] pub fn tail()->i32 {here()}", .asks = "{let f: fn()->i32 = tail; f()}" },
            .{ .items = "pub mod low { pub fn tail()->i32 {super::here()} }", .asks = "low::tail()" },
            .{ .items = "pub fn tail()->i32 {fn low()->i32 {here()} low()}", .asks = "tail()" },
            .{
                .items = "pub struct P(pub i32); #[track_caller] pub fn tail(_x:P)->i32 {here()}",
                .asks = "{let f: fn(P)->i32 = tail; f(P(1))}",
            },
            .{
                .items = "pub struct P(pub u8, pub i32); #[track_caller] pub fn tail(_x:P)->i32 {here()}",
                .asks = "{let f: fn(P)->i32 = tail; f(P(1, 2))}",
            },
        },
        &.{
            .{ .asks = "0" },
            .{
                .items = "#[thread_local] pub static BLANK:[i32;13]=[0;13];",
                .asks = "{ let [n, ..] = BLANK; n }",
            },
            .{
                .items = "#[thread_local] pub static BLANK:[i32;9]=[0;9]; #[thread_local] pub static SET:i32=4;",
                .asks = "both({ let [n, ..] = BLANK; n }, SET)",
            },
            .{
                .items = "#[thread_local] pub static SET:[i32;2]=[4,5]; #[thread_local] pub static BLANK:[i32;13]=[0;13];",
                .asks = "both({ let [n, ..] = BLANK; n }, { let [n, _] = SET; n })",
            },
            .{
                .items = "static AIM:i32=8; #[thread_local] pub static SET:&i32=&AIM; #[thread_local] pub static BLANK:[i32;13]=[0;13];",
                .asks = "both({ let [n, ..] = BLANK; n }, *SET)",
            },
        },
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::both(app::all(), app::asks(x)) }",
    });
    var random = std.Random.DefaultPrng.init(7);
    const r = random.random();
    var now: [parts.len]usize = @splat(0);
    var followed: usize = 0;
    var grown: usize = 0;
    const steps = 100;
    for (0..steps) |n| {
        for (0..r.intRangeAtMost(usize, 1, 2)) |_| {
            const i = r.uintLessThan(usize, parts.len);
            now[i] = r.uintLessThan(usize, parts[i].len);
        }
        var lib: Io.Writer.Allocating = .init(a);
        const w = &lib.writer;
        try w.print(
            "#![feature(lang_items,intrinsics,thread_local)] {s} {s}pub fn asks(x:i32)->i32 {{",
            .{ parts[0][now[0]].items, core },
        );
        for (parts, now) |ways, i| try w.print("both({s}, ", .{ways[i].asks});
        try w.writeAll("0" ++ @as([parts.len]u8, @splat(')')) ++ "}");
        for (parts[1..], now[1..]) |ways, i| try w.print(" {s}", .{ways[i].items});
        try w.writeByte('\n');
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.written() });
        errdefer debug.print("step {d} {any}\n", .{ n, now });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("{s}\n{s}{s}\n", .{ again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        followed += @intFromBool(again.walked == null);
        grown += @intFromBool(again.grown);
    }
    // Else this shows little.
    errdefer debug.print("{d} followed, {d} grown\n", .{ followed, grown });
    try t.expect(grown >= steps / 4);
}

test "rust.reuse removing a used static from a body drops its data" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::one(x)}",
    });
    const file = "app/src/lib.rs";
    try tmp.dir.writeFile(t.io, .{
        .sub_path = file,
        .data = "pub fn one(x:i32)->i32 { #[used] static HELD:i32=5; x }",
    });
    const before = try rig.run(a, true, true);
    try t.expect(!before.faults);
    try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = "pub fn one(x:i32)->i32 { x }" });
    const whole = try rig.run(a, false, true);
    const again = try rig.run(a, true, true);
    try t.expect(!whole.faults and !again.faults);
    try t.expectEqual(1, again.edited.?);
    try t.expect(!std.mem.eql(u8, before.data, whole.data));
    try t.expectEqualSlices(u8, whole.code, again.code);
    try t.expectEqualStrings(whole.data, again.data);
}

test "rust.reuse exported functions come in the order of the text, whichever of them an edit added" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    rig.library = true;
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = "pub fn one()->i32 {1}" });
    const first = "#[no_mangle] pub extern \"C\" fn first(x:i32)->i32 {x} ";
    const second = "#[no_mangle] pub extern \"C\" fn second(_x:i32)->i32 {2} ";
    const third = "#[no_mangle] pub extern \"C\" fn third(_x:i32)->i32 {3} ";
    for ([_]S{
        first ++ third,
        first ++ second ++ third,
        second ++ third ++ first,
        // One that only lies in a function.
        "fn around() { " ++ second ++ "} " ++ third,
        "fn around() { " ++ first ++ second ++ "} " ++ third,
    }) |text| {
        const all = try std.mem.concat(a, u8, &.{ "fn main() {} fn start(_x:i32)->i32 {app::one()} ", text });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = all });
        errdefer debug.print("{s}\n", .{text});
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
    }
}

test "rust.reuse a build follows the last program where it links compiled C" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux or builtin.cpu.arch != .x86_64) return error.SkipZigTest;
    const t = std.testing;
    const items =
        \\#![feature(lang_items,thread_local)] pub fn both(_a:i32,b:i32)->i32 {b} pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} } pub fn any<T:Of>(x:T)->i32 {x.of()}
        \\pub static STEP:i32=3; pub static NEAR:&i32=&STEP; pub static mut WRITTEN:[i32;5]=[4;5]; #[thread_local] pub static TICK:i32=11; #[thread_local] pub static TOCK:i32=12;
        \\// Its code reads the address of its data from a slot.
        \\#[link(name="slot",kind="static")] unsafe extern "C" { fn count()->i32; } pub fn asked()->i32 {both(TICK, unsafe {count()})}
        \\macro_rules! many { ($($n:ident)*)=>{$(pub fn $n(x:i32)->i32 {both(x, x)})* pub fn all()->i32 {$(both($n(1), 0);)* 1}} }
        \\many!(m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 m33 m34 m35 m36 m37 m38 m39);
        \\
    ;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    rig.archives = &.{.{ .name = "slot", .bytes = @embedFile("../rust/tests/x86_64-linux-gnu-slot.a") }};
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::both(app::a(x), app::both(app::all(), app::asked())) }",
    });
    // Each asks for something that moves the data of the archive, or for nothing new.
    for ([_]S{
        "x",
        "both(1, x)",
        "both(2, x)",
        "both(STEP, x)",
        "both(*NEAR, x)",
        "both(unsafe { let [_, w, _, _, _] = WRITTEN; w }, *NEAR)",
        "both(TOCK, 1)",
        "any(One(x))",
        "both(4, any(One(x)))",
        "x",
    }, 0..) |text, n| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "{s}pub fn a(x:i32)->i32 {{{s}}}", .{ items, text }),
        });
        errdefer debug.print("step {d} {s}\n", .{ n, text });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("{s}\n{s}{s}\n", .{ again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualStrings(switch (n) {
            0 => "nobody kept the last program",
            6 => "a thread-local is new",
            else => "followed",
        }, again.walked orelse "followed");
    }
}

test "rust.reuse a build follows the last program whatever the order of the edits" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const items =
        \\#![feature(lang_items,intrinsics,thread_local)] #[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,pub col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\#[lang="unsize"] pub trait Unsize<T:?Sized> {} #[lang="coerce_unsized"] pub trait CoerceUnsized<T> {} impl<'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'a T {}
        \\pub trait Of { fn of(&self)->i32; } pub struct One(pub i32); impl Of for One { fn of(&self)->i32 {self.0} } pub struct Two(pub i32); impl Of for Two { fn of(&self)->i32 {both(self.0, 2)} }
        \\pub static STEP:i32=3; pub static FAR:[i32;2]=[4,5]; pub static NEAR:&i32=&FAR[1]; pub const N:i32=7; #[thread_local] pub static TICK:i32=11; #[thread_local] pub static TOCK:&i32=&STEP; #[thread_local] pub static BLANK:[i32;13]=[0;13]; pub static MANY:[&i32;4]=[&STEP;4];
        \\pub struct Held(pub i32, pub &'static Held, pub fn(i32)->i32); pub static HELD:Held=Held(1,&HELD,deep); pub fn deep(x:i32)->i32 {both(x, 10)} pub fn deeper(x:i32)->i32 {both(deep(x), text("deep"))}
        \\#[track_caller] pub fn here()->i32 {both(caller_location().line as i32, caller_location().col as i32)} macro_rules! pair { ()=>{both(here(), here())} }
        \\pub fn with<F:Fn(i32)->i32>(f:F)->i32 {f(1)} pub fn both(_a:i32,b:i32)->i32 {b} pub fn any<T:Of>(x:T)->i32 {x.of()} pub fn dynamic(x:&dyn Of)->i32 {x.of()} pub fn text(_s:&str)->i32 {1} pub fn call(f:fn(i32)->i32)->i32 {f(1)} pub fn ticks()->i32 {both(TICK, both(*TOCK, { let [n, ..] = BLANK; n }))}
        \\// Enough that few of them change.
        \\macro_rules! many { ($($n:ident)*)=>{$(pub fn $n(x:i32)->i32 {both(x, x)})* pub fn all()->i32 {$(both($n(1), 0);)* 1}} }
        \\many!(m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 m33 m34 m35 m36 m37 m38 m39 m40 m41 m42 m43 m44 m45 m46 m47 m48 m49 m50 m51 m52 m53 m54 m55 m56 m57 m58 m59 m60 m61 m62 m63 m64 m65 m66 m67 m68 m69 m70 m71);
        \\
    ;
    // No definition is new in any of them, and all thread-locals are there from the start.
    const values = [_]S{
        "1",
        "2",
        "x",
        "STEP",
        "{ let [l, _] = FAR; l }",
        "*NEAR",
        "{ let [_, p, _, _] = MANY; *p }",
        "N",
        "TICK",
        "*TOCK",
        "HELD.0",
        "HELD.1.0",
        "deep(x)",
        "deeper(2)",
        "here()",
        "\nhere()",
        "pair!()",
        "m3(x)",
        "m70(4)",
        "call(m5)",
        "call(deep)",
        "call(deeper)",
        "any(One(x))",
        "any(Two(1))",
        "dynamic(&One(2))",
        "dynamic(&Two(x))",
        "text(\"one\")",
        "text(\"two\")",
        "text(\"deep\")",
        "{ let r: &'static i32 = &5; *r }",
        "{ let r: &'static i32 = &6; *r }",
        "{ let r: &'static (i32, i32) = &(4, 5); r.1 }",
    };
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::both(app::f0(x), app::both(app::f1(x), app::both(app::f2(x), app::both(app::ticks(), app::both(app::all(), app::f3(x)))))) }",
    });
    var random = std.Random.DefaultPrng.init(17);
    const r = random.random();
    var picked: [4][3]S = @splat(.{ "1", "x", "1" });
    var grown: usize = 0;
    var forgotten: usize = 0;
    for (0..60) |n| {
        // Some builds have several edits, and some undo one.
        const before = picked;
        for (0..r.uintLessThan(usize, 4)) |_| {
            picked[r.uintLessThan(usize, 4)][r.uintLessThan(usize, 3)] = values[r.uintLessThan(usize, values.len)];
        }
        var lib: Io.Writer.Allocating = .init(a);
        try lib.writer.writeAll(items);
        for (picked, 0..) |x, i| {
            try lib.writer.print("pub fn f{d}(x:i32)->i32 {{both({s}, both({s}, {s}))}}\n", .{ i, x[0], x[1], x[2] });
        }
        if (r.boolean() and n != 0) picked[0] = before[0];
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.written() });
        errdefer debug.print("step {d}\n{s}\n", .{ n, lib.written()[items.len..] });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("{s}\n{s}{s}\n", .{ again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        // The files have what the last program has. What an earlier one had can come back in a vtable, which has no key
        // for it.
        if (again.walked) |why| {
            if (n != 0) {
                try t.expectEqualStrings("a function that nobody asked for is in no file", why);
                forgotten += 1;
            }
        }
        // Each function that a build made is in the files of the next one.
        try t.expectEqual(0, again.lost);
        grown += @intFromBool(again.grown);
    }
    try t.expect(grown > 20 and forgotten < 3);
}

test "rust.reuse a check says the same when the names of the dependencies cannot be written" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // So that the next check looks for what was edited since.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = "pub fn f()->i32 {dep::one()}" });
    for (0..3) |_| try t.expect(!(try rig.check(a, true)).faults);
    var home = try tmp.dir.openDir(t.io, "home", .{ .iterate = true });
    defer home.close(t.io);
    var file: ?S = null;
    var walker = try home.walk(a);
    while (try walker.next(t.io)) |entry| {
        if (std.mem.endsWith(u8, entry.path, ".below")) {
            file = try a.dupe(u8, entry.path);
        }
    }
    // No file can go where a directory is.
    try home.deleteFile(t.io, file orelse return error.NoNames);
    try home.createDirPath(t.io, file.?);
    for ([_]S{
        "pub fn f()->i32 {dep::two()}",
        "pub fn f()->i32 {true}",
        "pub fn f()->i32 {dep::one()} pub fn g() {}",
    }) |text| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = text });
        const whole = try rig.check(a, false);
        const kept_ = try rig.check(a, true);
        try t.expectEqualStrings(whole.text, kept_.text);
        try t.expectEqual(null, kept_.edited);
    }
}

test "rust.reuse a check of new functions in the image of a program says the same as one from nothing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "mod part; pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub struct One(pub i32);\nmacro_rules! late { ()=>{2} }\npub mod inside { pub fn deep()->i32 {4} }\npub fn first(x:i32)->i32 {";
    const tail = "}\npub fn last()->i32 {3}";
    const lib = head ++ "x" ++ tail;
    const part = "use super::*; pub fn inner()->i32 {last()}";
    const steps = [_]Step{
        .{ .lib = head ++ "1" ++ tail, .part = part, .edited = null },
        .{ .lib = lib, .part = part, .edited = 1 },
        // At the end, at the start and between, with what a function can have.
        .{ .lib = lib ++ " pub fn more(y:i32)->i32 {y}", .part = part, .edited = 2 },
        .{
            .lib = lib ++ "\n/// Said.\npub(crate) const fn more<'q,T:Of,const N:i32>(_y:&'q T)->i32 {N}",
            .part = part,
            .edited = 2,
        },
        .{ .lib = "fn more(y:impl Of)->impl Of {let k=|z:i32| z; k(y.of())}" ++ lib, .part = part, .edited = 2 },
        .{
            .lib = head ++ "more(x)}\nfn more(y:i32)->i32 {late!()}\nfn fewer()->i32 {more(1)" ++ tail,
            .part = part,
            .edited = 3,
        },
        // Seen through `use super::*`, by a new function of another file.
        .{
            .lib = lib ++ "\nfn more()->i32 {part::again()}",
            .part = part ++ " pub fn again()->i32 {more()}",
            .edited = 3,
        },
        .{ .lib = lib, .part = "use super::*; fn more()->i32 {last()} pub fn inner()->i32 {more()}", .edited = 3 },
        .{
            .lib = "mod part; pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub struct One(pub i32);\nmacro_rules! late { ()=>{2} }\npub mod inside { pub fn deep()->i32 {4} fn more()->i32 {late!()} }\npub fn first(x:i32)->i32 {inside::more()" ++ tail,
            .part = part,
            .edited = 2,
        },
        // Faults: a type, a name, a trait that is not there, one that nobody can see, and a macro that comes later.
        .{
            .lib = head ++ "true}\nfn more()->i32 {false" ++ tail,
            .part = "use super::*; pub fn inner()->i32 {One(1)}",
            .edited = 3,
        },
        .{ .lib = head ++ "more()}\nfn more()->Nowhere {nothing()" ++ tail, .part = part, .edited = 2 },
        .{ .lib = head ++ "more(One(1))}\nfn more<T:Of>(y:T)->i32 {y.of()" ++ tail, .part = part, .edited = 2 },
        .{ .lib = head ++ "part::more()" ++ tail, .part = part ++ " fn more()->i32 {1}", .edited = 2 },
        .{ .lib = "fn more()->i32 {late!()} " ++ lib, .part = part, .edited = 2 },
        .{ .lib = lib ++ " fn more()->i32 {1} fn more()->i32 {2}", .part = part, .edited = null },
        // What is no function, or has more than one says of itself.
        .{ .lib = lib ++ " #[inline] fn more()->i32 {1}", .part = part, .edited = 0, .again = 1 },
        .{ .lib = lib ++ " struct More;", .part = part, .edited = 0, .again = 1 },
        .{ .lib = lib, .part = part, .edited = 1 },
        // A name that stands somewhere: here it is a parameter's.
        .{ .lib = lib ++ " fn x()->i32 {1}", .part = part, .edited = 0, .again = 1 },
        // A crate above takes all names.
        .{ .lib = lib, .part = part, .main = "use app::*; fn main() {}", .edited = null },
        .{
            .lib = lib ++ " fn more()->i32 {1}",
            .part = part,
            .main = "use app::*; fn main() {}",
            .edited = 0,
            .again = 1,
        },
        .{
            .lib = lib ++ " pub fn more()->i32 {1}",
            .part = part,
            .main = "use app::*; fn main() {let _y=more();}",
            .edited = 0,
            .again = 2,
        },
    };
    try compareSteps(4, &steps);
    // In an impl, with what is around it, called through a pointer and before an impl of a trait.
    const own = "mod part; pub struct One<T>(pub T); impl<T> One<T> { pub const N:i32=1; pub fn get(&self)->i32 {1}";
    const rest =
        " } pub trait Of { fn of(&self)->i32; fn or(&self)->i32 {1} } impl<T> Of for One<T> { fn of(&self)->i32 {1} } macro_rules! late { ()=>{2} } pub struct Two; impl Two { fn two(self)->i32 {";
    try compareSteps(4, &.{
        .{
            .lib = own ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = null,
        },
        .{
            .lib = own ++ rest ++ "One(1).get()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 1,
        },
        .{
            .lib = own ++ " fn more(self)->T {self.0}" ++ rest ++ "One(1).more()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 2,
        },
        .{
            .lib = own ++
                " pub fn more<'q>(&'q self)->&'q T where T:Of {let k=|| &self.0; k()}" ++
                rest ++
                "Self::later()+*One(1).more()} fn later()->i32 {late!()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {One(One(3)).more().get()}",
            .edited = 4,
        },
        .{
            .lib = own ++ " fn more(&self)->Self {Self(self.0)}" ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.more().get()}",
            .edited = 2,
        },
        .{
            .lib = own ++ rest ++ "One(1).more()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 1,
        },
        .{
            .lib = own ++ " fn more(&self)->i32 {2} fn more(&self)->i32 {2}" ++ rest ++ "1} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 2,
        },
        // A method of a trait has the name, and the new one hides it.
        .{
            .lib = own ++ " pub fn or(&self)->i32 {2}" ++ rest ++ "One(1).or()} }",
            .part = "use super::*; pub fn inner(x:&One<i32>)->i32 {x.get()}",
            .edited = 0,
            .again = 1,
        },
    });
    // Before and after items that are not there for this system, and before and after a macro and a call.
    const off =
        "#[cfg(no)] mod off {} use super::*; pub fn inner()->i32 {last()} macro_rules! own { ()=>{5} } macro_rules! none { ()=>{} } none!{} ";
    try compareSteps(4, &.{
        .{ .lib = lib, .part = "", .edited = null },
        .{ .lib = lib, .part = off ++ "#[cfg(no)] mod tests {}", .edited = 0, .again = 1 },
        .{
            .lib = lib,
            .part = "fn more()->i32 {late!()} " ++ off ++ "#[cfg(no)] mod tests {}\nfn again()->i32 {more()+own!()}",
            .edited = null,
        },
        .{ .lib = lib, .part = off ++ "fn more()->i32 {own!()} #[cfg(no)] mod tests {}", .edited = 0, .again = 1 },
        .{ .lib = lib, .part = "fn more()->i32 {own!()} " ++ off ++ "#[cfg(no)] mod tests {}", .edited = null },
        .{
            .lib = lib,
            .part = "#[cfg(no)] mod off {} use super::*; pub fn inner()->i32 {last()} fn more()->i32 {own!()} macro_rules! own { ()=>{5} } macro_rules! none { ()=>{} } fn again()->i32 {own!()} none!{} #[cfg(no)] mod tests {}",
            .edited = null,
        },
    });
}

test "rust.reuse a constant that reads its own line is evaluated again when that line moves" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(lang_items,intrinsics)] mod part; #[lang=\"panic_location\"] pub struct Location<'a> {filename:&'a str,pub line:u32,col:u32} #[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;\n";
    // Line 2 of the first, and what needs it to be that.
    const line = "pub const LINE:usize=caller_location().line as usize;";
    const own = head ++ line ++ " pub const OWN:[i32;LINE]=[1,2]; pub fn f()->i32 {1}";
    const other = "use app::LINE; const HERE:[i32;LINE]=[1,2]; fn main() {}";
    try compareSteps(4, &.{
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{
            .lib = head ++ "// said\n" ++ line ++ " pub const OWN:[i32;LINE]=[1,2]; pub fn f()->i32 {1}",
            .part = "",
            .edited = null,
            .faults = true,
        },
        .{ .lib = own, .part = "", .edited = null, .faults = false },
        .{ .lib = "// said\n" ++ own, .part = "", .edited = null, .faults = true },
        // Only the crate above is wrong then.
        .{ .lib = head ++ line, .part = "", .main = other, .edited = null, .faults = false },
        .{ .lib = head ++ "\n" ++ line, .part = "", .main = other, .edited = null, .faults = true },
        .{ .lib = head ++ line ++ " // said", .part = "", .main = other, .edited = null, .faults = false },
        .{
            .lib = head ++ line ++ " // said\n\n",
            .part = "pub fn g()->i32 {1}",
            .main = other,
            .edited = null,
            .faults = false,
        },
        .{
            .lib = head ++ "\n" ++ line ++ " // said\n\n",
            .part = "pub fn g()->i32 {2}",
            .main = other,
            .edited = null,
            .faults = true,
        },
    });
}

test "rust.reuse a body is edited too when a line that it names moves" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} #[rustc_builtin_macro(column)] macro_rules! across {()=>{}} macro_rules! here {()=>{at!()}} mod part;\n";
    const own = "pub fn before()->i32 {1}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {2}";
    const part = "pub fn wide()->[i32;29] {[1;across!() as usize]} pub fn next()->i32 {3}";
    const same = head ++ own;
    try compareSteps(4, &.{
        .{ .lib = same, .part = "pub fn wide()->i32 {3}", .edited = null, .faults = false },
        .{ .lib = same, .part = part, .edited = 0, .again = 1, .faults = false },
        // Nothing moves.
        .{
            .lib = head ++
                "pub fn before()->i32 {5}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {\n6}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = false,
        },
        .{ .lib = same ++ "\n// said", .part = part, .edited = 0, .again = 1, .faults = false },
        // An edit moves it, and so does what is no token.
        .{
            .lib = head ++
                "pub fn before()->i32 {\n5}\npub fn second()->[i32;3] {[1;here!() as usize]}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{ .lib = head ++ "// said\n" ++ own, .part = part, .edited = 0, .again = 1, .faults = true },
        .{
            .lib = head ++ "pub fn second()->[i32;3] {[1;here!() as usize]}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{ .lib = head ++ "fn new()->i32 {4}\n" ++ own, .part = part, .edited = 0, .again = 1, .faults = true },
        .{ .lib = same, .part = "  " ++ part, .edited = 0, .again = 1, .faults = true },
        // Two moves that say the same in the end.
        .{
            .lib = head ++
                "pub fn before()->i32 {1} pub fn second()->[i32;3] {\n[1;here!() as usize]}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = false,
        },
        // What the record says of an unedited file holds for the next check.
        .{ .lib = head ++ "\n" ++ own, .part = part, .edited = 0, .again = 1, .faults = true },
        // Not in a body.
        .{ .lib = same ++ " pub const C:[i32;4]=[1;here!() as usize];", .part = part, .edited = 0, .again = 1 },
        .{ .lib = same, .part = part, .edited = 0, .again = 1, .faults = false },
    });
}

test "rust.reuse a body with items of its own is edited in the image of a program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} macro_rules! say {($n:expr)=>{{use crate::part::Of as _; static HERE:[i32;3]=[$n;at!() as usize]; const N:i32=$n; fn own<T:crate::part::Of>(t:&T)->i32 {t.of()} own(&N); (|v:i32| v)(N.of())}}} mod part; pub struct One;\n";
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub mod deep { pub trait More { fn more(&self)->i32; } impl More for i32 { fn more(&self)->i32 {2} } pub fn seven()->i32 {7} }";
    const own = "pub fn before()->i32 {1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}";
    const same = head ++ own;
    try compareSteps(16, &.{
        .{ .lib = head, .part = part, .edited = null, .faults = false },
        .{ .lib = same, .part = part, .edited = 3, .faults = false },
        // Others in place of them, more, and none.
        .{
            .lib = head ++ "pub fn before()->i32 {1}\npub fn said()->i32 {say!(2)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {1}\npub fn said()->i32 {say!(2); let f=|x:i32| {static A:i32=3; x}; f(say!(1))}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = head ++ "pub fn before()->i32 {1}\npub fn said()->i32 {3}\npub fn after()->i32 {const N:i32=2; N}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {use part::deep::*; 5.more()}\npub fn said()->i32 {use part::deep::seven; fn own()->i32 {use seven as eight; eight()} own()}\npub fn after()->i32 {macro_rules! two {()=>{2}} two!()}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {{const N:i32=1; N}; {const N:i32=2; {const N:i32=3; N}; N}}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = false,
        },
        // A line moves: the function says what it did, and its static does not.
        .{ .lib = head ++ "\n" ++ own, .part = part, .edited = 3, .faults = true },
        .{
            .lib = head ++ "pub fn before()->i32 {\n4}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        // Faults in an item, about its type, in what it imports, and of a name that is there twice.
        .{
            .lib = head ++
                "pub fn before()->i32 {static X:i32=true; 1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {static X:bool=true; X}\npub fn said()->i32 {say!(true)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {use part::nothing; 1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {5.more()}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {use part::deep::More; 1}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {const N:i32=1; const N:i32=1; N}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 3,
            .faults = true,
        },
        // A new function has them too.
        .{ .lib = same ++ "\nfn extra()->i32 {static X:i32=1; before()}", .part = part, .edited = 4, .faults = false },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {3}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = null,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {4}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = false,
        },
        .{
            .lib = head ++
                "pub fn before()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {const N:i32=5; before(); true}} part::Of::of(&Own)}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = 1,
            .faults = true,
        },
        // Who defines a symbol counts for all that name one.
        .{
            .lib = head ++
                "pub fn before()->i32 {#[unsafe(no_mangle)] extern \"C\" fn given()->i32 {3} 1}\npub fn said()->i32 {say!(1)}\npub fn after()->i32 {2}",
            .part = part,
            .edited = null,
            .faults = false,
        },
        .{ .lib = same, .part = part, .edited = null, .faults = false },
        // An item that is left out only has to parse.
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { use super::*; fn one()->i32 {1} }",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = false,
        },
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { fn one()->i32 {true} fn two() {} }",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = false,
        },
        .{
            .lib = same ++ "\n#[cfg(any())] mod off { fn one()->i32 {1 +; } }",
            .part = part,
            .edited = null,
            .faults = true,
        },
    });
}

test "rust.reuse types, traits and impls in an edited body count everywhere" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head =
        "macro_rules! pick {($n:expr)=>{{ mod util { pub(super) enum Out<A> {One(A),Off} pub(super) type Mask=u8; } use util::Mask; let m:Mask=1; let f=|x:i32| if m==1 {util::Out::One(x)} else {util::Out::Off}; match f($n) {util::Out::One(x)=>x, util::Out::Off=>0} }}} mod part; pub struct Out; pub struct Two;\n";
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub trait All { fn all(&self)->i32 {1} } impl<T:Of> All for T {} pub fn needs<T:Of>(_:T)->i32 {1} pub fn far()->i32 {needs(1)}";
    const tail =
        "\npub fn asks()->i32 {part::needs(1)}\npub fn last()->i32 {3}\npub fn hides()->impl part::Of {4}\npub fn user()->i32 {part::All::all(&hides())}";
    const body = "pub fn first()->i32 {";
    // What stands in the first and the last function.
    const at = struct {
        fn at(comptime first: S, comptime asks: S, comptime last: S) S {
            return head ++
                body ++
                first ++
                "}\npub fn asks()->i32 {" ++
                asks ++
                "}\npub fn last()->i32 {" ++
                last ++
                "}\npub fn hides()->impl part::Of {4}\npub fn user()->i32 {part::All::all(&hides())}";
        }
    }.at;
    const of_out = "impl part::Of for Out {fn of(&self)->i32 {1}} ";
    const of_two = "impl part::Of for Two {fn of(&self)->i32 {1}} ";
    const base = at(of_out ++ "pick!(1)", "part::needs(Out)", "3");
    try compareSteps(24, &.{
        .{ .lib = head ++ body ++ "1}" ++ tail, .part = part, .edited = null, .faults = false },
        .{ .lib = base, .part = part, .edited = 2, .faults = false },
        // Those of a macro, also with others in it.
        .{ .lib = at(of_out ++ "pick!(2)", "part::needs(Out)", "3"), .part = part, .edited = 2, .faults = false },
        .{
            .lib = at(of_out ++ "pick!(pick!(2))", "part::needs(Out)", "pick!(3)"),
            .part = part,
            .edited = 3,
            .faults = false,
        },
        // The impl is gone: a function that nobody edited is at fault. Then it is back elsewhere.
        .{ .lib = at("pick!(1)", "part::needs(Out)", "3"), .part = part, .edited = 2, .faults = true },
        .{ .lib = at("pick!(1)", "part::needs(Out)", of_out ++ "3"), .part = part, .edited = 3, .faults = false },
        // One more, of which the later is at fault, whichever is edited.
        .{ .lib = at(of_out ++ "1", "part::needs(Out)", of_out ++ "3"), .part = part, .edited = 3, .faults = true },
        .{
            .lib = at(of_out ++ "pick!(1)", "part::needs(Out)", of_out ++ "3"),
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{ .lib = at(of_out ++ of_out ++ "1", "part::needs(Out)", "3"), .part = part, .edited = 2, .faults = true },
        .{ .lib = at(of_out ++ of_two ++ "1", "part::needs(Two)", "3"), .part = part, .edited = 2, .faults = false },
        // For a type of the crate below and for all types, which overlaps with one outside.
        .{
            .lib = at(of_out ++ "impl part::Of for i64 {fn of(&self)->i32 {1}} 1", "part::needs(1i64)", "3"),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = at(of_out ++ "impl<T> part::Of for T {fn of(&self)->i32 {1}} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        // Members without a trait, of an outer type too, and twice.
        .{
            .lib = at(of_out ++ "impl Out {pub fn own(&self)->i32 {1}} 1", "Out.own()", "Out.own()"),
            .part = part,
            .edited = 3,
            .faults = false,
        },
        .{
            .lib = at(
                of_out ++ "impl Out {pub fn own(&self)->i32 {1}} 1",
                "Out.own()",
                "impl Out {fn own(&self)->i32 {1}} 1",
            ),
            .part = part,
            .edited = 3,
            .faults = true,
        },
        .{
            .lib = at(
                of_out ++
                    "struct Own<T>(T); impl<T:part::Of> Own<T> {const N:i32=1; fn own(self)->i32 {self.0.of()+Self::N}} use part::Of; Own(1).own()",
                "part::needs(Out)",
                "3",
            ),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        // A trait whose member has the name of another's, and one that an outer type has only here.
        .{
            .lib = at(
                of_out ++
                    "trait More {type O; fn of(&self)->Self::O;} impl More for u8 {type O=i32; fn of(&self)->i32 {2}} 1u8.of()",
                "part::needs(Out)",
                "3",
            ),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = at(
                of_out ++ "trait More {fn more(&self)->i32 {1}} impl More for u8 {} 1u8.more()",
                "1u8.more()",
                "3",
            ),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        // Faults in them, about the attribute, the type, the header and what is missing.
        .{
            .lib = at(of_out ++ "#[repr(u8)] struct Own; 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own(Missing); 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own(Own); enum Of {A=1,B=1} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "struct Own; impl part::Of for Own {} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = 2,
            .faults = true,
        },
        .{
            .lib = at(of_out ++ "impl part::Of for Missing {fn of(&self)->i32 {1}} 1", "part::needs(Out)", "3"),
            .part = part,
            .edited = null,
            .faults = true,
        },
        // The type behind another function, which nobody edited that asks for it.
        .{ .lib = comptime blk: {
            @setEvalBranchQuota(20_000);
            break :blk fmt.comptimePrint(
                "{s}{s}1}}\npub fn asks()->i32 {{1}}\npub fn last()->i32 {{3}}\npub fn hides()->impl part::Of {{struct Own; impl part::Of for Own {{fn of(&self)->i32 {{1}}}} Own}}\npub fn user()->i32 {{part::All::all(&hides())}}",
                .{ head, body },
            );
        }, .part = part, .edited = 2, .faults = false },
        // A method in one of them is edited by itself, and a new function has types but no impls.
        .{
            .lib = at("struct Own; impl part::Of for Own {fn of(&self)->i32 {1}} 1", "1", "3"),
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = comptime at("1", "1", "3") ++ "\nfn extra()->i32 {pick!(1)}",
            .part = part,
            .edited = 2,
            .faults = false,
        },
        .{
            .lib = comptime at("1", "1", "3") ++
                "\nfn extra()->i32 {struct Own; impl part::Of for Own {fn of(&self)->i32 {1}} 1}",
            .part = part,
            .edited = null,
            .faults = false,
        },
    });
}

test "rust.reuse an item that its attributes left out is read again once it counts, and moves those after it" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head = "#![feature(rustc_attrs)] #[rustc_builtin_macro(line)] macro_rules! at {()=>{}} mod part;\n";
    const off = "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n";
    const own = "pub fn after()->i32 {1}\npub fn placed()->[i32;8] {[1;at!() as usize]}";
    const part = "";
    try compareSteps(4, &.{
        .{ .lib = head, .part = part, .edited = null, .faults = false },
        .{ .lib = head ++ "\n\n" ++ off ++ own, .part = part, .edited = 0, .again = 1, .faults = true },
        .{ .lib = head ++ off ++ "\n" ++ own, .part = part, .edited = 0, .again = 1, .faults = false },
        // The line of a fault after an edited one, and the line that a constant asks for.
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {\n\ntrue}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\npub fn after()->i32 {true}\npub fn placed()->[i32;8] {[1;at!() as usize]}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {\ntrue}\n\n" ++
                own,
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        // The same lines, so that only the attribute differs: another, none, and one on what had none.
        .{
            .lib = head ++
                "#[cfg(all())] mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++
                own,
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = head ++ "mod off {\nfn hidden()->i32 {true}\n}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++ own,
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = head ++ "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n}\nfn gone()->i32 {true}\n\n" ++ own,
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = head ++ off ++ "\n#[cfg(any())] " ++ own ++ "\nfn use_it()->i32 {after()}",
            .part = part,
            .edited = null,
            .faults = true,
        },
        // A brace that moves takes an item in or out.
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\n}\nfn hidden()->i32 {true}\n#[cfg(any())] fn gone()->i32 {true}\n\n" ++
                own,
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = head ++
                off ++
                "\n#[cfg(any())] mod more { pub fn after()->i32 {1}\n}pub fn placed()->[i32;8] {[after();at!() as usize]}",
            .part = part,
            .edited = null,
            .faults = true,
        },
        .{
            .lib = head ++
                "#[cfg(any())] mod off {\nfn hidden()->i32 {true}\n\n#[cfg(any())] fn gone()->i32 {true}\n" ++
                own ++
                "}",
            .part = part,
            .edited = 0,
            .again = 1,
            .faults = false,
        },
    });
}

test "rust.reuse an edited body needs the features that it uses" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const head = "mod part; pub fn before()->i32 {";
    const old = " let box x = 1;";
    try compareSteps(4, &.{
        .{ .lib = head ++ "1}", .part = "", .edited = null, .faults = false },
        .{ .lib = head ++ "2}", .part = "", .edited = 1, .faults = false },
        .{ .lib = head ++ "3} fn new() {" ++ old ++ "}", .part = "", .edited = 2, .faults = true },
        .{ .lib = head ++ old ++ "3}", .part = "", .edited = 1, .faults = true },
        .{ .lib = head ++ " super let y=1; #[cfg(any())] {" ++ old ++ "} 3}", .part = "", .edited = 1, .faults = true },
        .{ .lib = head ++ " #[cfg(any())] {" ++ old ++ "} 3}", .part = "", .edited = 1, .faults = false },
    });
}

test "rust.reuse an edit of a method that hides its type leaves the callers of its trait alone" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const callers = comptime out: {
        var out: S = "";
        for (0..10) |i| {
            out = out ++
                fmt.comptimePrint(
                    " pub fn call{d}<T:Op>(t:&T)->i32 {{let f=|v:i32| v; let r=t.op(); f(r.of())}}",
                    .{i},
                );
        }
        break :out out;
    };
    const part =
        "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {1} } pub trait Op { fn op(&self)->impl Of; }" ++ callers;
    const head = "mod part; use part::{Op,Of}; pub struct One;\nimpl Op for One {fn op(&self)->impl Of {";
    try compareSteps(4, &.{
        .{ .lib = head ++ "1}}", .part = part, .edited = null, .faults = false },
        .{ .lib = head ++ "2}}", .part = part, .edited = 1, .faults = false },
        .{ .lib = head ++ "let n=3; n}}", .part = part, .edited = 1, .faults = false },
        .{ .lib = head ++ "let f=|x:i32| x; f(4)}}", .part = part, .edited = 1, .faults = false },
        .{ .lib = head ++ "true}}", .part = part, .edited = 1, .faults = true },
    });
}

// The rig has a miniature core. Supply its slice coercion here and use the
// second fixture file as raw data, without declaring a module for it.
const parseWidth =
    \\#![feature(rustc_attrs,lang_items)]
    \\#[rustc_builtin_macro] macro_rules! include_bytes {()=>{}}
    \\use core::PointeeSized;
    \\#[lang="unsize"] trait Unsize<T:PointeeSized>:PointeeSized {}
    \\#[lang="coerce_unsized"] trait CoerceUnsized<T:PointeeSized>:Sized {}
    \\impl<'a,'b:'a,T:PointeeSized+Unsize<U>,U:PointeeSized> CoerceUnsized<&'a U> for &'b T {}
    \\const fn width(pair: &[u8]) -> usize {
    \\    let mut i = 0usize;
    \\    let mut n = 0usize;
    \\    while i < 2 {
    \\        n = n * 10 + (pair[i] - b'0') as usize;
    \\        i = i + 1;
    \\    }
    \\    n
    \\}
    \\const WIDTH: usize = width(include_bytes!("part.rs"));
;

test "rust.reuse a constant parses included digits through a slice for an array bound" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = parseWidth ++ "pub const ROW: [i32; WIDTH] = [0; 23];";
    try compareSteps(0, &.{.{ .lib = lib, .part = "23", .edited = null, .faults = false }});
}

test "rust.reuse an equal length edit of included data changes the computed bound" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = parseWidth ++ "pub const ROW: [i32; WIDTH] = [0; 14];";
    try compareSteps(0, &.{
        .{ .lib = lib, .part = "14", .edited = null, .faults = false },
        .{ .lib = lib, .part = "15", .edited = null, .faults = true },
    });
}

test "rust.reuse an edit of a file elsewhere in the workspace checks again the function that includes it alone" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.createDirPath(t.io, "assets");
    for ([_][2]S{
        .{ "Cargo.toml", "[workspace]\nmembers=['app']\nexclude=['src']\n" },
        .{
            "app/Cargo.toml",
            "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../src/dep-1.0.0'}\n",
        },
        .{ "app/src/main.rs", "fn main() {}" },
        .{
            "app/src/lib.rs",
            "#![feature(rustc_attrs)] #[rustc_builtin_macro(include_str)] macro_rules! text {()=>{}} #[rustc_builtin_macro] macro_rules! include {()=>{}} include!(\"../../assets/part.rs\");\npub fn said()->&'static str {text!(\"../../assets/a.txt\")} pub fn other()->i32 {dep::one()} pub fn last()->i32 {3}",
        },
        .{ "assets/a.txt", "one" },
        .{ "assets/part.rs", "pub fn part()->i32 {4}" },
    }) |x| try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = x[1] });
    const all = try rig.check(a, true);
    try t.expect(!all.faults);
    for ([_]struct { S, S, usize }{
        .{ "assets/unused.txt", "", 0 },
        .{ "assets/a.txt", "two", 1 },
        .{ "assets/part.rs", "pub fn part()->i32 {5}", 1 },
        .{ "assets/part.rs", "pub fn part()->i32 {true}", 1 },
    }) |edit| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = edit[0], .data = edit[1] });
        const whole = try rig.check(a, false);
        const said = try rig.check(a, true);
        errdefer debug.print("{s}: {d} bodies of {d}\n{s}\n", .{ edit[0], said.bodies, all.bodies, said.text });
        try t.expectEqualStrings(whole.text, said.text);
        try t.expectEqual(edit[2], said.bodies);
    }
}

test "rust.reuse permanent: a fault is told while a file that is not plain source changed too" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const lib =
        "#![feature(rustc_attrs)] #[rustc_builtin_macro(include_str)] macro_rules! text {()=>{}} mod part; pub fn said()->&'static str {text!(\"said.txt\")} pub fn last()->i32 {";
    // One that the check looked for and did not find, one that a macro read, and one that is gone.
    for ([_]struct { S, ?S }{
        .{ "app/src/part/mod.rs", "" },
        .{ "app/src/said.txt", "other" },
        .{ "app/src/said.txt", null },
    }) |change| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const rig: Rig = try .init(a, tmp.dir, 2);
        defer rig.pool.deinit();
        try tmp.dir.createDirPath(t.io, "app/src/part");
        for ([_][2]S{
            .{ "app/src/main.rs", "fn main() {}" }, .{ "app/src/part.rs", "" },
            .{ "app/src/said.txt", "said" },
        }) |x|
            try tmp.dir.writeFile(t.io, .{ .sub_path = x[0], .data = x[1] });
        for ([_]S{ "1}", "2}", "3}" }, 0..) |body, i| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = "app/src/lib.rs",
                .data = try std.mem.concat(a, u8, &.{ lib, body }),
            });
            const said = try rig.check(a, true);
            errdefer debug.print("{s}\n", .{said.text});
            try t.expect(!said.faults);
            try t.expectEqual(if (i == 0) null else @as(?usize, 1), said.edited);
        }
        if (change[1]) |text| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = change[0], .data = text });
        } else {
            try tmp.dir.deleteFile(t.io, change[0]);
        }
        for ([_]S{ "true}", "&1}" }) |body| {
            try tmp.dir.writeFile(t.io, .{
                .sub_path = "app/src/lib.rs",
                .data = try std.mem.concat(a, u8, &.{ lib, body }),
            });
            const whole = try rig.check(a, false);
            const said = try rig.check(a, true);
            errdefer debug.print("{s}: {s}\n", .{ change[0], said.text });
            try t.expect(whole.faults and said.faults);
            try t.expectEqual(null, said.edited);
            try t.expectEqualStrings(whole.text, said.text);
        }
    }
}

test "rust.reuse permanent: 18 jobs wait for each other's answers in the image of a program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 18);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // Each body needs the types behind all others, which only those bodies tell.
    for (0..12) |i| {
        var lib: ArrayList(u8) = .empty;
        try lib.appendSlice(a, "pub trait Of { fn of(&self)->i32; } impl Of for i32 { fn of(&self)->i32 {*self} }\n");
        for (0..24) |f| {
            try lib.print(a, "pub fn f{d}()->impl Of {{", .{f});
            for (f + 1..24) |g| try lib.print(a, "f{d}().of();", .{g});
            try lib.print(a, "{d}}}\n", .{i});
        }
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.items });
        const said = try rig.check(a, true);
        errdefer debug.print("check {d}: {?t}\n{s}\n", .{ i, said.refused, said.text });
        try t.expect(!said.faults);
        try t.expectEqual(if (i == 0) null else @as(?usize, 24), said.edited);
    }
}

test "rust.reuse an image serves until a quarter of its bodies are edited" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
    // So many edited functions of 200. An image has those that were edited when it was written.
    for ([_]usize{ 0, 48, 60, 61, 20 }, [_]?usize{ null, 48, null, 1, 40 }) |edited, expected| {
        var lib: ArrayList(u8) = .empty;
        for (0..200) |i| try lib.print(a, "pub fn f{d}()->i32 {{{d}}}\n", .{ i, @intFromBool(i < edited) });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = lib.items });
        const said = try rig.check(a, true);
        errdefer debug.print("{d} edited: {?t}\n{s}\n", .{ edited, said.refused, said.text });
        try t.expect(!said.faults);
        try t.expectEqual(expected, said.edited);
    }
}

test "rust.reuse an image serves until most of the package would be read again" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    // The library of the package has nearly all of it, and the first image is written over it.
    var many: ArrayList(u8) = .empty;
    for (0..1100) |i| try many.print(a, "pub fn f{d}()->i32 {{1}}\n", .{i});
    const lib = many.items;
    const main = "fn main() {} ";
    const Row = struct { lib: S, main: S, again: ?usize };
    for ([_]Row{
        .{ .lib = lib, .main = main, .again = null },
        .{ .lib = lib, .main = main ++ "struct A;", .again = 1 },
        .{ .lib = try std.mem.concat(a, u8, &.{ lib, "pub struct B;" }), .main = main ++ "struct A;", .again = null },
        .{ .lib = try std.mem.concat(a, u8, &.{ lib, "pub struct B;" }), .main = main, .again = 1 },
    }) |row| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = row.lib });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = row.main });
        const said = try rig.check(a, true);
        errdefer debug.print("{?d} expected: {?t}, {?d}, {d}\n{s}\n", .{
            row.again,
            said.refused,
            said.edited,
            said.again,
            said.text,
        });
        try t.expect(!said.faults);
        try t.expectEqual(row.again == null, said.edited == null);
        try t.expectEqual(row.again orelse 0, said.again);
    }
}

test "rust.reuse an edit costs the same in a program ten times as large" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    // Functions and files. The last has ten times the files, each of which is a name to compare.
    const sizes = [_][2]usize{ .{ 2_000, 20 }, .{ 20_000, 20 }, .{ 2_000, 200 } };
    // Of an edited body, and of a new function.
    var spent: [sizes.len][2]u64 = @splat(@splat(std.math.maxInt(u64)));
    for (sizes, &spent) |size, *least| {
        var tmp = t.tmpDir(.{});
        defer tmp.cleanup();
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const rig: Rig = try .init(a, tmp.dir, 2);
        defer rig.pool.deinit();
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = "fn main() {}" });
        var lib: ArrayList(u8) = .empty;
        for (0..size[1]) |m| {
            var text: ArrayList(u8) = .empty;
            for (0..size[0] / size[1]) |f| try text.print(a, "pub fn f{d}(x:&i32)->&i32 {{x}}\n", .{f});
            try tmp.dir.writeFile(t.io, .{
                .sub_path = try fmt.allocPrint(a, "app/src/m{d}.rs", .{m}),
                .data = text.items,
            });
            try lib.print(a, "pub mod m{d};\n", .{m});
        }
        try lib.appendSlice(a, "pub fn edited()->i32 {");
        // No functions, all of them, and then the least of two edits of each kind.
        for (0..6) |i| {
            const text = if (i == 0)
                ""
            else
                try fmt.allocPrint(a, "{s}{d}}}{s}", .{
                    lib.items,
                    if (i < 4) i else 1,
                    if (i < 4) "" else ([_]S{ " fn new()->i32 {1}", " fn newer()->i32 {1}" })[i - 4],
                });
            try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = text });
            const said = try rig.check(a, true);
            errdefer debug.print("{any}, check {d}: {?t}\n{s}\n", .{ size, i, said.refused, said.text });
            try t.expect(!said.faults);
            try t.expectEqual(if (i < 2) null else @as(?usize, 1), said.edited);
            if (i >= 2) least[i / 2 - 1] = @min(least[i / 2 - 1], said.instructions);
        }
        // A virtual Mac counts none.
        if (least[0] == 0) return error.SkipZigTest;
    }
    errdefer debug.print("instructions of an edit: {any}\n", .{spent});
    try t.expect(spent[1][0] * 10 <= spent[0][0] * 12);
    // A new function needs a longer copy of the tables that have a row for each. This build also writes over the old
    // ones, which makes it eight times the instructions of a release: there it is 51 M against 55 M.
    try t.expect(spent[1][1] -| spent[0][1] <= 18_000 * 2_500);
    // For each of 180 more files: its name in one directory, a row to compare and a name in the image. This build takes
    // ten to twenty times the instructions of a release, where it is 40,000, and the most beside other work.
    try t.expect(spent[2][0] -| spent[0][0] <= 180 * 1_000_000);
}

test "rust.reuse an unrelated edit does not read a changed crate a second time" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const lib = "mod part; pub fn f()->i32 {part::n()}";
    const main = "fn main() {} fn start(x:i32)->i32 {app::f() ^ x}";
    const new = "pub struct Wrap(pub i32); mod part; pub fn f()->i32 {Wrap(part::n()).0}";
    const changed = "fn main() {} fn start(x:i32)->i32 {app::f() | x}";
    const Row = struct { lib: S, main: S, n: u8, again: ?usize = null };
    for ([_]Row{
        .{ .lib = lib, .main = main, .n = 2 },
        .{ .lib = new, .main = main, .n = 3, .again = 1 },
        .{ .lib = new, .main = changed, .n = 3, .again = 0 },
        .{ .lib = new, .main = changed, .n = 4 },
        .{ .lib = lib, .main = changed, .n = 5 },
    }, 0..) |row, i| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = row.lib });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = row.main });
        const part = try fmt.allocPrint(a, "pub fn n()->i32 {{{d}}}", .{row.n});
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/part.rs", .data = part });
        const whole = try rig.run(a, false, true);
        const kept_ = try rig.run(a, true, true);
        errdefer debug.print("edit {d}: {s}\n{s}{s}", .{ i, kept_.whole, whole.text, kept_.text });
        try t.expect(!whole.faults and !kept_.faults);
        try t.expectEqualStrings(whole.text, kept_.text);
        try t.expectEqualSlices(u8, whole.code, kept_.code);
        try t.expectEqualStrings(whole.data, kept_.data);
        if (row.again) |n| {
            try t.expect(kept_.edited != null);
            try t.expectEqual(n, kept_.again);
        }
    }
}

test "rust.reuse test executable positions come from files with caller locations" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    rig.watch = true;
    const lib =
        \\#![feature(lang_items,intrinsics)] mod part;
        \\#[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,pub col:u32}
        \\#[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\pub fn f()->i32 {part::n()}
    ;
    const part = "pub fn n()->i32 {super::caller_location().line as i32}";
    const main = "fn main() {} fn start(x:i32)->i32 {app::f() ^ x}";
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = main });
    const hidden = "\n#[cfg(any())] mod absent;\n";
    const Row = struct { lib: S, part: S, stands: bool };
    var previous: ?Rig.Said = null;
    for ([_]Row{
        .{ .lib = lib, .part = part, .stands = false },
        .{ .lib = lib ++ hidden, .part = part, .stands = true },
        .{ .lib = lib ++ "\n#[cfg(any())] static X:i32=4;\n", .part = part, .stands = true },
        .{ .lib = lib ++ hidden, .part = part, .stands = true },
        .{ .lib = lib ++ hidden, .part = "\n" ++ part, .stands = false },
        .{ .lib = lib, .part = "\n" ++ part, .stands = true },
        .{ .lib = lib, .part = part, .stands = false },
        .{ .lib = lib, .part = part ++ hidden, .stands = true },
        .{ .lib = lib, .part = "\n" ++ part ++ hidden, .stands = false },
    }, 0..) |row, i| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = row.lib });
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/part.rs", .data = row.part });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.whole, whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (previous) |was| {
            try t.expectEqual(row.stands, std.mem.eql(u8, whole.data, was.data));
            if (row.stands) try t.expectEqualSlices(u8, was.code, whole.code);
        }
        try t.expectEqual(row.stands, again.stands);
        previous = whole;
    }
}

test "rust.reuse native code knows the bodies of shims in the saved program" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const lib =
        \\#![feature(lang_items,intrinsics)]
        \\#[lang="panic_location"] pub struct Location<'a> {filename:&'a str,pub line:u32,pub col:u32}
        \\#[rustc_intrinsic] pub const fn caller_location()->&'static Location<'static>;
        \\#[track_caller] pub fn here()->i32 {caller_location().line as i32}
        \\#[lang="unsize"] pub trait Unsize<T:?Sized> {}
        \\#[lang="coerce_unsized"] pub trait CoerceUnsized<T> {}
        \\impl<'a,T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<&'a U> for &'a T {}
        \\pub fn object(f:&dyn Fn(i32)->i32)->i32 {f(1)}
        \\pub fn apply(x:i32)->i32 {let f:fn()->i32=here; object(&move |y| x ^ y) ^ f()}
        \\
    ;
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::apply(x) ^ app::value()}",
    });
    for ([_]S{ "7", "7", "9", "7" }, 0..) |value, i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "{s}pub fn value()->i32 {{{s}}}", .{ lib, value }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (i != 0) try t.expect(again.walked == null);
        if (i <= 1) try t.expectEqual(0, again.bodies_without_rows);
    }
}

test "rust.reuse imports outside an archive can trade places" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux or builtin.cpu.arch != .x86_64) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    rig.archives = &.{.{ .name = "slot", .bytes = @embedFile("../rust/tests/x86_64-linux-gnu-slot.a") }};
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::run(x) }",
    });
    const items =
        \\#[link(name="slot",kind="static")] unsafe extern "C" { fn count()->i32; static counted:i64; }
        \\unsafe extern "C" { fn getpid()->i32; fn getppid()->i32; }
        \\pub fn run(x:i32)->i32 {unsafe {
    ;
    for ([_]S{
        "getpid() ^ count() ^ getppid() ^ counted as i32 ^ x",
        "getppid() ^ count() ^ getpid() ^ counted as i32 ^ x",
        "count() ^ getppid() ^ getpid() ^ counted as i32 ^ x",
        "getpid() ^ count() ^ getppid() ^ counted as i32 ^ x",
        "getpid() ^ counted as i32 ^ count() ^ getppid() ^ x",
        "getpid() ^ counted as i32 ^ getppid() ^ x",
    }, 0..) |body, i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "{s}{s}}}}}", .{ items, body }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualStrings(switch (i) {
            0 => "nobody kept the last program",
            4, 5 => "the archives are asked for other imports",
            else => "followed",
        }, again.walked orelse "followed");
    }
}

test "rust.reuse new zeroed thread locals follow the old block" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    rig.test_child = true;
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::run(x)}",
    });
    const items =
        \\#![feature(thread_local)]
        \\#[thread_local] pub static ONE:i32=7;
        \\#[thread_local] pub static mut TWO:i32=0;
        \\#[thread_local] pub static THREE:(u64,u64,u64)=(0,0,0);
        \\pub fn run(x:i32)->i32 {
    ;
    for ([_]S{
        "x",
        "unsafe {x ^ TWO}",
        "unsafe {x ^ TWO ^ ONE}",
        "ONE ^ x ^ THREE.1 as i32",
        "unsafe {TWO ^ ONE ^ x ^ THREE.1 as i32}",
        "x",
        "unsafe {THREE.0 as i32 ^ TWO ^ ONE}",
    }, 0..) |body, i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "{s}{s}}}", .{ items, body }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualStrings(switch (i) {
            0 => "nobody kept the last program",
            2 => "a thread-local is new",
            else => "followed",
        }, again.walked orelse "followed");
    }
}

test "rust.reuse growing thread locals move the numbers of compiled C" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .linux or builtin.cpu.arch != .x86_64) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena: heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    rig.test_child = true;
    rig.compare_link = true;
    rig.archives = &.{.{ .name = "given", .bytes = @embedFile("../rust/tests/x86_64-linux-gnu-threads.a") }};
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::run(x)}",
    });
    const items =
        \\#![feature(thread_local)]
        \\#[link(name="given", kind="static")] unsafe extern "C" { fn threads_wide() -> i32; }
        \\#[thread_local] pub static ONE:i32=7;
        \\#[thread_local] pub static mut TWO:i32=0;
        \\#[thread_local] pub static THREE:(u64,u64)=(0,0);
        \\pub fn run(x:i32)->i32 {let start = unsafe { threads_wide() };
    ;
    for ([_]S{
        "start ^ ONE",
        "unsafe {start ^ TWO ^ ONE}",
        "start ^ THREE.1 as i32 ^ ONE",
        "start",
        "unsafe {start ^ ONE ^ THREE.0 as i32 ^ TWO}",
    }, 0..) |body, i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "{s}{s}}}", .{ items, body }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        try t.expectEqualSlices(u8, whole.linked, again.linked);
        try t.expectEqualStrings(
            if (i == 0) "nobody kept the last program" else "followed",
            again.walked orelse "followed",
        );
    }
}

test "rust.reuse replacing a declaration behind a false cfg keeps the crate" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const prefix = "mod part; pub fn first()->i32 {1}\n";
    const off = prefix ++ "#[cfg(never)] ";
    const old = off ++ "#[allow(dead_code)] static X:i32 = {1; 4};\n";
    const changed = off ++ "#[path=\"missing.rs\"] mod missing;\n";
    const tail = "pub fn after()->i32 {first()}";
    try compareSteps(0, &.{
        .{ .lib = old ++ tail, .part = "", .edited = null, .faults = false },
        .{ .lib = changed ++ tail, .part = "", .edited = 0, .faults = false },
        .{ .lib = changed ++ "pub fn after()->i32 {true}", .part = "", .edited = 1, .faults = true },
        .{ .lib = off ++ "use missing::x;\n" ++ tail, .part = "", .edited = 0, .faults = false },
        .{
            .lib = off ++ "const X:i32=1; const Y:i32=true;\n" ++ tail,
            .part = "",
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        .{
            .lib = prefix ++ "#[cfg(all())] const X:i32=true;\n" ++ tail,
            .part = "",
            .edited = 0,
            .again = 1,
            .faults = true,
        },
        // A syntax error prevents renewal of the crate and forces a full read.
        .{ .lib = off ++ "static X:i32=;\n" ++ tail, .part = "", .edited = null, .faults = true },
    });
}

test "rust.reuse adjacent inactive declarations in a module file keep the crate" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const lib = "mod part; pub fn f()->i32 {part::n()}";
    const first = "#[cfg(never)] #[path=\"first.rs\"] mod first;\n";
    const other = "#[cfg(never)] #[path=\"other.rs\"] mod other;\n";
    const tail = "pub fn n()->i32 {1}";
    try compareSteps(0, &.{
        .{ .lib = lib, .part = first ++ tail, .edited = null, .faults = false },
        .{ .lib = lib, .part = other ++ first ++ tail, .edited = 0, .faults = false },
        .{ .lib = lib, .part = first ++ other ++ "pub fn n()->i32 {true}", .edited = 1, .faults = true },
        .{
            .lib = lib,
            .part = other ++ "#[cfg(all())] const FIRST:i32=true;\n" ++ tail,
            .edited = 0,
            .again = 1,
            .faults = true,
        },
    });
}

test "rust.reuse a thread local whose initializer still gives the same bytes" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var rig: Rig = try .init(a, tmp.dir, 2);
    rig.test_child = true;
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::run(x)}",
    });
    const prefix = "#![feature(thread_local)] #[thread_local] static mut VALUE:i32=";
    const tail = "; pub fn run(x:i32)->i32 { unsafe { x ^ VALUE } }";
    for ([_]S{ "7", "6+1", "8", "0", "0+0", "7" }, 0..) |init, i| {
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try std.mem.concat(a, u8, &.{ prefix, init, tail }),
        });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        errdefer debug.print("step {d} {s}\n{s}{s}", .{ i, again.walked orelse "followed", whole.text, again.text });
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (i == 1 or i == 3 or i == 4) try t.expectEqual(null, again.walked);
    }
}

test "rust.reuse only the crate that read a changed source searches its buffers" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = "mod part; pub fn f()->i32 {part::n()}" });
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 {app::f() ^ x}",
    });
    for ([_]S{ "pub fn n()->i32 {1}", "pub fn n()->i32 {2}" }, 0..) |part, i| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/part.rs", .data = part });
        const whole = try rig.run(a, false, true);
        const again = try rig.run(a, true, true);
        try t.expect(!whole.faults and !again.faults);
        try t.expectEqualSlices(u8, whole.code, again.code);
        try t.expectEqualStrings(whole.data, again.data);
        if (i == 1) {
            try t.expectEqual(@as(?usize, 1), again.edited);
            try t.expectEqual(0, again.again);
            try t.expectEqual(1, again.scanned);
        }
    }
}

test "rust.reuse a crate read alongside a body edit stays read on the next landing" {
    try mixedEdits("fn main() {} fn start(x:i32)->i32 {app::f() | x}", 1);
}

test "rust.reuse an inactive insertion does not repeat a different crate's type edits" {
    try mixedEdits(mixed_main ++ "\n#[cfg(any())] mod absent;\n", 0);
}

const mixed_main = "fn main() {} fn start(x:i32)->i32 {app::f() ^ x}";

fn mixedEdits(edit: S, changed: usize) !void {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    const lib = "mod part; pub fn f()->i32 {part::n()}";
    const new = "pub struct Wrap(pub i32); mod part; pub fn f()->i32 {Wrap(part::n()).0}";
    const first = mixed_main;
    const Row = struct { lib: S, main: S, n: u8 };
    for ([_]Row{
        .{ .lib = lib, .main = first, .n = 1 },
        .{ .lib = new, .main = edit, .n = 1 },
        .{ .lib = new, .main = edit, .n = 2 },
        .{ .lib = new, .main = first, .n = 2 },
        .{ .lib = lib, .main = edit, .n = 3 },
    }, 0..) |row, i| {
        if (i != 2) {
            try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = row.lib });
            try tmp.dir.writeFile(t.io, .{ .sub_path = "app/src/main.rs", .data = row.main });
        }
        if (i != 1 and i != 3) try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/part.rs",
            .data = try fmt.allocPrint(a, "pub fn n()->i32 {{{d}}}", .{row.n}),
        });
        const whole = try rig.run(a, false, true);
        const kept_ = try rig.run(a, true, true);
        errdefer debug.print("edit {d}: {s}\n{s}{s}", .{ i, kept_.whole, whole.text, kept_.text });
        try t.expect(!whole.faults and !kept_.faults);
        try t.expectEqualSlices(u8, whole.code, kept_.code);
        try t.expectEqualStrings(whole.data, kept_.data);
        if (i == 1 or i == 2) {
            try t.expectEqual(@as(?usize, if (i == 1) changed else 1), kept_.edited);
            try t.expectEqual(@as(usize, if (i == 1) 1 else 0), kept_.again);
        }
    }
}

test "rust.reuse a changed plan replaces the previous image of the same program" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const rig: Rig = try .init(a, tmp.dir, 2);
    defer rig.pool.deinit();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "app/src/main.rs",
        .data = "fn main() {} fn start(x:i32)->i32 { app::f(x) }",
    });
    const manifest = "[workspace]\n[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n";
    const dep = "[dependencies]\ndep={path='../src/dep-1.0.0'}\n";
    const Revision = struct { plan: ?S = null, body: S, collect: bool = false };
    for ([_]Revision{
        .{ .plan = manifest ++ dep, .body = "dep::one()" },
        .{ .plan = manifest, .body = "x" },
        .{ .body = "3" },
        .{ .plan = manifest ++ dep, .body = "dep::two()" },
        .{ .body = "dep::one()" },
        .{ .body = "let _ = dep::one(); x", .collect = true },
        .{ .body = "dep::two()" },
    }) |step| {
        if (step.collect) {
            const gc = @import("../store/gc.zig");
            // Collect only images. The instances and checked bodies stay for the next edit.
            const path = "home/" ++ @import("image_room.zig").place;
            const isolated = comptime "isolated/" ++ fs.path.basename(path);
            try tmp.dir.createDirPath(t.io, "isolated");
            try tmp.dir.renamePreserve(path, tmp.dir, isolated, t.io);
            const root = try fs.path.join(a, &.{ rig.root, "isolated" });
            const cfg: gc.Config = .{ .max_bytes = 0, .min_age_secs = 0, .reserve_free = 0 };
            try t.expectEqual(1, (try gc.run(a, t.io, root, cfg, .live)).reclaimed_entries);
            try tmp.dir.renamePreserve(isolated, tmp.dir, path, t.io);
        }
        if (step.plan) |data| try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data = data });
        try tmp.dir.writeFile(t.io, .{
            .sub_path = "app/src/lib.rs",
            .data = try fmt.allocPrint(a, "pub fn f(x:i32)->i32 {{{s}}}", .{step.body}),
        });
        const whole = try rig.run(a, false, true);
        const saved = try rig.run(a, true, true);
        try t.expect(!whole.faults and saved.refused == null);
        try t.expectEqualStrings(whole.text, saved.text);
        try t.expectEqualSlices(u8, whole.code, saved.code);
        try t.expectEqualStrings(whole.data, saved.data);
        if (step.collect) try t.expectEqual(null, saved.edited);
        if (!step.collect and step.plan == null) {
            errdefer debug.print("body {s}: {s}\n", .{ step.body, saved.whole });
            try t.expectEqual(@as(?usize, 1), saved.edited);
        }
        const images = try tmp.dir.openDir(t.io, "home/" ++ @import("image_room.zig").place, .{ .iterate = true });
        defer images.close(t.io);
        var it = images.iterate();
        var count: usize = 0;
        while (try it.next(t.io)) |e| {
            if (std.mem.endsWith(u8, e.name, ".program")) count += 1;
        }
        try t.expectEqual(1, count);
    }
}

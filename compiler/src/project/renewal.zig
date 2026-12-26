//! The crates of the program itself after an edit. Those of an earlier build take the edited bodies and new functions
//! in (`names/splice.zig`). Where more than that changed, a crate is read again and its definitions keep their numbers
//! (`names/numbers.zig`), and one above it stays if nothing that it took from there is new (`names/stays.zig`).
//! `front.Plan.all` asks about one crate after the other, each after all that it depends on, and on many threads.
const std = @import("std");
const front = @import("../rust/front.zig");
const names = @import("../rust/names/crate.zig");
const ids = @import("../rust/ids.zig");
const splice = @import("../rust/names/splice.zig");
const stays_mod = @import("../rust/names/stays.zig");
const session = @import("../rust/session.zig");
const Scratch = @import("../rust/scratch.zig").Scratch;
const no = splice.no;
const Crate = names.Crate;
const Def = ids.Def;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const Io = std.Io;

pub const Renewal = struct {
    a: A,
    io: Io,
    lock: Io.Mutex = .init,
    db: *session.Database,
    /// In the plan's order, with the unit of each.
    own: []const *const Crate,
    units: []const usize,
    /// By place in `own`: the names in it, and the crates that depend on it.
    written: []const splice.Written,
    above: []const []const u32,
    /// By path, the text of the sources that changed.
    texts: *const std.StringHashMapUnmanaged(S),
    /// Crates that asked for a file that changed and is no source that a crate can take in.
    must: std.DynamicBitSetUnmanaged,
    /// Readers of edited sources, by place in own.
    touched: std.DynamicBitSetUnmanaged,
    changes: stays_mod.Changes,
    /// Functions with other bodies, and new ones.
    edited: ArrayList(Def) = .empty,
    added: ArrayList(Def) = .empty,
    gone: ArrayList(Def) = .empty,
    /// The modules with new functions.
    around: ArrayList(Def) = .empty,
    /// Crates that were read again.
    crates: ArrayList(ids.Crate) = .empty,
    /// Space for definitions in the crates read again.
    room: usize,
    scanned: usize = 0,
    /// Keep the old image for position changes alone. An inserted or replaced item
    /// justifies keeping a buffer that must be reread on its next edit.
    has_position_only_splice: bool = false,

    pub fn init(
        a: A,
        io: Io,
        db: *session.Database,
        plan: *const front.Plan,
        own: []const *const Crate,
        written: []const splice.Written,
        texts: *const std.StringHashMapUnmanaged(S),
    ) !Renewal {
        const units = try a.alloc(usize, own.len);
        var at: usize = 0;
        for (plan.built, plan.needed, 0..) |built, needed, i| {
            if (!needed or built != null) continue;
            if (at == own.len) return error.InvalidCrateOrder;
            units[at] = i;
            at += 1;
        }
        if (at != own.len) return error.InvalidCrateOrder;
        var all: usize = 0;
        for (own) |c| all += c.rows.len;
        return .{
            .a = a,
            .io = io,
            .db = db,
            .own = own,
            .units = units,
            .written = written,
            .above = try users(a, plan, units),
            .texts = texts,
            .must = try .initEmpty(a, own.len),
            .touched = try .initEmpty(a, own.len),
            .changes = .{ .a = a },
            .room = @max(1024, all / 2),
        };
    }

    /// By place in `units`, those that depend on it in any way.
    fn users(a: A, plan: *const front.Plan, units: []const usize) ![]const []const u32 {
        const below = try a.alloc(std.DynamicBitSetUnmanaged, units.len);
        const out = try a.alloc(ArrayList(u32), units.len);
        @memset(out, .empty);
        for (units, below, 0..) |unit, *set, i| {
            set.* = try .initEmpty(a, units.len);
            for (plan.units[unit].dependencies) |dependency| {
                const at = std.sort.binarySearch(usize, units, dependency.unit, order) orelse continue;
                set.set(at);
                set.setUnion(below[at]);
            }
            var it = set.iterator(.{});
            while (it.next()) |at| try out[at].append(a, @intCast(i));
        }
        const lists = try a.alloc([]const u32, units.len);
        for (lists, out) |*to, list| to.* = list.items;
        return lists;
    }

    fn order(x: usize, y: usize) std.math.Order {
        return std.math.order(x, y);
    }

    fn placeOf(r: *const Renewal, unit: usize) usize {
        return std.sort.binarySearch(usize, r.units, unit, order).?;
    }

    pub fn like(r: *const Renewal, unit: usize) *const Crate {
        return r.own[r.placeOf(unit)];
    }

    /// The crate of `unit`, with what was edited in its bodies. Null for one that has to be read again.
    pub fn stays(r: *Renewal, plan: *const front.Plan, unit: usize, scratch: *Scratch) !?*const Crate {
        try r.lock.lock(r.io);
        defer r.lock.unlock(r.io);
        const at = r.placeOf(unit);
        const c = r.own[at];
        if (r.must.isSet(at) or !r.changes.stays(c, r.written[at])) return r.again(c);
        if (!r.touched.isSet(at)) return c;
        const top = scratch.mark();
        defer scratch.rewind(top);
        const a = scratch.allocator();
        var changed: ArrayList(splice.File) = .empty;
        r.scanned += 1;
        var it = c.texts.iterator();
        while (it.next()) |e| {
            if (r.texts.get(e.value_ptr.file)) |src| try changed.append(a, .{ .buffer = e.key_ptr.*, .src = src });
        }
        if (changed.items.len == 0) return c;
        const program = try a.alloc(*const Crate, r.above[at].len + 1);
        const written = try a.alloc(splice.Written, program.len);
        program[0] = c;
        written[0] = r.written[at];
        for (r.above[at], program[1..], written[1..]) |i, *to, *w| {
            to.* = r.own[i];
            w.* = r.written[i];
        }
        const works = splice.look(r.a, a, c, program, written, changed.items) catch |err|
            return if (err == error.NotSpliced) r.again(c) else err;
        const macros = try plan.answering(r.a, plan.built, unit);
        for (works.all) |w| {
            if (w.edits.len != 0) break;
        } else r.has_position_only_splice = true;
        try r.take(c, try splice.into(r.a, scratch, @constCast(c), program, macros, changed.items, works));
        return c;
    }

    fn again(r: *Renewal, c: *const Crate) !?*const Crate {
        r.room = std.math.sub(usize, r.room, c.rows.len) catch return no("most of the package is to be read again");
        return null;
    }

    fn take(r: *Renewal, c: *const Crate, out: splice.Out) !void {
        const db = r.db;
        const id = @backingInt(c.options.id);
        if (c.rows.len > db.room(id)) return no("too many definitions are new since the image was written");
        for (out.gone) |d| db.definitions[db.offsets[id] + d.index] = .none;
        for (out.added) |d| db.definitions[db.offsets[id] + d.index] = d;
        for (out.nested) |d| try db.found(r.a, d);
        try r.edited.appendSlice(r.a, out.functions);
        try r.added.appendSlice(r.a, out.added);
        try r.gone.appendSlice(r.a, out.gone);
        try r.around.appendSlice(r.a, out.around);
    }

    /// Puts the crate that `unit` is now where the old one was, so whoever points to that has it.
    pub fn put(r: *Renewal, unit: usize, new: *Crate) !*const Crate {
        try r.lock.lock(r.io);
        defer r.lock.unlock(r.io);
        const at = r.placeOf(unit);
        const old = @constCast(r.own[at]);
        if (new.options.id != old.options.id) return error.InvalidCrateOrder;
        const db = r.db;
        const id = @backingInt(new.options.id);
        if (new.rows.len > db.room(id)) return no("too many definitions are new since the image was written");
        const program = try r.a.alloc(*const Crate, r.above[at].len);
        defer r.a.free(program);
        for (r.above[at], program) |i, *to| to.* = r.own[i];
        try r.changes.add(old, new, program);
        const places = db.definitions[db.offsets[id]..][0..new.rows.len];
        for (places, 0..) |*to, i| {
            const d: Def = .{ .crate = @intCast(id), .index = @intCast(i) };
            const was = i < old.rows.len and there(old, d);
            const is = there(new, d);
            to.* = if (is) d else .none;
            if (is and !was) try r.added.append(r.a, d);
            if (was and !is) try r.gone.append(r.a, d);
        }
        old.* = new.*;
        db.places[id] = .empty;
        for (places) |d| if (d != Def.none) try db.found(r.a, d);
        try r.crates.append(r.a, new.options.id);
        return old;
    }

    /// Only the root is in nothing.
    fn there(c: *const Crate, d: Def) bool {
        return d.index == 0 or c.column(d, .parent) != Def.none;
    }
};

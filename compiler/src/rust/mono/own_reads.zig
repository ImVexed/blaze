//! What a program reads for the parts that it makes for itself: tables, statics, functions that pass arguments on, and
//! what starts it. An instance keeps what it read beside its code. These parts have no record, so without this nobody
//! knows whether an edit reaches them.
const std = @import("std");
const reads = @import("../types/reads.zig");
const Event = @import("../code/requests.zig").Event;
const record = @import("record.zig");
const Def = @import("../ids.zig").Def;
const Map = @import("../map.zig").Map;
const A = std.mem.Allocator;

pub const OwnReads = struct {
    a: A,
    r: *reads.Reads,
    /// For the parts that instances asked for.
    asked: Map(reads.Ref, void) = .empty,
    /// How deep the frame lies in which the needs of an instance are met.
    aside: ?usize = null,

    /// All that is read from here on counts, but for what `job` leaves out.
    pub fn init(a: A, r: *reads.Reads) OwnReads {
        r.open();
        return .{ .a = a, .r = r };
    }

    /// The end of a job for which `r.open` was called. An instance has its own reads.
    pub fn job(own: *OwnReads, linked: bool) void {
        if (linked) own.r.drop() else own.r.touch(own.r.close());
    }

    /// Whether nothing is made here but the numbers that an instance asks for. That is so until a part opens its frame.
    pub fn saidByInstance(own: *const OwnReads) bool {
        return own.aside == own.r.depth().open;
    }

    /// Whether the program makes something for `x` that no instance has the reads of. The number of a function and the
    /// place of a caller location follow from what the instance says.
    pub fn makes(x: record.Need) bool {
        return switch (x) {
            .function, .demanded, .address, .bounds, .machine, .site => false,
            .table, .routine, .static, .personality, .@"resume", .end => true,
        };
    }

    /// The end of a need for which `r.open` was called.
    pub fn part(own: *OwnReads) A.Error!void {
        const ref = own.r.close();
        if (ref != reads.Ref.none) try own.asked.put(own.a, ref, {});
    }

    /// An initializer can put several statics in the program. Each depends on the whole request.
    pub fn pieces(own: *OwnReads, data: *Map(Event, reads.Ref), list: []const u32) A.Error!void {
        const ref = own.r.close();
        for (list) |piece| try own.add(data, .piece, piece, ref);
    }

    /// A thread-local has a number in the template instead of a piece in the globals.
    pub fn thread(own: *OwnReads, data: *Map(Event, reads.Ref), number: u32) A.Error!void {
        try own.add(data, .thread, number, own.r.close());
    }

    /// The program asks for a function address after it has placed the data that names it.
    pub fn wanted(own: *OwnReads, data: *Map(Event, reads.Ref), number: u32) A.Error!void {
        try own.add(data, .wanted, number, own.r.close());
    }

    fn add(
        own: *OwnReads,
        data: *Map(Event, reads.Ref),
        kind: @FieldType(Event, "kind"),
        number: u32,
        ref: reads.Ref,
    ) A.Error!void {
        const r = own.r;
        if (ref == reads.Ref.none) return;
        const at = std.math.cast(u29, number) orelse return own.asked.put(own.a, ref, {});
        const entry = try data.getOrPutValue(own.a, .{ .kind = kind, .at = at }, ref);
        if (entry.value_ptr.* == ref) return;
        r.open();
        r.touch(entry.value_ptr.*);
        r.touch(ref);
        entry.value_ptr.* = r.close();
    }

    /// After the last part. Until then no thread but this one may ask anything of the queue's worker.
    pub fn close(own: *OwnReads) reads.Ref {
        var it = own.asked.keyIterator();
        while (it.next()) |ref| own.r.touch(ref.*);
        return own.r.close();
    }
};

//! The body of a function as one piece of memory. A file that holds it can be mapped and used where it lies.
const std = @import("std");
const ssa = @import("mod.zig");
const dense = @import("../../store/dense.zig");
const Insts = std.MultiArrayList(ssa.Inst);
const Bytes = []align(@alignOf(ssa.Inst)) u8;

const lists = .{ "blocks", "block_preds", "phi_incomings", "call_args" };
comptime {
    for (lists) |name| if (!dense.dense(Of(name)) or @alignOf(Of(name)) > @alignOf(ssa.Inst)) @compileError(name);
    for (@typeInfo(ssa.Inst).@"struct".field_types) |T| if (!dense.dense(T)) @compileError(@typeName(T));
}
fn Of(comptime name: []const u8) type {
    return std.meta.Child(@FieldType(@FieldType(ssa.Function, name), "items"));
}

pub const Lens = struct {
    insts: u32,
    lists: [lists.len]u32,

    pub fn of(f: *const ssa.Function) Lens {
        var n: Lens = .{ .insts = @intCast(f.insts.len), .lists = undefined };
        inline for (lists, &n.lists) |name, *len| len.* = @intCast(@field(f, name).items.len);
        return n;
    }

    pub fn size(n: Lens) usize {
        var sum = Insts.capacityInBytes(n.insts);
        inline for (lists, n.lists) |name, len| sum += @as(usize, len) * @sizeOf(Of(name));
        return sum;
    }
};

/// `out` has `Lens.size` bytes.
pub fn put(out: Bytes, f: *const ssa.Function) void {
    var own = f.*;
    const whole = over(out, .of(f), &own);
    std.debug.assert(whole);
    inline for (lists) |name| @memcpy(@field(own, name).items, @field(f, name).items);
    inline for (comptime std.enums.values(Insts.Field)) |field| @memcpy(own.insts.items(field), f.insts.items(field));
}

/// Gives `f` the body in `bytes`, which stay its memory: whoever makes a list of it longer copies that list. False where
/// they are not the body of such lengths.
pub fn over(bytes: Bytes, n: Lens, f: *ssa.Function) bool {
    if (bytes.len != n.size()) return false;
    var at: usize = 0;
    inline for (lists, n.lists) |name, len| {
        const T = Of(name);
        @field(f, name) = .fromOwnedSlice(@as([*]T, @ptrCast(@alignCast(bytes[at..].ptr)))[0..len]);
        at += @as(usize, len) * @sizeOf(T);
    }
    // Four bytes or more each, so what follows is aligned.
    f.insts = .{ .bytes = @alignCast(bytes[at..].ptr), .len = n.insts, .capacity = n.insts };
    return true;
}

test "ir.ssa a body is the same in the memory of a file" {
    const t = std.testing;
    var b = try ssa.SsaBuilder.init(t.allocator, "f", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    const blocks = [_]ssa.BlockId{ try b.createBlock(), try b.createBlock(), try b.createBlock() };
    const x: ssa.VarId = 0;
    try b.declareVar(x, .u64);
    b.switchToBlock(blocks[0]);
    const args = [_]ssa.ValueId{ try b.param(1), try b.param(0) };
    try b.writeVar(x, blocks[0], args[0]);
    try b.branch(args[1], blocks[1], blocks[2]);
    b.switchToBlock(blocks[1]);
    try b.writeVar(x, blocks[1], try b.call(7, .u64, &args));
    try b.jump(blocks[2]);
    b.switchToBlock(blocks[2]);
    try b.ret(try b.readVar(x, blocks[2]));
    var f = try b.finish();
    defer f.deinit(t.allocator);
    for (Lens.of(&f).lists) |len| try t.expect(len != 0);
    const n: Lens = .of(&f);
    const bytes = try t.allocator.alignedAlloc(u8, .of(ssa.Inst), n.size());
    defer t.allocator.free(bytes);
    put(bytes, &f);
    var g = f.emptyBody();
    try t.expect(!over(bytes[0 .. bytes.len - 4], n, &g));
    try t.expect(over(bytes, n, &g));
    inline for (lists) |name| try t.expectEqualSlices(Of(name), @field(f, name).items, @field(g, name).items);
    for (0..f.insts.len) |i| try t.expectEqual(f.insts.get(i), g.insts.get(i));
    // An absent one has no bytes.
    const none = f.emptyBody();
    try t.expectEqual(0, Lens.of(&none).size());
    try t.expect(over(bytes[0..0], .of(&none), &g) and g.absent());
}

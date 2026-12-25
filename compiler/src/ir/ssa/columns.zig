//! The body of a function as one piece of memory. A file that holds it can be mapped and used where it lies.
const std = @import("std");
const ssa = @import("mod.zig");
const dense = @import("../../store/dense.zig");
const Insts = std.MultiArrayList(ssa.Inst);
pub const alignment = 8;
const Bytes = []align(alignment) u8;

const lists = .{ "blocks", "block_preds", "phi_incomings", "call_args" };
comptime {
    for (lists) |name| if (!dense.dense(Of(name)) or @alignOf(Of(name)) > @alignOf(ssa.Inst)) @compileError(name);
    for (@typeInfo(ssa.Inst).@"struct".field_types) |T| if (!dense.dense(T)) @compileError(@typeName(T));
}

fn Of(comptime name: []const u8) type {
    return std.meta.Child(@FieldType(@FieldType(ssa.Function, name), "items"));
}

/// A function but for its name and its lists, in front of them.
const Plain = extern struct {
    attrs: u64,
    distinct: u32,
    insts: u32,
    lists: [lists.len]u32,
    params: [ssa.MAX_PARAMS]ssa.IrType,
    count: u8,
    result: ssa.IrType,
    convention: @FieldType(ssa.Function, "convention"),
    pad: [5]u8 = @splat(0),

    fn of(f: *const ssa.Function) Plain {
        var out: Plain = .{
            .attrs = @bitCast(f.attrs),
            .distinct = f.param_noalias_mask,
            .insts = @intCast(f.insts.len),
            .lists = undefined,
            .params = @splat(.void),
            .count = f.param_count,
            .result = f.ret_type,
            .convention = f.convention,
        };
        inline for (lists, &out.lists) |name, *len| len.* = @intCast(@field(f, name).items.len);
        @memcpy(out.params[0..f.param_count], f.param_types[0..f.param_count]);
        return out;
    }

    fn size(p: *const Plain) usize {
        var sum = @sizeOf(Plain) + Insts.capacityInBytes(p.insts);
        inline for (lists, p.lists) |name, len| sum += @as(usize, len) * @sizeOf(Of(name));
        return sum;
    }
};

pub fn size(f: *const ssa.Function) usize {
    return Plain.of(f).size();
}

/// `out` has `size` bytes. The name is the caller's to keep, and machine code has no such form.
pub fn put(out: Bytes, f: *const ssa.Function) void {
    std.debug.assert(f.machine == null);
    const plain: Plain = .of(f);
    @memcpy(out[0..@sizeOf(Plain)], std.mem.asBytes(&plain));
    const own = over(out).?;
    inline for (lists) |name| @memcpy(@field(own, name).items, @field(f, name).items);
    inline for (comptime std.enums.values(Insts.Field)) |field| @memcpy(own.insts.items(field), f.insts.items(field));
}

/// The function in `bytes`, without a name. They stay its memory: whoever makes a list of it longer copies that list.
/// Null where they are none.
pub fn over(bytes: Bytes) ?ssa.Function {
    if (bytes.len < @sizeOf(Plain)) return null;
    const p: *const Plain = @ptrCast(bytes.ptr);
    if (bytes.len != p.size() or p.count > ssa.MAX_PARAMS) return null;
    var f: ssa.Function = .{
        .name = "",
        .param_noalias_mask = p.distinct,
        .attrs = @bitCast(p.attrs),
        .param_types = p.params,
        .param_count = p.count,
        .ret_type = p.result,
        .convention = p.convention,
    };
    var at: usize = @sizeOf(Plain);
    inline for (lists, p.lists) |name, len| {
        const T = Of(name);
        @field(f, name) = .fromOwnedSlice(@as([*]T, @ptrCast(@alignCast(bytes[at..].ptr)))[0..len]);
        at += @as(usize, len) * @sizeOf(T);
    }
    // Four bytes or more each, so what follows is aligned.
    f.insts = .{ .bytes = @alignCast(bytes[at..].ptr), .len = p.insts, .capacity = p.insts };
    return f;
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
    f.attrs.cold = true;
    f.param_noalias_mask = 2;
    inline for (lists) |name| try t.expect(@field(f, name).items.len != 0);
    const bytes = try t.allocator.alignedAlloc(u8, .fromByteUnits(alignment), size(&f));
    defer t.allocator.free(bytes);
    put(bytes, &f);
    try t.expectEqual(null, over(bytes[0 .. bytes.len - 4]));
    try t.expectEqual(null, over(bytes[0..8]));
    const g = over(bytes).?;
    try t.expect(std.meta.eql(f.signature().result, g.ret_type) and
        f.attrs == g.attrs and
        f.param_noalias_mask == g.param_noalias_mask and
        f.convention == g.convention);
    try t.expectEqualSlices(ssa.IrType, f.signature().params, g.signature().params);
    inline for (lists) |name| try t.expectEqualSlices(Of(name), @field(f, name).items, @field(g, name).items);
    for (0..f.insts.len) |i| try t.expectEqual(f.insts.get(i), g.insts.get(i));
    // An absent one has no lists.
    const none = f.emptyBody();
    try t.expectEqual(@sizeOf(Plain), size(&none));
    put(bytes[0..@sizeOf(Plain)], &none);
    try t.expect(over(bytes[0..@sizeOf(Plain)]).?.absent());
}

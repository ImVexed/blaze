//! The names shared by the writer and the collector. Removing the program or the update
//! still leaves a usable base. Without the base neither of the other files can be used.
const std = @import("std");

pub const directory = "instances-2";
pub const slots = 1 << 8;
pub const width = 2;
pub const program = "-program";
pub const since = "-since";

pub const Part = enum { program_image, update, base };
pub const File = struct { slot: u8, part: Part };

pub fn identify(name: []const u8) ?File {
    if (name.len < width) return null;
    for (name[0..width]) |c| if (!std.ascii.isDigit(c) and (c < 'a' or c > 'f')) return null;
    const slot = std.fmt.parseInt(u8, name[0..width], 16) catch unreachable;
    const part: Part = if (name.len == width)
        .base
    else if (std.mem.eql(u8, name[width..], since))
        .update
    else if (std.mem.eql(u8, name[width..], program))
        .program_image
    else
        return null;
    return .{ .slot = slot, .part = part };
}

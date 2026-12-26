//! Feature closure for one package and one resolver domain. The caller
//! unifies requests from incoming edges before calling expand again.
const std = @import("std");
const m = @import("model.zig");
const S = m.S;
const A = std.mem.Allocator;
const mem = std.mem;
const Names = std.StringArrayHashMapUnmanaged(void);

const Alias = struct {
    optional: bool = false,
    available: bool = false,
    suppressed: bool = false,
    active: bool = false,
    forwarded: Names = .empty,

    fn merged(self: Alias, a: A, declared: []const S) ![]const S {
        if (self.forwarded.count() == 0) return declared;
        if (declared.len == 0) return self.forwarded.keys();
        var names: Names = .empty;
        for (declared) |name| try names.put(a, name, {});
        for (self.forwarded.keys()) |name| try names.put(a, name, {});
        return names.keys();
    }
};

pub const Domain = struct {
    opts: m.Options,
    host: bool,

    pub fn includes(d: Domain, dep: m.Dep) !bool {
        const expr = dep.target orelse return true;
        const host = d.host or dep.kind == .build;
        return @import("cfg.zig").matches(expr, if (host) d.opts.host else d.opts.target, if (host) .host else .target);
    }
};

const Closure = struct {
    domain: ?Domain = null,
    a: A,
    aliases: std.StringArrayHashMapUnmanaged(Alias) = .empty,
    declarations: std.StringArrayHashMapUnmanaged([]const S) = .empty,
    enabled: Names = .empty,
    /// What `error.UnknownFeature` is about.
    unknown: *S,

    fn index(self: *Closure, p: m.Package) !void {
        for (p.deps) |dep| {
            const entry = try self.aliases.getOrPut(self.a, dep.name);
            if (!entry.found_existing) entry.value_ptr.* = .{};
            if (dep.optional) {
                entry.value_ptr.optional = true;
                if (self.domain == null or try self.domain.?.includes(dep)) entry.value_ptr.available = true;
            }
        }
        for (p.features) |feature| {
            const entry = try self.declarations.getOrPut(self.a, feature.name);
            if (entry.found_existing) return error.DuplicateFeature;
            entry.value_ptr.* = feature.values;
            // Even an inactive dep: reference suppresses the implicit feature.
            for (feature.values) |value| {
                if (mem.startsWith(u8, value, "dep:")) {
                    const alias = self.aliases.getPtr(value[4..]) orelse return error.UnknownFeatureDependency;
                    if (!alias.optional) return error.RequiredFeatureDependency;
                    alias.suppressed = true;
                }
            }
        }
    }

    fn implicit(self: *const Closure, name: S) bool {
        const alias = self.aliases.getPtr(name) orelse return false;
        return alias.optional and !alias.suppressed and !self.declarations.contains(name);
    }

    fn enable(self: *Closure, name: S) !void {
        if (self.implicit(name)) {
            self.aliases.getPtr(name).?.active = true;
        } else if (!self.declarations.contains(name)) {
            self.unknown.* = name;
            return error.UnknownFeature;
        }
        try self.enabled.put(self.a, name, {});
    }

    fn visit(self: *Closure, value: S) !void {
        if (mem.startsWith(u8, value, "dep:")) {
            const alias = self.aliases.getPtr(value[4..]) orelse return error.UnknownFeatureDependency;
            if (!alias.optional) return error.RequiredFeatureDependency;
            alias.active = true;
            return;
        }
        const slash = mem.findScalar(u8, value, '/') orelse return self.enable(value);
        const weak = slash != 0 and value[slash - 1] == '?';
        const name = value[0 .. slash - @as(usize, @intFromBool(weak))];
        const child = value[slash + 1 ..];
        if (name.len == 0 or child.len == 0 or mem.findScalar(u8, child, '/') != null) {
            return error.InvalidFeatureForward;
        }
        const alias = self.aliases.getPtr(name) orelse return error.UnknownFeatureDependency;
        if (weak and !alias.optional) return error.WeakRequiredDependency;
        // Forwarding implies the local feature only through an active dependency.
        // A direct request for the feature still counts on every target.
        if (!weak and alias.optional and alias.available) {
            alias.active = true;
            if (self.implicit(name) or self.declarations.contains(name)) try self.enable(name);
        }
        // Keep weak requests pending until all local features have fired.
        try alias.forwarded.put(self.a, child, {});
    }
};

fn less(_: void, left: S, right: S) bool {
    return mem.order(u8, left, right) == .lt;
}

/// The names of all that a package has.
pub fn every(a: A, p: m.Package) ![]const S {
    var unknown: S = undefined;
    var c: Closure = .{ .a = a, .unknown = &unknown };
    try c.index(p);
    var all: Names = .empty;
    for (c.declarations.keys()) |name| try all.put(a, name, {});
    for (c.aliases.keys()) |name| if (c.implicit(name)) try all.put(a, name, {});
    return all.keys();
}

/// All temporary storage and the returned slices live in the plan arena.
pub fn expand(a: A, p: m.Package, requested: []const S, defaults: bool, testing: bool, unknown: *S) !m.Expansion {
    return expandIn(a, p, requested, defaults, testing, unknown, null);
}

pub fn expandIn(
    a: A,
    p: m.Package,
    requested: []const S,
    defaults: bool,
    testing: bool,
    unknown: *S,
    domain: ?Domain,
) !m.Expansion {
    var c: Closure = .{ .a = a, .unknown = unknown, .domain = domain };
    if (requested.len != 0 or defaults) {
        try c.index(p);
        if (defaults and (c.declarations.contains("default") or c.implicit("default"))) try c.enable("default");
        for (requested) |name| try c.visit(name);
        var i: usize = 0;
        while (i < c.enabled.count()) : (i += 1) {
            const values = c.declarations.get(c.enabled.keys()[i]) orelse continue;
            for (values) |value| try c.visit(value);
        }
    }
    var out: std.ArrayList(m.Request) = .empty;
    for (p.deps, 0..) |dep, i| {
        if (dep.kind == .dev and !testing) continue;
        const alias = c.aliases.getPtr(dep.name);
        if (dep.optional and (alias == null or !alias.?.active)) continue;
        try out.append(a, .{
            .dep = i,
            .features = if (alias) |state| try state.merged(a, dep.features) else dep.features,
        });
    }
    const features = c.enabled.keys();
    mem.sort(S, features, {}, less);
    return .{ .features = features, .requests = out.items };
}

test "rust.package feature closure, renamed and weak forwarding, implicit names and cycles" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p: m.Package = .{
        .name = "root",
        .version = "1.0.0",
        .deps = &.{
            .{ .name = "x", .package = "other", .optional = true, .features = &.{"base"} },
            .{ .name = "y", .package = "y", .optional = true },
            .{ .name = "z", .package = "z", .kind = .dev },
            .{ .name = "x", .package = "other", .optional = true, .kind = .build },
        },
        .features = &.{
            .{ .name = "default", .values = &.{ "x?/flag", "a" } },
            .{ .name = "a", .values = &.{ "b", "y/on" } },
            .{ .name = "b", .values = &.{ "a", "dep:x" } },
            .{ .name = "weak", .values = &.{"x?/flag"} },
        },
    };
    const Case = struct {
        requested: []const S,
        defaults: bool,
        testing: bool,
        expected: []const S,
        edges: []const usize,
    };
    var unknown: S = "";
    for ([_]Case{
        .{
            .requested = &.{},
            .defaults = true,
            .testing = false,
            .expected = &.{ "a", "b", "default", "y" },
            .edges = &.{ 0, 1, 3 },
        },
        .{ .requested = &.{"weak"}, .defaults = false, .testing = false, .expected = &.{"weak"}, .edges = &.{} },
        .{ .requested = &.{"y"}, .defaults = false, .testing = true, .expected = &.{"y"}, .edges = &.{ 1, 2 } },
        .{
            .requested = &.{ "b", "weak" },
            .defaults = false,
            .testing = true,
            .expected = &.{ "a", "b", "weak", "y" },
            .edges = &.{ 0, 1, 2, 3 },
        },
    }) |case| {
        const result = try expand(a, p, case.requested, case.defaults, case.testing, &unknown);
        try t.expectEqual(case.expected.len, result.features.len);
        for (case.expected, result.features) |want, got| try t.expectEqualStrings(want, got);
        try t.expectEqual(case.edges.len, result.requests.len);
        for (case.edges, result.requests) |dep, req| {
            try t.expectEqual(dep, req.dep);
            if (dep == 0) {
                try t.expectEqual(2, req.features.len);
                try t.expectEqualStrings("base", req.features[0]);
                try t.expectEqualStrings("flag", req.features[1]);
            }
            if (dep == 3) try t.expectEqualStrings("flag", req.features[0]);
        }
    }
    const all = try every(a, p);
    for ([_]S{ "default", "a", "b", "weak", "y" }, all) |want, got| try t.expectEqualStrings(want, got);
    try t.expectError(error.UnknownFeature, expand(a, p, &.{"x"}, false, false, &unknown));
    try t.expectError(error.UnknownFeature, expand(a, p, &.{"absent"}, true, false, &unknown));
    try t.expectEqualStrings("absent", unknown);
    try t.expectError(error.WeakRequiredDependency, expand(a, p, &.{"z?/flag"}, false, true, &unknown));
}

test "rust.package forwarding to an inactive target does not enable its implicit feature" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const pkg = @import("mod.zig");
    var cache: pkg.Cache = .{ .a = a, .io = t.io, .index_dir = "", .src_dir = "", .until = null };
    const root: m.Package = .{
        .name = "app",
        .dir = "app",
        .version = "1.0.0",
        .resolver = 2,
        .deps = &.{.{ .name = "other", .package = "other", .optional = true, .target = "cfg(windows)" }},
        .features = &.{
            .{ .name = "forward", .values = &.{"other/sub"} },
            .{ .name = "direct", .values = &.{"other"} },
        },
    };
    for ([_]S{ "direct", "forward" }, [_]usize{ 2, 1 }) |feature, count| {
        var opts: m.Options = .to("x86_64-unknown-linux-gnu");
        opts.features = &.{feature};
        const nodes = try pkg.resolve(a, pkg.Historical{ .c = &cache }, .{ .roots = &.{root}, .opts = opts });
        try t.expectEqual(1, nodes.len);
        try t.expectEqual(count, nodes[0].features.len);
        try t.expectEqualStrings(feature, nodes[0].features[0]);
    }
}

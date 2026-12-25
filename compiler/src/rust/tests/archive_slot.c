// Code that reads the address of its global from a slot, the only one. From compiler/:
//   zig cc -target x86_64-linux-gnu -O2 -g0 -fPIC -fno-sanitize=all -fno-stack-protector -fno-asynchronous-unwind-tables -c src/rust/tests/archive_slot.c -o .zig-cache/slot.o
//   zig ar rcsD src/rust/tests/x86_64-linux-gnu-slot.a .zig-cache/slot.o
// As long as the slot is aligned to, so that the slot starts where it ends.
long counted = 30;
int count(void) { return (int)counted++; }

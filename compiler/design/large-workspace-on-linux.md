# A large workspace on Linux

This is the state of the branch `lead/v1-linux` on 23 December 2026. It started at 77079f5dc6 and has upstream's main up to 0f71babfc5 merged. Its changes remove faults that stop Blaze on large Cargo workspaces on Linux x86-64, such as those with Bevy and tokio, and inside containers.

## Changes

| Change on this branch | Why it was needed |
|---|---|
| `BLAZE_SANDBOX=container` | Docker's seccomp profile refuses `pidfd_getfd`, and Incus refuses `SECCOMP_FILTER_FLAG_NEW_LISTENER`. Every build script and macro was then refused. With this variable Blaze runs them without its own sandbox, so use it only where a container is the sandbox. In Docker, `--cap-add SYS_PTRACE` is enough for Blaze's own sandbox to work. |
| `nm` reads ELF objects | jemalloc's build script calls `nm`. |
| Goal limit `1 << 17`, loans limit `1 << 13` | `#[derive(SystemParam)]` on a struct of fifty queries asks more than ten thousand goals. Running out of goals now means "not checked" and no longer E0275. |
| Borrow check of suspended futures, opaque futures and auto traits | `tokio::spawn` of large futures. |
| Edition 2021 rules for the tail of an async body | Temporaries were dropped too late. |
| `check --tests` | Checks the code under `#[cfg(test)]` without running it. |
| Closure captures of `let _ = *x` and of a match guard's fake borrow | Both stopped with GapCapturePath. |
| A duplicate name is reported at its second definition | It was reported at the first line of the crate. |
| Edits beside macros that remember calls are spliced | Bevy's derives keep a manifest in a static, and one such call made every edit read the whole package again. |
| Nested statics are counted, not the calls that lead to one | A static behind 128 calls stopped the program with ConstantDepth. |
| Native code above 64 MiB is kept | It was dropped without a word, so each build of a large program generated all of its code again. |
| Instances above 1 GiB are read | They were written and then refused with StreamTooLong, so the second build of a very large program failed. |

The last three have been tried only on small programs: a static behind 140 calls builds and runs, and the tests of the topics `any number of calls`, `native pack`, `instances`, `splice`, `capture` and `duplicate` pass. The whole test suite was not run on this branch.

## What still fails

- **`atexit`.** On glibc it lies only in `libc_nonshared.a`, which Blaze does not link. A program that calls it, for example through a C library, ends at its start with `undefined symbol: atexit`.
- **A literal that does not fit** (`fn f() -> u8 { 256 }`) is accepted. In rustc it is an error of the `overflowing_literals` lint.
- **One selected test pays for all.** `mono/footprint.zig` walks the calls of every test, also when the filter selects one.
- **An unchanged test is linked again** when the program links C archives. It does not take the short way in `checkedProgram` of `project/commands.zig`.

## How to resume

1. Build with Zig 0.17.1 in `compiler/`: `zig build install host-tools -Doptimize=fast -Dcpu=x86_64_v3`. This takes about 30 minutes on one core. Without `-Dcpu` the program runs only on processors like the one that built it.
2. In a container set `BLAZE_SANDBOX=container`. `BLAZE_TIMES=1` prints the phases. `BLAZE_WHY=1` prints unproven debts and, for an edit that was not spliced, the line of the rule that refused it.
3. Link `libc_nonshared.a` on glibc, or define `atexit` over `__cxa_atexit`.
4. Compute footprints only for the tests that the filter selects.
5. Let `blaze test` use the kept image of the program when nothing changed.

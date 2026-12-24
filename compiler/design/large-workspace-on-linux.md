# A large workspace on Linux

State on 23 December 2026 of the branch `lead/v1-linux`. It started at 77079f5dc6 and has upstream's main up to 0f71babfc5 merged. The workspace that was tried is private: a server program on Bevy and tokio, of about 1.3 million functions, with test crates of its own. `cargo` builds and tests it.

## What works

- `blaze check` finishes the server: every body is checked, and there is no error.
- `blaze check --tests` finishes the shared library, the crate that starts the server and two of the test crates that were tried.
- `blaze test` of a small test crate (351,419 functions) builds, links, runs one named test and reports that it passed.
- `blaze test` of a large test crate (1,187,194 functions) compiles and links, but its program does not start: see below.

| Change on this branch | Why it was needed |
|---|---|
| `BLAZE_SANDBOX=container` | Docker's seccomp profile refuses `pidfd_getfd`, and Incus refuses `SECCOMP_FILTER_FLAG_NEW_LISTENER`. Every build script and macro then ended with status 67. With this variable Blaze runs them without its own sandbox, so use it only where a container is the sandbox. |
| `nm` reads ELF objects | jemalloc's build script calls `nm`. |
| Goal limit `1 << 17`, loans limit `1 << 13` | `#[derive(SystemParam)]` on a struct of fifty queries asks more than ten thousand goals. Running out of goals now means "not checked" and no longer E0275. |
| Borrow check of suspended futures, opaque futures and auto traits | `tokio::spawn` of large futures. |
| Edition 2021 rules for the tail of an async body | Temporaries were dropped too late. |
| `check --tests` | Checks the code under `#[cfg(test)]` without running it. |
| Closure captures of `let _ = *x` and of a match guard's fake borrow | Both stopped with GapCapturePath. |
| A duplicate name is reported at its second definition | It was reported at the first line of the crate. |
| Edits beside macros that remember calls are spliced | Bevy's derives keep a manifest in a static, and one such call made every edit read the whole package again. |
| Nested statics are counted, not the calls that lead to one | A static behind 128 calls stopped the server program with ConstantDepth. |
| Native code above 64 MiB is kept | It was dropped without a word, so each build of a large program generated all of its code again. |
| Instances above 1 GiB are read | They were written and then refused with StreamTooLong, so the second build of the large test crate failed. |

The last three were made after the measurements below and are not in them. They compile, and the tests of the topics `any number of calls`, `native pack`, `instances` and `splice` pass, and a small program with a static behind 140 calls now builds and runs, but none of the three has been tried on the workspace. The whole test suite was not run on this branch.

## What fails

- **`atexit`.** A C library of the large test crate calls it. On glibc it lies only in `libc_nonshared.a`, which Blaze does not link, so the program ends at its start with `undefined symbol: atexit`.
- **The server program.** Two functions stopped with ConstantDepth. The fix is on the branch, but what those two functions call has not been compiled yet, so another error may follow.
- **A test crate that reads a file of another member** was not tried to the end, because that file was missing in the copy.
- **A literal that does not fit** (`fn f() -> u8 { 256 }`) is accepted. In rustc it is an error of the `overflowing_literals` lint.

## Numbers

A `fast` build of commit 6b4f35bbb6 on an x86-64 server (Broadwell) with much other load, 4 CPUs.

| Step | Wall | Processor |
|---|---|---|
| Small test crate, first build and one test | 530 s | 629 s |
| The same, nothing changed | 119 s | 137 s |
| The same, one body of the shared library changed | 181 s | 143 s |
| Large test crate, first build, up to the start of the program | 396 s | 672 s |
| Server program, first build, up to the error | 1,286 s | 1,307 s |
| Check of the server, nothing changed | 0.2 s | 0.2 s |
| Check of the server, one body of the shared library changed | 37 s | 42 s |
| The same change undone, or a new function in another library | 0.6 s | 0.6 s |

Two causes make up most of the 137 s of an unchanged test:

1. `mono/footprint.zig` walks the calls of all 426 tests, although one is selected. That takes 71 s of wall time. A small library shows the same: with 1, 100 and 400 tests that reach 3,000 functions, one selected test spends 0.08, 0.7 and 3.3 s there.
2. The native code of 351,419 functions is generated again, because it was not kept above 64 MiB. That takes 10 to 32 s.

A check after an edit takes 0.6 s when the kept image of the program fits. The first edit after the program was read anew costs 37 s: 13 s of it write that image and about 15 s read the package.

## How to resume

1. Build with Zig 0.17.1 in `compiler/`: `zig build install host-tools -Doptimize=fast -Dcpu=x86_64_v3`. This takes about 30 minutes on one core. Without `-Dcpu` the program runs only on processors like the one that built it.
2. In a container set `BLAZE_SANDBOX=container`. `BLAZE_TIMES=1` prints the phases. `BLAZE_WHY=1` prints unproven debts and, for an edit that was not spliced, the line of the rule that refused it.
3. Link `libc_nonshared.a` on glibc, or define `atexit` over `__cxa_atexit`.
4. Compute footprints only for the tests that the filter selects.
5. Let `blaze test` use the kept image of the program when nothing changed. A program that links C archives does not take that way today (`checkedProgram` in `project/commands.zig`).
6. Build the server program again and look for what follows ConstantDepth.

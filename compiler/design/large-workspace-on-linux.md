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
| A finished build has a record also with `-o`, with C archives and with macros that read their package | Without one, an unchanged build read, checked and linked everything again. |
| What the tests reach is kept beside their program | Another filter built the whole program again. |
| Each thread fills its own chunk of the shared arena | With 32 threads most of the time went into page faults on the same page table. |
| A build puts edited functions into the crates of the last one | It read, named and checked every crate of the program again after each edit. Only `check` used their image. |
| The bodies of kept instances lie in their file as in memory, and a build maps that file | It read the file into memory, decoded each body from it and copied that once more to write the numbers of the program into it. |
| What few instances an edit makes go to a second file | It wrote the file of all instances again once an eighth of them had changed, and until then made the changed ones in every build. |
| The graph of the instances is kept with the readers of each thing | Each build turned the whole graph around to find who had read the few things that changed. |
| Edits go into files that `include!` reads | Such a file counted as text that something had read, so each edit of one read the whole package again. A new function in one still does. |
| After an edit of bodies a build starts from the program that the last one linked. It makes what the edited functions ask for and the program does not have, and gives everything the number and the place that a walk of the whole program would | It went through all instances of the program again to give each its number. After an edit of anything but bodies it still does. |

The rows on nested statics, native code and instances have been tried only on small programs: a static behind 140 calls builds and runs, and the tests of the topics `any number of calls`, `native pack`, `instances`, `splice`, `capture` and `duplicate` pass. The whole test suite was not run on this branch.

## What still fails

- **A literal that does not fit** (`fn f() -> u8 { 256 }`) is accepted. In rustc it is an error of the `overflowing_literals` lint.

## How to resume

1. Build with Zig 0.17.1 in `compiler/`: `zig build install host-tools -Doptimize=fast -Dcpu=x86_64_v3`. This takes about 30 minutes on one core. Without `-Dcpu` the program runs only on processors like the one that built it.
2. In a container set `BLAZE_SANDBOX=container`. `BLAZE_TIMES=1` prints the phases. `BLAZE_WHY=1` prints unproven debts and why an unchanged build was made again. Each build says how many edited functions it put into the crates of an earlier build, or why it read the whole package again.

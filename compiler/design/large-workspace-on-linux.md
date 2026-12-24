# A large workspace on Linux

State on 23 December 2026, on the branch `lead/v1-linux`, which starts at 77079f5dc6. The workspace is a private game server: a shared
library of 195,000 lines, about 20 crates on Bevy 0.20 above it, and test crates of their own. No name or source of it stands here.

## What works

`blaze check` of the server finishes: 219,958 of 219,958 bodies, exit 0, and no error that rustc does not report. `blaze check --tests` also finishes
the shared library, the crate that starts the server and two of the test crates that were tried. The base commit stopped much earlier, first at build scripts that ended with status 67.

| Change | Why it was needed |
|---|---|
| `BLAZE_SANDBOX=container` | Docker's seccomp profile refuses `pidfd_getfd`, and Incus refuses `SECCOMP_FILTER_FLAG_NEW_LISTENER`. Every build script and macro then ended with status 67. With this variable Blaze runs them without its own sandbox, so only use it where a container is the sandbox. |
| `nm` reads ELF objects | jemalloc's build script calls `nm`. |
| Goal limit 1<<17, loans limit 1<<13 | `#[derive(SystemParam)]` on a struct of fifty queries asks more than ten thousand goals. Running out of goals is now "not checked" and no longer E0275. |
| Borrow check of suspended futures, opaque futures and auto traits | `tokio::spawn` of the server's futures. |
| Edition 2021 rules for the tail of an async body | Temporaries were dropped too late. |
| A workspace directory is a source root | A member whose `path` is `../../src/lib.rs`. |
| `check --tests` | Checks the code under `#[cfg(test)]` without running it. |
| Closure captures of `let _ = *x` and of a match guard's fake borrow | Both stopped with GapCapturePath. |
| A duplicate name is reported at its second definition | It was reported at the first line of the crate. |
| Edits beside macros that remember calls | Bevy's derives keep a manifest in a static, and one such call made every edit read the whole package again. Now only an edit of a body that holds such a call does. |

`BLAZE_WHY=1` prints unproven debts and, for an edit that was not spliced, the line of the rule that refused it.

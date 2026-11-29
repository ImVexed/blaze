set -u
ENG=$1
export BLAZE_HOME=/tmp/bh BLAZE_CACHE=/tmp/bs BLAZE_IDLE_SECS=0 BLAZE_SPARE=0 BLAZE_MEMORY_MAX=8G BLAZE_SANDBOX=off RUSTUP_HOME=/cache/rustup CARGO_HOME=/cache/cargo
unset RUSTC_WRAPPER CARGO_TARGET_DIR
mkdir -p -m700 $BLAZE_HOME; cd /tmp && cargo new -q --lib sm && cd sm
cat >> src/lib.rs <<'R'
pub fn twice(x: u32) -> u32 { x * 2 }
#[test] fn t() { assert_eq!(twice(2), 4); }
#[test] fn f() { assert_eq!(twice(2), 5); }
R
(cd $BLAZE_HOME && setsid $ENG/blaze-engine daemon >> /tmp/d.log 2>&1 &)
for _ in $(seq 500); do [[ -S $BLAZE_HOME/daemon.sock ]] && break; sleep 0.02; done
time $ENG/blaze-engine cargo test --no-run 2>&1 | tail -5
time $ENG/blaze-engine cargo test 2>&1 | tail -12
sed -i 's/x \* 2/x + x/' src/lib.rs
time $ENG/blaze-engine cargo test 2>&1 | tail -6
time $ENG/blaze-engine cargo check 2>&1 | tail -3
$ENG/blaze-engine cargo status 2>&1 | tail -5
tail -5 /tmp/d.log

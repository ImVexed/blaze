#!/usr/bin/env bash
# Blaze v1 against cargo + kache on the V1 server crate, both arms in one job on one node at the same time, each
# pinned to half of the CPUs it may use (interleaved), on its own copy of the same source snapshot.
# Args: ENGINE_DIR PHASES (test,check) FILTERS (comma list of lib test filters; "ALL" for the whole lib suite)
set -u
ENG=$1; PHASES=${2:-test,check}; FILTERS=${3:-party}
SRC=/work/src
T=/work/v1trial
LOG=$T/logs
rm -rf "$T"; mkdir -p "$LOG"
cp -a "$SRC" "$T/blaze-src"
mapfile -t cpus < <(taskset -pc $$ | sed 's/.*: //' | tr ',' '\n' | while IFS=- read a b; do seq "$a" "${b:-$a}"; done)
even=(); odd=(); for i in "${!cpus[@]}"; do if (( i % 2 == 0 )); then even+=("${cpus[$i]}"); else odd+=("${cpus[$i]}"); fi; done
half=${FLEET_CPUS:-16}; half=$(( half / 2 )); (( half < 1 )) && half=1
CARGO_CPUS=$(IFS=,; echo "${even[*]:0:$half}"); BLAZE_CPUS=$(IFS=,; echo "${odd[*]:0:$half}")
echo "NODE $(hostname) nproc=$(nproc) half=$half cargo_cpus=$CARGO_CPUS blaze_cpus=$BLAZE_CPUS RUSTC_WRAPPER=${RUSTC_WRAPPER:-unset}"
echo "ENGINE $(sha256sum "$ENG/blaze-engine" | cut -c1-16) toolchain=$(cat "$ENG/TOOLCHAIN")"
edit() { # $1 dir, $2 body|sig|body2|sig2
    local d=$1
    case $2 in
    body)  sed -i 's/validated Normal admission policy")/validated Normal admission policy!")/' "$d/server/src/party.rs" ;;
    body2) sed -i 's/validated Normal admission policy!")/validated Normal admission policy!!")/' "$d/server/src/party.rs" ;;
    sig)   sed -i 's/pub fn map_party_member_limit() -> usize/pub fn map_party_member_limit(_unused: u8) -> usize/' "$d/server/src/party.rs"
           grep -rl 'map_party_member_limit()' "$d/server/src" | xargs sed -i 's/map_party_member_limit()/map_party_member_limit(0)/g' ;;
    sig2)  sed -i 's/map_party_member_limit(_unused: u8)/map_party_member_limit(_unused: u16)/' "$d/server/src/party.rs" ;;
    esac
    echo "EDIT $2 sites=$(grep -rn 'map_party_member_limit(' "$d/server/src" | wc -l) bang=$(grep -c 'policy!' "$d/server/src/party.rs")"
}
peak_blaze() { # largest VmHWM and summed VmRSS over this job's blaze processes
    local hwm=0 rss=0
    for p in $(pgrep -f "$ENG/blaze-engine" 2>/dev/null); do
        h=$(awk '/VmHWM/{print $2}' /proc/$p/status 2>/dev/null); r=$(awk '/VmRSS/{print $2}' /proc/$p/status 2>/dev/null)
        (( ${h:-0} > hwm )) && hwm=${h:-0}; rss=$(( rss + ${r:-0} ))
    done
    echo "blaze_hwm_max=$((hwm/1024))MB blaze_rss_sum=$((rss/1024))MB"
}
step() { # arm label cmd...
    local arm=$1 label=$2; shift 2
    local l="$LOG/$arm-$label.log" t0 t1 rc
    t0=$(date +%s.%N)
    /usr/bin/time -f "%e %M" -o "$l.time" "$@" > "$l" 2>&1; rc=$?
    t1=$(date +%s.%N)
    local extra=""; [[ $arm == blaze ]] && extra=$(peak_blaze)
    printf 'STEP %-6s %-16s exit=%s wall=%.1fs client_rss=%sMB load=%s %s\n' "$arm" "$label" "$rc" \
        "$(awk -v a="$t0" -v b="$t1" 'BEGIN{print b-a}')" "$(( $(tail -1 "$l.time" | cut -d' ' -f2) / 1024 ))" "$(cut -d' ' -f1 /proc/loadavg)" "$extra"
    grep -E '^(error|warning: unused)|Finished|Executable|could not compile|cannot|unsupported' "$l" | head -6 | sed "s/^/  $arm $label| /"
    return $rc
}
start_daemon() {
    rm -rf "$BLAZE_HOME" "$BLAZE_CACHE"; mkdir -p -m 700 "$BLAZE_HOME"; mkdir -p "$BLAZE_CACHE"
    (cd "$BLAZE_HOME" && setsid taskset -c "$BLAZE_CPUS" "$ENG/blaze-engine" daemon >> "$LOG/blaze-daemon.log" 2>&1 &)
    for _ in $(seq 500); do [[ -S $BLAZE_HOME/daemon.sock ]] && return 0; sleep 0.02; done
    echo "DAEMON did not start"; tail -20 "$LOG/blaze-daemon.log"; return 1
}
stop_daemon() {
    "$ENG/blaze-engine" cargo status > "$LOG/blaze-status-$1.log" 2>&1 || true
    for p in $(pgrep -f "$ENG/blaze-engine"); do kill "$p" 2>/dev/null; done; sleep 1
    for p in $(pgrep -f "$ENG/blaze-engine"); do kill -9 "$p" 2>/dev/null; done
    for w in "$BLAZE_HOME"/workers/*/log*; do [[ -f $w ]] && cp "$w" "$LOG/worker-$1-$(basename "$(dirname "$w")")-$(basename "$w").log"; done
    cp "$LOG/blaze-daemon.log" "$LOG/blaze-daemon-$1.log" 2>/dev/null; : > "$LOG/blaze-daemon.log"
}
testbin() { # arm log -> path of the lib test executable
    local p; p=$(grep -oE 'Executable unittests src/lib.rs \(([^)]*)\)' "$2" | tail -1 | sed 's/.*(//; s/)//')
    [[ -n $p && $p != /* ]] && p="$3/$p"
    [[ -z $p ]] && p=$(ls -t "$4"/fastdev/deps/tower_defense_server-* 2>/dev/null | grep -v '\.d$' | head -1)
    echo "$p"
}
runtests() { # arm exe dir
    local arm=$1 exe=$2 dir=$3
    "$exe" --list --format terse 2>/dev/null | grep ': test$' | sort > "$LOG/$arm-list.txt"
    echo "LIST $arm $(wc -l < "$LOG/$arm-list.txt") tests"
    IFS=, read -ra fs <<< "$FILTERS"
    for f in "${fs[@]}"; do
        local args=(); [[ $f != ALL ]] && args=("$f")
        (cd "$dir/server" && exec 8> "$T/run.lock" && flock 8 &&   # one arm's tests at a time: no shared ports or files
            step "$arm" "run-$f" timeout 1800 taskset -c "$CPUS" "$exe" "${args[@]}" --test-threads "$half")
        grep -E '^test .* \.\.\. ' "$LOG/$arm-run-$f.log" | sed 's/^test //' | sort > "$LOG/$arm-res-$f.txt"
        grep -E '^test result' "$LOG/$arm-run-$f.log" | sed "s/^/  $arm run-$f| /"
    done
}
cargo_arm() {  # needs --env FLEET_INCREMENTAL=on: a fresh workspace otherwise drops kache incremental (D-056)
    CPUS=$CARGO_CPUS; export CARGO_BUILD_JOBS=$half CARGO_TARGET_DIR=$T/cargo-target CARGO_BUILD_BUILD_DIR=$T/cargo-target/build
    cd "$SRC"
    local tc=(taskset -c "$CPUS" cargo test --profile fastdev --locked -p tower_defense_server --lib --no-run)
    local cc=(taskset -c "$CPUS" cargo check --locked -p tower_defense_server --lib)
    if [[ $PHASES == *test* ]]; then
        rm -rf "$CARGO_TARGET_DIR"
        step cargo test-cold "${tc[@]}"; step cargo test-unchanged "${tc[@]}"
        edit "$SRC" body; step cargo test-body "${tc[@]}"
        edit "$SRC" sig; step cargo test-sig "${tc[@]}"
        exe=$(testbin cargo "$LOG/cargo-test-sig.log" "$SRC" "$CARGO_TARGET_DIR"); echo "EXE cargo $exe"
        runtests cargo "$exe" "$SRC"
    fi
    if [[ $PHASES == *check* ]]; then
        rm -rf "$CARGO_TARGET_DIR"
        step cargo check-cold "${cc[@]}"; step cargo check-unchanged "${cc[@]}"
        edit "$SRC" body2; step cargo check-body "${cc[@]}"
        edit "$SRC" sig2; step cargo check-sig "${cc[@]}"
    fi
    kache stats --last-build > "$LOG/kache-last.txt" 2>&1 || true
}
blaze_arm() {
    CPUS=$BLAZE_CPUS
    unset RUSTC_WRAPPER CARGO_TARGET_DIR CARGO_BUILD_JOBS
    export BLAZE_HOME=$T/blaze-home BLAZE_CACHE=$T/blaze-store BLAZE_IDLE_SECS=0 BLAZE_SPARE=0 BLAZE_MEMORY_MAX=${BLAZE_MEM:-48G} \
        BLAZE_SANDBOX=off BLAZE_BORROWCK=polonius BLAZE_BORROWCK_REFUSE=1 RUSTUP_HOME=/cache/rustup CARGO_HOME=/cache/cargo
    local B=$T/blaze-src
    cd "$B"
    local tc=(taskset -c "$CPUS" "$ENG/blaze-engine" cargo test --profile fastdev --locked -p tower_defense_server --lib --no-run)
    local cc=(taskset -c "$CPUS" "$ENG/blaze-engine" cargo check --locked -p tower_defense_server --lib)
    if [[ $PHASES == *test* ]]; then
        rm -rf "$B/target"; start_daemon || return 1
        step blaze test-cold "${tc[@]}"; step blaze test-unchanged "${tc[@]}"
        edit "$B" body; step blaze test-body "${tc[@]}"
        edit "$B" sig; step blaze test-sig "${tc[@]}"
        exe=$(testbin blaze "$LOG/blaze-test-sig.log" "$B" "$B/target"); echo "EXE blaze $exe"
        [[ -x $exe ]] && runtests blaze "$exe" "$B"
        stop_daemon test
    fi
    if [[ $PHASES == *check* ]]; then
        rm -rf "$B/target"; start_daemon || return 1
        step blaze check-cold "${cc[@]}"; step blaze check-unchanged "${cc[@]}"
        edit "$B" body2; step blaze check-body "${cc[@]}"
        edit "$B" sig2; step blaze check-sig "${cc[@]}"
        stop_daemon check
    fi
}
cargo_arm > "$LOG/cargo-arm.out" 2>&1 &
blaze_arm > "$LOG/blaze-arm.out" 2>&1 &
wait
cat "$LOG/cargo-arm.out" "$LOG/blaze-arm.out"
for f in "$LOG"/cargo-res-*.txt; do
    b=${f/cargo-res/blaze-res}; [[ -f $b ]] || continue
    echo "COMPARE $(basename "$f"): cargo $(wc -l < "$f") blaze $(wc -l < "$b") differing $(diff "$f" "$b" | grep -c '^[<>]')"
    diff "$f" "$b" | head -20
done
[[ -f $LOG/blaze-list.txt ]] && echo "LISTDIFF $(diff "$LOG/cargo-list.txt" "$LOG/blaze-list.txt" | grep -c '^[<>]')"
for w in "$LOG"/blaze-daemon-*.log "$LOG"/worker-*.log; do [[ -f $w ]] && { echo "LOGTAIL $(basename "$w")"; tail -25 "$w" | cut -c1-300; }; done
tar -C "$T" -czf /work/src/.v1trial-logs.tgz logs

#!/usr/bin/env bash
# Build the Blaze v1 portable bundle (fleet towerdefense.md recipe) and pack it at /work/.v1trial/out/bundle.tar.
set -euo pipefail
unset RUSTC_WRAPPER
cd "$(dirname "$0")/.."; echo "PWD=$PWD CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-unset}"
tc=$(cat harness/toolchain)
echo "RUSTUP_HOME=${RUSTUP_HOME:-unset} CARGO_HOME=${CARGO_HOME:-unset} toolchain=$tc rev=$(git rev-parse HEAD 2>/dev/null || echo nogit)"
rustup toolchain install "$tc" --profile minimal --component rust-src --no-self-update
start=$(date +%s)
/usr/bin/time -v cargo +"$tc" build --release --locked -p blaze-engine --bin blaze-engine --bin blaze 2>&1 | tail -40
echo "BUILD_SECONDS $(( $(date +%s) - start ))"
tdir=$(rustc +"$tc" --print sysroot)
name=$(basename "$tdir")
out=$PWD/.v1trial/out
rm -rf "$out"; mkdir -p "$out/bundle/share/blaze" "$out/bundle/toolchains"
tgt=${CARGO_TARGET_DIR:-target}; cp "$tgt"/release/blaze-engine "$tgt"/release/blaze "$out/bundle/"
git archive --format=tar HEAD library | tar -x -C "$out/bundle/share/blaze/" 2>/dev/null || cp -a library "$out/bundle/share/blaze/library"
cp -a "$tdir" "$out/bundle/toolchains/$name"
printf '%s\n' "$name" > "$out/bundle/TOOLCHAIN"
sha256sum "$out/bundle/blaze-engine"
du -sh "$out/bundle" "$out/bundle/toolchains/$name"
tar -C "$out" -cf "$out/bundle.tar" bundle
rm -rf "$out/bundle"
ls -la "$out"

#!/bin/sh
# Standalone scheduler linked to an unmodified, pinned Nanoda library.
set -eu
here=$(cd "$(dirname "$0")" && pwd -P)
work="$here/../../.scratch/nanoda"
mkdir -p "$work"
export TMPDIR="$work"
src="$work/nanoda-0.4.33"
rev=7aa17cf6d5aca6a298db935f5a317076db2d1e25
if [ ! -d "$src" ]; then
  git clone --no-checkout https://github.com/ammkrn/nanoda_lib.git "$src"
  git -C "$src" checkout --detach "$rev"
fi
test "$(git -C "$src" rev-parse HEAD)" = "$rev"
test -z "$(git -C "$src" status --porcelain)"
lib="$src/target/release"
rustc --version
cargo build --locked --release --jobs 2 --lib --bin nanoda_bin \
  --manifest-path "$src/Cargo.toml" --target-dir "$src/target"
rustc --edition=2021 -C opt-level=3 -C overflow-checks=yes -C lto=yes -C panic=abort \
  -L "dependency=$lib/deps" --extern "nanoda_lib=$lib/libnanoda_lib.rlib" \
  -o "$work/nanoda-check.tmp" "$here/nanoda_check.rs"
mv "$work/nanoda-check.tmp" "$work/nanoda-check"
shasum -a 256 "$work/nanoda-check" "$lib/nanoda_bin" "$src/Cargo.lock"

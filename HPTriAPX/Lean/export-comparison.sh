#!/bin/sh
# Produce the two inputs for Lean 4.36.0's --*-from-export mode.
# Keep the built-in targets in sync with Lake/CLI/Check.lean (compareIt).
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2 LEAN_ABORT_ON_PANIC=1
out=.lake/comparison
mkdir -p "$out"
lake build HPChallenge HPSolution
for mod in HPChallenge HPSolution; do
  lake env leanexport "$mod" -- \
    Quot Quot.mk Quot.lift Quot.ind HPClaim.apx HPClaim.gap propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat \
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam \
    > "$out/$mod.partial"
  test -s "$out/$mod.partial"
  mv "$out/$mod.partial" "$out/$mod.ndjson"
  wc -lc "$out/$mod.ndjson"
  shasum -a 256 "$out/$mod.ndjson"
done

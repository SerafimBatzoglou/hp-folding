#!/bin/sh
# Negative controls. These change disposable challenge copies only.
# Pass "prepare" on the build host, then "check" on a Linux host with
# both original exports, four alternate exports and comparator.json.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2 LEAN_ABORT_ON_PANIC=1
out="$PWD/.lake/comparison"
prepare() {
  test -s "$out/HPSolution.ndjson" && test -s "$out/HPChallenge.ndjson" || {
    echo "Run sh export-comparison.sh first" >&2
    exit 2
  }
  dir=$(mktemp -d "$out/control.XXXXXXXX")
  trap 'rm -rf "$dir"' EXIT
  cp HPChallenge.lean "$dir/"
  paths=$(lake env printenv LEAN_PATH)
  prefix=$(lean --print-prefix)
  for testName in contacts legal reduces fixedGap; do
    case $testName in
      contacts) sed 's/ij.1.val + 1 < ij.2.val/ij.1.val < ij.2.val/' HPStatement.lean ;;
      legal) sed 's/Function.Injective p ∧/True ∧/' HPStatement.lean ;;
      reduces) sed 's/if P.maximize then (P.objective/if !P.maximize then (P.objective/' HPStatement.lean ;;
      fixedGap) sed 's/2\*u + blocks w/3*u + blocks w/' HPStatement.lean ;;
    esac > "$dir/HPStatement.lean"
    if cmp -s HPStatement.lean "$dir/HPStatement.lean"; then exit 2; fi
    (
      cd "$dir"
      export LEAN_PATH="$dir:$paths" PATH="$prefix/bin:$PATH"
      lean -DautoImplicit=false -o HPStatement.olean HPStatement.lean
      lean -o HPChallenge.olean HPChallenge.lean
      leanexport HPChallenge -- Quot Quot.mk Quot.lift Quot.ind HPClaim.apx HPClaim.gap \
        propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div \
        Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
        String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam \
        semiOutParam outParam > "$out/$testName.ndjson"
    )
  done
}

reject() {
  rc=0
  msg=$(lake comparator --challenge-from-export "$out/$1.ndjson" \
    --solution-from-export "$out/$2.ndjson" 2>&1) || rc=$?
  printf '%s\n' "$msg"
  [ "$rc" -eq 1 ] && printf '%s\n' "$msg" | grep -Fq "$3" || {
    echo "Unexpected outcome on $1 vs $2" >&2
    exit 1
  }
}

check() {
  reject HPChallenge HPChallenge "Illegal axiom detected: 'sorryAx'"
  reject contacts HPSolution "Const does not match between challenge and target 'HPClaim.contacts'"
  reject legal HPSolution "Const does not match between challenge and target 'HPClaim.legal'"
  reject reduces HPSolution "Const does not match between challenge and target 'HPClaim.Problem.reduces'"
  reject fixedGap HPSolution "Const does not match between challenge and target 'HPClaim.fixedGap'"
  echo "All five negative controls rejected as expected."
}

case "${1:-both}" in
  prepare) prepare ;;
  check) check ;;
  both) prepare; check ;;
  *) echo "Usage: sh compare-controls.sh [prepare|check]" >&2; exit 2 ;;
esac

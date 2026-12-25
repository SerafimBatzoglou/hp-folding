#!/bin/sh
# Apply exactly one proof-only change to the pinned Lake dependency.
# Refuse unknown files and revisions. No project theorem statement changes.
set -eu
cd "$(dirname "$0")"
dep=.lake/packages/cubic_hp
file=HPAPX/Lean/CubicHP/StackExpanderPort.lean
rev=42f60441904eb694d8ff1333297d51cdd4f435d7
src=1585869bcbab1d153b6faa19976c4b8ace77bca0
dst=75a39079d51f14b2cbf55b729110894895479c8e
if [ ! -f "$dep/$file" ]; then lake resolve-deps; fi
[ "$(git -C "$dep" rev-parse HEAD)" = "$rev" ] || {
  echo 'Unexpected cubic_hp revision' >&2
  exit 1
}
hash=$(git hash-object "$dep/$file")
case "${1:-apply}" in
  apply) from=$src; to=$dst; set -- ;;
  restore) from=$dst; to=$src; set -- --reverse ;;
  *) echo 'Usage: sh prepare-comparison.sh [apply|restore]' >&2; exit 2 ;;
esac
if [ "$hash" = "$from" ]; then
  git -C "$dep" apply --unidiff-zero "$@" "$PWD/expander-proof.patch"
elif [ "$hash" != "$to" ]; then
  echo "Refusing to modify unexpected contents of $file" >&2
  exit 1
fi
test "$(git hash-object "$dep/$file")" = "$to"
echo "$to  $dep/$file"

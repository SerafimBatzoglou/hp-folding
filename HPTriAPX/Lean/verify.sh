#!/bin/sh
# Standard checks by default. Pass --fresh for the additional kernel replay.
set -eu
cd "$(dirname "$0")"
case "$*" in
  ""|--fresh) ;;
  *) echo "Usage: sh verify.sh [--fresh]" >&2; exit 2 ;;
esac

LEAN_NUM_THREADS=2 lake build
export LEAN_NUM_THREADS=1
lake env lean -M4200 -DautoImplicit=false -DwarningAsError=true Sanity.lean
lake env lean -M4200 -DautoImplicit=false -DwarningAsError=true Closure.lean
log=.lake/triangular-audit.log
if ! lake env lean -M4200 -DautoImplicit=false -DwarningAsError=true Audit.lean >"$log" 2>&1; then
  cat "$log" >&2
  exit 1
fi
grep -E "^Checked |^'TriAPX.hardness'|^TriAPX.hardness :" "$log"
echo "Full declaration audit saved in $log"
if [ "${1:-}" = --fresh ]; then
  echo "Replaying TriAPX and imports in a fresh kernel environment"
  lake env leanchecker --fresh TriAPX
  echo "Fresh replay passed"
fi

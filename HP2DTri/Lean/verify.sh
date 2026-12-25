#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
./check-b.sh 71
lake build
lake env lean -DwarningAsError=true Sanity.lean
lake env lean -DwarningAsError=true Audit.lean

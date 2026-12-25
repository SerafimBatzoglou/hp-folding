#!/bin/sh
# Run the finite proof through a chosen number of gaps. The theorem uses 71.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export PYTHONDONTWRITEBYTECODE=1
last=${1:-71}
case "$last" in
    [1-9]|[1-6][0-9]|70|71) ;;
    *) echo "Expected a gap count from 1 to 71" >&2; exit 2 ;;
esac
python3 -B prepare.py

# Ask Lake to validate the entire dependency closure in one invocation
# when warm. If anything needs building, use the staged schedule below.
if lake --no-build build "Ratio.Generated.Chain$last" >/dev/null 2>&1; then
    echo "Lake confirmed current coverage through $last gaps"
    exit 0
fi

# Avoid starting all independent prefix replays simultaneously. The
# transfer checks have two dependency chains and the dictionary has one.
lake build "Ratio.Generated.Proof$((last - 1))" "Ratio.Generated.Proof$last"
lake build Ratio.Generated.PrefixProof
n=1
while [ "$n" -le "$last" ] && [ "$n" -le 34 ]; do
    lake build "Ratio.Generated.Chain$n"
    n=$((n + 1))
done
if [ "$last" -gt 34 ]; then
    lake build "Ratio.Generated.Chain$last"
fi

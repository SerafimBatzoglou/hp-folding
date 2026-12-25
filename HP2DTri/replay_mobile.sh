#!/bin/sh
# Run the proof and additional checks serially. See THEOREM.md.
set -eu
cd "$(dirname "$0")"
mkdir -p .scratch
CXX=${CXX:-c++}
for name in mobile_solver mobile_cover mobile_rate mobile_audit
do
    "$CXX" -std=c++20 -O3 -Wall -Wextra "$name.cpp" -o ".scratch/$name"
done
python3 -B layouts.py > .scratch/mobile-catalog
.scratch/mobile_cover .scratch/mobile-catalog .scratch/mobile-leaves
.scratch/mobile_rate
.scratch/mobile_audit
python3 -B mobile_leaves.py .scratch/mobile-leaves
python3 -B mobile_check.py
echo "Completed the two-thirds replay"

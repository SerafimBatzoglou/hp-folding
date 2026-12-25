#!/bin/sh
# Reproduce the square-lattice proof, from the SquareFold directory.
# Use an unmodified checkout. Use a fresh .scratch if the sources change.
set -eu
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; assert sys.version_info >= (3,10); sys.exit(0 if __debug__ else 1)'
mkdir -p .scratch
compile_direct() {
    clang++ -O3 -std=c++17 "$1.cpp" -o ".scratch/$1"
}
compile_checked() {
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$1.cpp" -o ".scratch/$1"
}
case "${1:-all}" in
    all)
        for task in examples drawings small tokens counts 25 26
        do
            sh "$0" "$task"
        done
        ;;
    examples)
        compile_direct exact
        for n in $(seq 1 15)
        do
            .scratch/exact "$n" > ".scratch/table$n"
        done
        python3 audit_direct.py
        ;;
    drawings)
        for family in bilateral swing unit_switch long_entry restore coupled_marks \
                      switch_ends flag_pairs matched_edges outer_cap prior_double \
                      inner_turn inserts marked_inserts
        do
            echo "Drawing checks for $family"
            python3 "check_$family.py"
            python3 "replay_$family.py"
        done
        python3 - <<'PYTHON'
import check_short_runs as a
import replay_short_runs as b

for q in range(12):
    lower = a.table(q,both=True)[0][-1][0]
    b.ledger.collect(q,both=True,inspect=b.refine)
    assert lower == min(b.ledger.profiles[q].values())
    assert lower >= 4*q-11 and (lower == 4*q-11) == (q in (5,6,7))
    print("directed marks and minimum",q,lower)
a.runs()
b.local()
print("extremal profiles", sorted(b.extremal.items()))
PYTHON
        ;;
    small)
        clang++ -O3 -std=c++17 check_universal.cpp -o .scratch/univ
        .scratch/univ 3 16 trace >.scratch/univ.out 2>.scratch/univ.leaves
        python3 check_universal.py
        clang++ -O3 -std=c++17 check_prefix.cpp -o .scratch/prefix
        compile_direct replay_prefix
        .scratch/prefix 17 21 trace >.scratch/prefix17.out 2>.scratch/prefix17.leaves
        for m in 22 23 24
        do
            .scratch/prefix "$m" "$m" trace >".scratch/prefix$m.out" 2>".scratch/prefix$m.leaves"
        done
        python3 audit_prefix.py
        python3 -c 'from audit_prefix import verify_files, Random; verify_files((24,), [24], Random(24103))'
        compile_checked probe_rays
        clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_prefix.cpp -o .scratch/replay_rays
        python3 audit_rays.py
        ;;
    tokens)
        for src in center_circles replay_center_circles blocked_centers replay_blocked_centers
        do
            compile_checked "$src"
        done
        .scratch/center_circles >.scratch/centers.words 2>.scratch/centers.log
        python3 check_center_circles.py
        .scratch/replay_center_circles
        .scratch/center_circles --blocked >.scratch/blocked.words
        .scratch/blocked_centers <.scratch/blocked.words
        .scratch/replay_blocked_centers
        for group in twelve sixteen
        do
            .scratch/center_circles "--$group" >".scratch/$group.words"
            .scratch/blocked_centers "--$group" <".scratch/$group.words"
            .scratch/replay_blocked_centers "--$group"
        done
        compile_direct gap_circles
        compile_direct replay_gaps
        for y in 19 20 21
        do
            x=$((64-2*y))
            .scratch/gap_circles "$x" "$y" 1 13 >".scratch/o${x}_${y}out"
            .scratch/blocked_centers --gaps "$y" <".scratch/o${x}_${y}out"
            .scratch/replay_gaps "$y" 1 13 >".scratch/rep${y}out"
            .scratch/replay_blocked_centers --gaps "$y" <".scratch/rep${y}out"
        done
        python3 audit_gaps.py
        python3 audit_mixed_gaps.py
        ;;
    counts)
        compile_checked coarse_units
        compile_checked coarse_edges
        compile_direct lift_units
        compile_direct lift_edges
        python3 check_direct.py
        python3 replay_direct.py
        python3 audit_direct_ties.py
        ;;
    25|26)
        if [ "$1" = 25 ]; then
            clang++ -O3 -std=c++17 prefix_shard.cpp -o .scratch/shard109
            clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay109
            rays=
        else
            clang++ -O3 -std=c++17 -DUSE_SPLIT_PREFIX -DUSE_RAY_HALVES prefix_shard.cpp -o .scratch/shard138
            clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay138
            rays=--rays
        fi
        # Each invocation visits disjoint residue classes. The default is serial.
        jobs=${JOBS:-1}
        [ "$jobs" -ge 1 ] && [ "$jobs" -le 64 ] || exit 2
        pids=
        for i in $(seq 0 $((jobs-1)))
        do
            python3 prefix_shards.py "$1" $rays --start "$i" --step "$jobs" &
            pids="$pids $!"
        done
        failed=0
        for pid in $pids; do wait "$pid" || failed=1; done
        [ "$failed" = 0 ] || exit 1
        python3 prefix_shards.py "$1" $rays --finish --jobs "$jobs" --manifest ".scratch/manifest$1.txt"
        if [ -e "proof/manifest$1.txt" ]; then
            cmp "proof/manifest$1.txt" ".scratch/manifest$1.txt"
        fi
        ;;
    *)
        echo 'Choose all, examples, drawings, small, tokens, counts, 25 or 26.' >&2
        exit 2
        ;;
esac

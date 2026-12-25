# Historical reproduction commands

See [the paper](paper/square-hp.pdf) and [the verification guide](proof/README.md)
for the 69/200 theorem. The following scripts reproduce earlier checkpoints.
The earlier notes refer to a separate two-arm construction in HPSquare/ZIP.md.
This background reference is outside the proof of the main theorem.

## Reproduction

Run these commands from SquareFold. Python uses only the standard
library. The optima tables are for testing and are never used to fold.

```sh
mkdir -p .scratch
# S144. Use the corrected builds and full tests in SOLID_CAPS.md.
python3 audit_terminal_marks.py
# S143. Build both S138 sanitizer probes as in RELEASE.md.
python3 audit_release.py
# S142. See FOURTEEN.md for the eleven-pair tables and audit.

# S141. Use the S140 builds.
python3 check_ends_58.py
python3 replay_ends_58.py
python3 audit_ends_58.py

# S140. See EXCEPT.md for the builds of the four required helpers.
python3 check_except_counts.py
python3 replay_except_counts.py
python3 audit_except.py

# S139. The mixed gap comparisons, with the S137 helpers.
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_mixed_gaps.py
python3 replay_mixed_gaps.py
python3 audit_mixed_gaps.py
# S138. See RAY_PREFIX.md for the separate builds and resumable commands.

# S137. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_budget_counts.py
python3 replay_budget_counts.py
python3 audit_budget.py

# S136. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_reach_counts.py
python3 replay_reach_counts.py
python3 audit_reach.py

# S135. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in gap_circles replay_gaps lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in blocked_centers replay_blocked_centers coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for y in 19 20 21
do
    x=$((64-2*y))
    .scratch/gap_circles "$x" "$y" 1 13 >".scratch/o${x}_${y}out" || exit 1
    .scratch/blocked_centers --gaps "$y" <".scratch/o${x}_${y}out" || exit 1
    .scratch/replay_gaps "$y" 1 13 >".scratch/rep${y}out" || exit 1
    .scratch/replay_blocked_centers --gaps "$y" <".scratch/rep${y}out" || exit 1
done
python3 check_gap_counts.py
python3 replay_gap_counts.py
python3 audit_gaps.py
# S134 and S133. Shared executables for the two comparisons.
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_ring_counts.py
python3 replay_ring_counts.py
python3 audit_ring.py
# S133. See EXTENDED.md for the 47 earlier requests.
python3 check_extended_counts.py
python3 replay_extended_counts.py
python3 audit_extended.py
# S132. See RETAIN.md for retention, the 16-unit table and the count comparison.
for src in center_circles blocked_centers replay_blocked_centers coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
.scratch/center_circles --sixteen >.scratch/sixteen.words
.scratch/blocked_centers --sixteen <.scratch/sixteen.words
.scratch/replay_blocked_centers --sixteen
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_retain_counts.py
python3 replay_retain_counts.py
python3 audit_retain.py
# S131. See TWELVE.md for the 12-pair table and endpoint condition.
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined center_circles.cpp -o .scratch/centers131
.scratch/centers131 --twelve >.scratch/twelve.words 2>.scratch/twelve.log
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined blocked_centers.cpp -o .scratch/blocks131
.scratch/blocks131 --twelve <.scratch/twelve.words
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_blocked_centers.cpp -o .scratch/rblocks131
.scratch/rblocks131 --twelve
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_twelve_counts.py
python3 replay_twelve_counts.py
python3 audit_twelve.py
# S130. See BLOCKED_CENTERS.md for the two verifications.
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined center_circles.cpp -o .scratch/centers130
.scratch/centers130 --blocked >.scratch/blocked.words 2>.scratch/blocked.log
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined blocked_centers.cpp -o .scratch/blocked
.scratch/blocked <.scratch/blocked.words
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_blocked_centers.cpp -o .scratch/rblocked
.scratch/rblocked
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_blocked_counts.py
python3 replay_blocked_counts.py
python3 audit_blocked.py
# S129. Use the S128 circle lemma and the two profile generators.
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_slack_counts.py
python3 replay_slack_counts.py
python3 audit_slack.py
# S128. See CENTER_CIRCLES.md for both finite comparisons.
mkdir -p .scratch
clang++ -O3 -std=c++17 center_circles.cpp -o .scratch/centers
.scratch/centers > .scratch/centers.words 2> .scratch/centers.log
python3 check_center_circles.py
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_center_circles.cpp -o .scratch/rcenters_checked
.scratch/rcenters_checked
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_center_counts.py
python3 replay_center_counts.py
python3 audit_center_circles.py
# S127. See LIFT.md for the comparison and check coverage.
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_lift.py
python3 replay_lift.py
python3 audit_lift.py
# S126. See JUNCTION_BONUS.md for the algebra and checks.
python3 check_junction_bonus.py
python3 replay_junction_bonus.py
python3 audit_junction_bonus.py
# See SOLID_CAPS.md for the S125 proof and finite checks.
mkdir -p .scratch
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined check_solid_caps.cpp -o .scratch/solid
.scratch/solid
python3 replay_solid_caps.py
python3 audit_solid_caps.py
# See GAP_PRODUCT.md for the S124 bounds and predecessor checks.
python3 check_gap_product.py
python3 audit_gap_product.py
# See PAIRED_NEIGHBORS.md for the analytic S123 proof.
python3 check_paired_neighbors.py
python3 audit_paired_neighbors.py
# See SPARE_PARTNERS.md for S122, including the local repair.
python3 check_spare_partners.py
python3 audit_spare_partners.py
python3 check_spare_join.py
# See MIXED_PARTNERS.md for S121 and the skip obstruction.
python3 check_mixed_partners.py
python3 replay_mixed_partners.py
python3 audit_mixed_partners.py
# See DENSE_PARTNERS.md for S120, including the one-omission example.
python3 check_dense_partners.py
python3 replay_dense_partners.py
python3 audit_dense_partners.py
# See CLUSTER_PAIRS.md for the S119 matching and drawing proof.
python3 check_cluster_pairs.py
python3 replay_cluster_pairs.py
python3 audit_cluster_pairs.py
# See RUN_COVERS.md for the S118 certificates, counts and drawings.
# See PREFIX_SHARDS.md for the full S110 search and replay.
python3 check_spaced_gap.py
python3 replay_spaced_gap.py
python3 check_spaced_counts.py
python3 audit_spaced_gap.py
python3 check_rounding.py
python3 replay_rounding.py
python3 audit_rounding.py
python3 check_three_gap.py
python3 replay_three_gap.py
python3 audit_three_gap.py
python3 audit_inserts.py
python3 check_slots.py
python3 replay_slots.py
python3 audit_slots.py
python3 check_blocks.py
python3 replay_blocks.py
python3 audit_blocks.py
python3 check_concentration.py
python3 replay_concentration.py
python3 audit_concentration.py
python3 motifs.py
python3 check_tiles.py
python3 check_sparse.py
clang++ -O3 -std=c++17 half.cpp -o .scratch/half
.scratch/half
python3 check_dimers.py
python3 check_detour.py
python3 check_rails.py
python3 check_stagger.py
python3 check_ledger.py
python3 check_offset.py
python3 check_rotation.py
python3 check_capacity.py
clang++ -std=c++17 -O3 -fsanitize=undefined check_capacity.cpp -o .scratch/capcheck
.scratch/capcheck
clang++ -O3 -std=c++17 round.cpp -o .scratch/roundrun
.scratch/roundrun 26 16 7 2
.scratch/roundrun 27 19 7 3
clang++ -O3 -std=c++17 replay_round.cpp -o .scratch/replay
.scratch/replay
python3 check_round.py
python3 check_reflect.py
clang++ -O3 -std=c++17 check_chain.cpp -o .scratch/chain
.scratch/chain
python3 check_chain.py
python3 check_nine.py
clang++ -O3 -std=c++17 check_universal.cpp -o .scratch/univ
.scratch/univ 3 16 trace > .scratch/univ.out 2> .scratch/univ.leaves
python3 check_universal.py
clang++ -O3 -std=c++17 check_prefix.cpp -o .scratch/prefix
clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay_prefix
.scratch/prefix 17 21 trace >.scratch/prefix17.out 2>.scratch/prefix17.leaves
.scratch/prefix 22 22 trace >.scratch/prefix22.out 2>.scratch/prefix22.leaves
.scratch/prefix 23 23 trace >.scratch/prefix23.out 2>.scratch/prefix23.leaves
python3 audit_prefix.py
python3 audit_open_cycle.py
.scratch/prefix 24 24 trace >.scratch/prefix24.out 2>.scratch/prefix24.leaves
python3 -c 'from audit_prefix import verify_files, Random; verify_files((24,), [24], Random(24103))'
python3 check_target_counts.py
python3 replay_target_counts.py
python3 audit_target_counts.py
python3 check_mixed_runs.py
python3 check_segments.py
clang++ -O3 -std=c++17 -fsanitize=undefined check_two.cpp -o .scratch/two
python3 check_two.py
python3 audit_two.py
python3 check_boundary.py
python3 check_two_pairs.py
python3 check_arm_weights.py
python3 check_weighted.py
python3 check_sync.py
python3 audit_sync.py
python3 check_period.py
python3 audit_period.py
python3 check_windows.py
python3 audit_windows.py
python3 check_turns.py
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined check_run_groups.cpp -o .scratch/rungroups
.scratch/rungroups
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_run_groups.cpp -o .scratch/regroups
.scratch/regroups
python3 check_run_groups.py
python3 check_sublist.py
python3 check_sectors.py
python3 check_junctions.py
python3 check_balance.py
python3 check_balance_ends.py
python3 check_pivot.py
python3 check_joined.py
python3 check_share.py
python3 check_priced.py
python3 check_readings.py
python3 check_floor.py
python3 check_closing.py
python3 check_excess.py
python3 check_adjacent.py
python3 check_marked.py
python3 audit_marked.py
python3 check_isolated.py
python3 check_expand.py
python3 check_recover.py
python3 check_either.py
python3 check_junction_weight.py
python3 check_ranks.py
python3 check_changes.py
python3 check_bridge.py
python3 audit_bridge.py
python3 check_multiple.py
python3 check_carry.py
python3 audit_carry.py
python3 check_stretch.py
python3 audit_stretch.py
python3 check_surrogate.py
python3 audit_surrogate.py
python3 check_round_up.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_round_up.cpp -o .scratch/upcheck
.scratch/upcheck
python3 audit_round_up.py
python3 check_hook_pairs.py
python3 check_inside.py
clang++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_hook_pairs.cpp -o .scratch/hook_audit
.scratch/hook_audit
python3 audit_hook_pairs.py
python3 audit_inside.py
python3 check_surplus.py
python3 audit_surplus.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_surplus.cpp -o .scratch/surplus
.scratch/surplus
python3 check_selection.py
python3 audit_selection.py
python3 audit_seam_selection.py
python3 check_sharpen.py
python3 check_paired.py
python3 check_flank.py
python3 audit_flank.py
python3 audit_clusters.py
python3 audit_cluster_seam.py
python3 audit_turn_pair.py
python3 audit_one_turn.py
python3 check_side.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_side.cpp -o .scratch/sidecheck
.scratch/sidecheck
python3 audit_side.py
python3 audit_heavy.py
python3 check_discount.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_discount.cpp -o .scratch/discount
.scratch/discount
python3 audit_discount.py
python3 audit_discount_counts.py
python3 check_parallel.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_parallel.cpp -o .scratch/parallel
.scratch/parallel
python3 audit_parallel.py
python3 check_boundary_marks.py
python3 replay_boundary_marks.py
python3 audit_boundary_marks.py
python3 -c 'from check_boundary_marks import close; close(0,hooks=True); close(1,hooks=True); close(2,hooks=True)'
python3 -c 'from replay_boundary_marks import hooks; hooks()'
python3 audit_hook_credit.py
python3 audit_bundles.py
python3 audit_reflected_sites.py
python3 audit_site_selection.py
python3 audit_between_centers.py
python3 audit_long_changes.py
python3 audit_long_selection.py
python3 audit_offsets.py
python3 audit_offset_counts.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined check_run_slides.cpp -o .scratch/run_slides
.scratch/run_slides
python3 audit_slide_bounds.py
python3 audit_run_slides.py
python3 audit_ten.py
python3 check_bilateral.py
python3 replay_bilateral.py
python3 audit_bilateral.py
python3 check_swing.py
python3 replay_swing.py
python3 check_swing_counts.py
python3 replay_swing_counts.py
python3 audit_swing.py
python3 check_repack.py
python3 replay_repack.py
python3 audit_repack.py
python3 check_unit_switch.py
python3 replay_unit_switch.py
python3 check_unit_counts.py
python3 replay_unit_counts.py
python3 audit_unit_switch.py
python3 check_long_entry.py
python3 replay_long_entry.py
python3 check_long_counts.py
python3 replay_long_counts.py
python3 audit_long_entry.py
python3 check_restore.py
python3 replay_restore.py
python3 check_restore_counts.py
python3 replay_restore_counts.py
python3 audit_restore.py
python3 check_coupled_marks.py
python3 replay_coupled_marks.py
python3 check_coupled_counts.py
python3 replay_coupled_counts.py
python3 audit_coupled_marks.py
python3 check_switch_ends.py
python3 replay_switch_ends.py
python3 check_switch_counts.py
python3 replay_switch_counts.py
python3 audit_switch_ends.py
python3 check_flag_pairs.py
python3 replay_flag_pairs.py
python3 check_flag_counts.py
python3 replay_flag_counts.py
python3 audit_flag_pairs.py
python3 check_matched_edges.py
python3 replay_matched_edges.py
python3 check_matched_counts.py
python3 replay_matched_counts.py
python3 audit_matched_edges.py
python3 check_outer_cap.py
python3 replay_outer_cap.py
python3 audit_outer_cap.py
python3 check_prior_double.py
python3 replay_prior_double.py
python3 check_prior_counts.py
python3 replay_prior_counts.py
python3 audit_prior_double.py
python3 check_inner_turn.py
python3 replay_inner_turn.py
python3 check_inner_counts.py
python3 replay_inner_counts.py
python3 audit_inner_turn.py
python3 check_split_counts.py
python3 replay_split_counts.py
python3 audit_split_centers.py
python3 check_three_sponsors.py
python3 replay_three_sponsors.py
python3 check_sponsor_counts.py
python3 replay_sponsor_counts.py
python3 audit_three_sponsors.py
python3 check_paired_slots.py
python3 replay_paired_slots.py
python3 check_paired_counts.py
python3 replay_paired_counts.py
python3 audit_paired_slots.py
python3 audit_paired_credits.py
python3 check_one_sponsor.py
python3 replay_one_sponsor.py
python3 check_one_counts.py
python3 replay_one_counts.py
python3 audit_one_sponsor.py
python3 audit_one_credits.py
python3 check_short_runs.py
python3 replay_short_runs.py
python3 audit_short_runs.py
python3 check_open_pairs.py
python3 replay_open_pairs.py
python3 check_open_products.py
python3 replay_open_products.py
python3 check_open_counts.py
python3 replay_open_counts.py
python3 check_joint.py
python3 replay_joint.py
python3 audit_open_pairs.py
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined audit_floor.cpp -o .scratch/floor
.scratch/floor
clang++ -O3 -std=c++17 -fsanitize=undefined check_three.cpp -o .scratch/three
python3 check_three.py
clang++ -O3 -std=c++17 exact.cpp -o .scratch/exact
for n in {4..15}; do .scratch/exact "$n" > ".scratch/table$n"; done
python3 check_small.py 15
```

The geometry check exercises 10,324 transitions. The insertion test
covers 29,243 nearly balanced circles of half lengths 3, 5, 7, 9
and 11 with the first symbol fixed by color symmetry. The spacing
check covers 16,383 parity patterns with one to fourteen H's, 1,200
random long-gap words and two all-P words.

The independent C++ search fixes the first step east by rotation and
enumerates all self-avoiding walks. It removes duplicate contact maps,
then computes all induced edge counts by deleting the first H and
adding its incident contacts. There are 12,495 distinct maps at length
15. The Python program compares every word at lengths 4 through 15 and
recounts contacts from index pairs. Shorter strings have optimum zero.
The worst observed ratio on positive optima is 1/2. This is a finite
observation only.

For a word `w` use `from solve import best, score` and then
`v = best(w)`, `score(w, v)`. The result is the list of grid
coordinates in sequence order.

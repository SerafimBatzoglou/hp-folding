# Lean verification of the simple cubic 199/500 approximation

**Proved in Lean.** [Verified.lean](CubicHP/Verified.lean) closes
the [target](CubicHP/Target.lean) for every finite linear HP word,
including the empty word and one-letter words. One polynomial-time
solver produces an injective six-neighbor walk with
\[
       500\,\mathrm{score}(\mathrm{solve}(w)) \ge 199\,\mathrm{OPT}(w).
\]
The theorem is `CubicHP.Ratio.cubic_199_500_optimum`. Its companion
`CubicHP.Ratio.cubic_199_500` states the bound against every legal
competitor. The [mathematical proof](../SHIFT_DOUBLE.md) describes
the construction. There is no additive loss or minimum length.

[Short proof and verification guide](RESULT.md) gives the main inequalities,
minimal checks and scope of the guarantee.

The independent [Nanoda replay](NANODA.md) passed for all 31,651
exported declarations, including the polynomial-time guarantee.
The [acceptance record](NANODA_RESULT.json) includes the final audit.

## Statement and current proof

* [Model](CubicHP/Model.lean) uses three integer coordinates, all
  six axial steps, an injective placement and a step at every backbone
  edge. The smaller index of each HH pair counts it once if at least
  two positions earlier and adjacent on the lattice. Neither end is
  constrained. [Optimum](CubicHP/Optimum.lean) proves existence of a
  maximizer. The target is equivalent to comparing with its score.
* Input uses one bit per residue. Output gives the successive steps
  in three bits per step. The first two bits pick the axis and the
  last bit indicates the negative direction. [Encoding](CubicHP/Encoding.lean)
  proves that equal outputs determine all position differences and
  scores, leaving only the irrelevant overall translation.
  Time means a deterministic finite-support single-tape machine
  satisfying `TM0ComputableInPolyTime` in the pinned package.
  Lean certifies the mathematical solver. Python correspondence is
  tested separately. The fallback is polynomial but impractical.
* [Parity](CubicHP/Parity.lean) and [Minority](CubicHP/Minority.lean)
  prove that every contact crosses index parity. Counting from either
  color gives exactly the score. At an interior H the backbone uses
  two of the six neighbors. There are at most two free ends. Thus
  \(\mathrm{OPT}\le4k+2\), and \(\mathrm{OPT}=0\) for \(k=0\).
* [Reduction](CubicHP/Reduction.lean) uses the integer prices in thirds
  from Section 5 of SHIFT_DOUBLE. Lean checks all three coefficient
  comparisons, the mixed and circular score implication, the cutoff
  at \(k=25{,}000{,}000\), and the final ratio. The initial conditional
  assembly is specialized in [Combined](CubicHP/Combined.lean).
* [Marks](CubicHP/Marks.lean) proves that for any given fold the
  minority H's together with all their contact partners form a set
  of at most \(5k+2\) H's preserving its entire score. Restoring H's
  cannot hurt. For the [small branch](../SMALL.md) a single search
  dominating every placement on at most 124,999,997 marked H's
  suffices. There is no bound on total length or majority H count.
* [The exact fallback](EXACT.md) is proved, including machine time.
  [exact_fixed](CubicHP/Turns.lean) gives one polynomial-time solver
  for each fixed minority bound, exact for every word within the bound.
  The algorithm searches all bounded-run paths. It uses the marked
  set only to prove one such path suffices.
* [Combined](CubicHP/Combined.lean) proves polynomial-time selection
  by actual score, the minority and cutoff tests and assembly of the
  machine from two geometric programs and the proved fallback.

* [The comparison](BANDS.md) proves the mixed price summation, the
  four price tables on all allowed tiles, balancing across the 64
  pairs and the three intervals of the multiplier. The last interval
  uses a direct algebraic estimate.
* [Balanced readings](READINGS.md) proves the switch-priority rule,
  increasing original timestamps and opposite readings at the first
  minimum. Every cut has exactly the required totals on the two sides.
  Polynomial time is checked for the timestamp and reading queries.
* [Meeting](MEETING.md) verifies the shortest suffix partition, the
  choice of the nearer cut, a discrepancy bound of 113, clipping
  capacity and the ledger for the two readings. It includes a
  polynomial-time scan compiler given local decision programs.
* [Long doubles](DOUBLE.md) proves the local payment and timing
  of the prescribed decision from 228 sites.
* [The signed optimizer](OPTIMIZER.md) proves legal local choices,
  optimality, the decision time bound, the loan rule, the price history
  and the complete zero-payment estimate. It verifies the four-choice
  bound on the actual optimizer from 191 sites. A ten-residue
  calculation gives all score ceilings and reduces a possible failure
  to at most 138 sites, 230 secondaries, 37 marks and score 68.
* [Mark sequences](CHAINS.md) proves the rectangle table and its
  extension to spread supplies, short-gap tests, wide-gap charging
  and the score-six exception. It reduces the mixed certificate to
  a numerical inequality on chains of at most 37 marks.
* [First-failure induction](TRIALS.md) proves the numerical inequality
  by looking at at most eleven final marks. The Lean kernel checked
  all 646 cases. This closes the mixed local price proof for every
  piece and both readings. The bound for the first three consecutive
  marks at score at most six improves from 57 to 45.
* [Mixed marker lists](ARMS.md) reconstructs both selected schedules,
  proves their exact net credits and witness budgets and performs
  clipping and simultaneous displacement. The numerical loss through
  this step is at most 1876, leaving 548 for physical realization.
* [Mixed geometry](WEAVE.md) proves the ordinary intervals, four
  turns and links, region separation, cycle assembly, padding removal
  and the conversion of local payments into the actual HP score.
  Given the local drawings with the specified payments the loss
  after clipping is at most 547.
* [Position evaluation](CubicHP/Plot.lean) compiles a polynomial-time
  position query to both the move bits and actual score. The
  [mixed compiler](CubicHP/WeaveTime.lean) handles marker lookup,
  the turns and links, reversal and the cut.
* [Physical timestamps](TIMES.md) proves the ordered marker times,
  transfer of local witnesses, turn and dummy adjustments, link
  lengths and H membership on the original word. The two possible
  reductions in double height cost at most 12 contacts per arm.
  Lean also verifies the local clearance rules and the compiler
  for placing canonical branch drawings.
* [Schedule access](SCHEDULES.md) proves `mixed_timing` for both
  arms, including the last writer of a borrowed rank, clipped
  sources, protected turns, dummy times and simultaneous repairs.
* [Branch families](FAMILIES.md) proves the seven-way selection,
  sample queries, descending reflection for singles and the common
  ground return.
* [Raised singles](CLIMB.md) closes the plain and coupled families,
  including arbitrary even spacings, both tip shapes, payment and
  polynomial-time evaluation.
* [Tipped singles](TIP.md) closes the third family with a virtual
  level for genuine late starts and a translated reversed climb
  for the extra corner at depth one.
* [Adjustable edges](ELASTIC.md) closes both boosted and unit singles.
  Lean checks 18 long-exit certificates for all gap lengths and
  reuses the short-exit argument. The same verifier can check other
  fixed routes with arbitrarily extensible edges.
* [Octets](OCTET.md) closes the sixth family. It verifies the
  four eight-contact paths, including the cases with only three
  secondary H's on one side and an indirect exit.
* [Extra singles](EXTRA.md) covers the short exits, the virtual
  first anchor and 406 exceptional route certificates. Their
  [proof batches](CubicHP/Extra/All.lean) are serial by height.
* [Double attachments](DOCK.md) verifies the placement, shifts,
  endpoint selection and corner replacement for all double heights.
* [Four tracks and the odd link](STRIP.md) verifies geometry, time
  and the strip payment given two disjoint turns with two new contacts.
* [Outer turns](TURNS.md) verifies all seven normalized rows and
  both parities for all spacings. This closes `doubles_solved` and the
  unconditional mixed algorithm theorem `mixed_solved`, including time.
* [Circular cut averaging](CUTS.md) proves equal selected counts,
  signed credits, the weighted mean and the 232 loss estimate from
  a retained subset of the selected slots and its score.
* [Segment induction](FRONTIER.md) proves a general transfer rule for
  pending tile suffixes and the price bound given a closed state set.
  Six reduced certificates pass independent replay outside Lean.
* [Packed transfers](PACKED.md) proves the block checker sound and
  checks the six graphs on all 139,500 transitions in Lean.
* [Circular segments](SEGMENTS.md) bounds the actual mixed prices by
  a sum on the original word, with at most 16 thirds lost at the ends.
  It proves the three graph inequalities given the local run codes,
  their disjoint placement and physical price domination.
* [Full runs](RUNS.md) proves the local run codes, singleton test and
  placement unconditionally. The four fixed lines depend only on the
  original retained list. `Run.price_graph` now needs only expansion.
* [Physical expansion](INTERVALS.md) proves the compressed lines expand
  inside the true interval words. All 85 grammar rules give lower
  bounds using offers on actual intervals, for all four price tables.

* [Exact row optimization](ROW_OPT.md) constructs a maximizing partition
  of every physical row and proves polynomial-time access to its price,
  move count, widths, tags and fees from the original word.

* [Marker edits and slots](ROW_EDITS.md) fixes the route budgets for
  every optimizer rule, verifies the signed price constraints, constructs
  the edited slots and proves the cut ledger for any merged order.

* [Circular drawing schedule](CUT_DRAWING.md) proves dummy clearance,
  chronological order, four-track selection, clipping, the center
  contact count and the winning-cut comparison for all 64 pairs.

* [Circular circuit](CUT_CIRCUIT.md) proves the turns, links, track
  separation and assembly from one canonical orientation. It handles
  reversal, clipping and translation of the track bonus certificates.

* [Individual blocks](TRACK_BLOCKS.md) proves the charge, slab
  separation, assembly and ordinary routes. It verifies the machine
  costs of selecting the winning cut and evaluating the resulting
  candidate given calendar access and local route queries.

* [Calendar access](CALENDAR_TIME.md) proves the complete polynomial
  cost of reading merged slots from the optimizer. Rank, owner, color,
  bonus, dummy status and chronological time are available at each
  position of the winning cut.

* [Charged fragments](TRACK_FRAGMENTS.md) identifies the physical
  move, endpoints, elapsed times, H letters and exact eligible bonus
  sum even on clipped or reversed tracks. The outgoing one-gap
  family (tag 120) is proved, including dispatch and machine time.

* [Paid ladders and route families](TRACK_FAMILIES.md) proves all
  direct-only clippings and both lead rules, including the unlimited
  run length and the polynomial-time evaluators. The two other
  variable-length patterns are handled below.

* [Two-contact detours](TRACK_PAD.md) proves the right detour,
  including the optional dummy reset, at tags 4, 121 and 144.
* [Underpasses](TRACK_UNDER.md) proves the rear padding cases
  5, 6, 122 and 145 with a stretched exit and a shared-ray splice.
* [Delay](TRACK_DELAY.md) proves tag 3 with either entrance and
  all allowed truncations.
* [Join](TRACK_JOINED.md) proves tag 2, including the deletion,
  both turns and a reflected suffix of arbitrary length.
* [Fixed drawings](TRACK_TILES.md) proves the 49/11/3 split
  and a polynomial-time dispatcher for separate tag proofs.
* [Stretched cube](TRACK_BOX.md) discharges tag 123 and proves
  the original H clock on all complete moves, including deletions.
* [Exchange and adjacent turns](TRACK_TURNS.md) discharges ten tags
  and closes all remaining optional-dummy cases.
* [Return to the first corner](TRACK_RETURN.md) proves four rules
  with optional arches and independently charged contacts.
* [Notched cube](TRACK_NOTCH.md) proves tags 155, 156, 159 and 160
  by extending at most one edge through a shared column.
* [Direct and relaxed turns](TRACK_DIRECT.md) proves eight rules with
  a common staircase and arch, including a second interior H in label 18.
* [Two ground-hook entrances](TRACK_HOOK.md) proves six rules
  by running the single-branch hook backwards.
* [Two bridges](TRACK_BRIDGE.md) checks tags 93 and 107 and
  their three paths, including a long-gap adjacent turn.
* [Seven stretchable paths](TRACK_RIBBON.md) proves five two-gap
  and two three-gap rules with a common finite box certificate.
* [Raised bends](TRACK_BEND.md) proves 126–133 with a common
  ladder exit and handles the two-step first gap separately.
* [Four contacts around a deleted marker](TRACK_NARROW.md) proves
  88, 89, 136 and 137, completing the two-gap cases.
* [Three-gap paths](TRACK_TRIPLES.md) closes the nine final rules,
  with the direct exit checked separately from the earlier contacts.
* [Verified](CubicHP/Verified.lean) combines the route and time
  proofs. Both main theorems are closed and have no hypotheses.

## Check the statement

[CheckStatement](CheckStatement.lean) restates the guarantee as
one machine and one polynomial in the word length. The output bits
specify the steps of an injective walk at Manhattan distance one.
The competing walks are arbitrary placements subject to precisely
the same two conditions. The contact count is the cardinality of
the set of ordered-by-index HH pairs at distance one and separated
by at least two indices. Lean proves the equivalence of both geometric
definitions and both counts, then derives this explicit guarantee.

## Rebuild and audit

Use Lean 4.36.0 with the checked-in Lake manifest. Run from HPCubic/Lean.
On a new installation, obtain the pinned dependencies and mathlib cache
with `lake exe cache get`.

~~~sh
export LEAN_NUM_THREADS=2
lake build
lake env lean -j2 Audit.lean
lake env lean -j2 CheckStatement.lean
lake env lean -j2 CheckPacked.lean
python3 -B check_prices.py
python3 -B check_meeting.py
python3 -B check_double.py
python3 -B check_optimizer.py
python3 -B check_ceilings.py
python3 -B make_trials.py --negative
python3 -B check_shift.py
python3 -B check_weave.py
python3 -B check_spans.py
python3 -B check_menu.py
python3 -B check_climb.py
python3 -B check_tip.py
python3 -B elastic_rows.py
python3 -B check_wide.py
python3 -B octet_rows.py
python3 -B check_octet.py
python3 -B extra_rows.py
lake env lean -j2 CheckElastic.lean
python3 -B check_extra.py
python3 -B check_dock.py
python3 -B check_strip.py
python3 -B tip_rows.py
python3 -B check_doubles.py
python3 -B check_cuts.py
python3 -B check_frontier.py
python3 -B slice_frontier.py
python3 -B frontier_rows.py
python3 -B check_segments.py
python3 -B check_intervals.py
python3 -B check_row_opt.py
python3 -B check_row_edits.py
python3 -B check_row_joins.py
python3 -B check_cut_grid.py
python3 -B check_cut_turns.py
python3 -B check_track_plan.py
python3 -B check_calendar.py
python3 -B check_track_fragments.py
python3 -B check_track_paid.py
python3 -B check_track_pad.py
python3 -B check_track_under.py
python3 -B check_track_delay.py
python3 -B check_track_joined.py
python3 -B check_track_tiles.py
python3 -B check_track_box.py
python3 -B check_track_turns.py
python3 -B check_track_return.py
python3 -B check_track_notch.py
python3 -B check_track_direct.py
python3 -B check_track_hook.py
python3 -B check_track_bridge.py
python3 -B ribbon_rows.py --check
python3 -B ribbon_bind.py --check
python3 -B check_track_ribbon.py
python3 -B check_track_bend.py
python3 -B narrow_rows.py
python3 -B check_track_narrow.py
python3 -B triple_rows.py
python3 -B check_track_triple.py
~~~

[Audit](Audit.lean) checked 20,077 local declarations in 559 modules.
It checks source coverage, invokes Lean's axiom collector and separately
traverses the kernel dependencies. The whole traversal reached 34,353
declarations. The optimum theorem alone reached 31,077, including
all 646 trial proofs, 406 extra certificates and 971 graph batches
covering 3,875 states. The audit requires that the closed proof reach
the geometric programs, the exact fallback and the machine compiler.
The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

For a minimal verification use the build, audit and statement check
at the top of the command list. The Python scripts test correspondence,
regeneration and boundary cases. They do not supply assumptions to Lean.

## Fresh kernel replay

[ReplayTheorem](ReplayTheorem.lean) starts with the optimum theorem,
collects its entire dependency closure, checks the axiom list, rejects
unsafe or partial declarations and replays the declarations into an
empty kernel environment. It compares every resulting declaration
with its source. All 31,077 matched. This uses Lean's own kernel
and can be run separately after building.

~~~sh
lake env lean -j2 ReplayTheorem.lean
~~~

## Reuse

The original model and the relevant parts of Optimum and Parity come from
HPAPX/Lean/CubicHP at e4ea5a32. The stack-machine library comes
from HP3D/Lean/CubicHP at e1378ad3. The encoding, target, audit,
run enumeration, time proof and shell construction adapt HP3D/Lean
at the same revision. Changes include six directions, three output
bits per move, parity-preserving relocation and parity-constrained
shells, arbitrary marks, the cutoff logic and the new ratio. The Lean
sources here are self-contained apart from the pinned Lake dependencies.
No sibling checkout is needed.

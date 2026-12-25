# Verifying the square-lattice folding proof

The [manuscript](../paper/square-hp.tex) states the theorem and gives the proof.
Start here with [the reduction](../DIRECT.md) and [the implementation](../direct_fold.py).
[Selected verification output](verification.txt) and the manifests
for [25](manifest25.txt) and [26](manifest26.txt) give reference values.
All commands below run from the directory containing those two files. Numbered
notes are the supporting mathematical proofs. Older approximation theorems in
those notes provide context. The reduction uses the local results listed here.

## Folding one word

~~~sh
python3 direct_fold.py HPHHPHHPPH
~~~

The program prints a score followed by the vertices in input order.
It needs Python 3.10 or later, the standard library, and the local Python
modules. It does not load any results from the offline calculations.
With zero-based indexing, the score counts unordered index pairs at
distance greater than one in the word and distance one in the grid.

## Reproducing the checks

Use an unmodified copy with a fresh .scratch directory when changing the
verifier. Keep assertions enabled. Python 3.14 and Clang with C++17 were
used for the reference runs. The vectorized recurrence uses Clang byte
vectors and bit reversal. The entry point is
[verify_direct.sh](../verify_direct.sh). Running it without arguments
runs the following stages in sequence. Each stage can also be run alone.

| Command | Question answered |
|---|---|
| `sh verify_direct.sh examples` | Do the driver and independently rescored walks pass the short exact and longer implementation tests? |
| `sh verify_direct.sh drawings` | Are all transitions, credit bounds and terminal conditions of the drawing inductions covered? |
| `sh verify_direct.sh small` | Do the spacing proofs for 3 through 24 and the additional ray checks pass? |
| `sh verify_direct.sh tokens` | Do the two constructions of the exceptional finite matching tables agree with the proof? |
| `sh verify_direct.sh counts` | Do the unit and edge formulations independently exclude all 292 requests? Are the large-size coefficients positive? |
| `JOBS=4 sh verify_direct.sh 25` | Do all 64 classes of selected orders pass at 25 H sites of each parity? |
| `JOBS=4 sh verify_direct.sh 26` | Does the extended test pass at 26 H sites of each parity? |

The last two stages are resumable at class boundaries. Without JOBS they
are serial. A class is a residue modulo 64 of a 16-bit prefix including
a leading zero. Completing a class publishes its leaf list before its
summary. On restart, a complete summary triggers validation of the saved
leaf list. A partial class is recomputed. Each stage finishes with another
scalar replay. The optional waiting mode of [the driver](../prefix_shards.py)
starts that last replay while the generators are still active. It checks
the summary and a SHA-256 digest again before using each file in the
ordered sample.

A manifest has one line per class. The first two counts give the number of
prefix probes and the number proved by projection. Full words reaching the
spacing check then generate a tree of unit decisions. Each unresolved
complete assignment of unit indicators is a root for even-gap refinement.
The two children fix the first uncertain even gap at exactly two or at
least four. The number of refinement nodes must be twice the number of
leaves minus the number of roots. The last three counts split the leaves
by method. Z is a series of slides, C is the interval path calculation
and R is the two-ray link and slide calculation. The hash covers the
literal leaf file in generation order, including newline characters.

The scalar pass verifies every residual spacing leaf. The generation
of the prefix tree, its symmetry and projection tests are part of the
proof computation. The separate scalar and physical tests on sample
prefixes check implementations. They do not constitute another
exhaustive generation of that tree.

## Proof dependencies by topic

### Rungs and arbitrary spacings

* [STRIP](../STRIP.md#three-h-sites) and [DIMERS](../DIMERS.md#bounds-and-the-two-smallest-positive-counts)
  handle the two smallest positive minority counts. [CHAIN](../CHAIN.md#rung-paths),
  [WEIGHTED](../WEIGHTED.md#arm-lemma), [CAPACITY](../CAPACITY.md#drawing-a-list)
  and [SUBLIST](../SUBLIST.md#drawings-optimized) specify the geometric moves,
  their ray requirements, caps and the interval algorithm.
* [UNIVERSAL](../UNIVERSAL.md) handles 3 through 16, including physical
  lengths that cannot be chosen independently on a given word.
  [PREFIX](../PREFIX.md) extends the interval certificate through 23.
  [TARGET_COUNTS](../TARGET_COUNTS.md) contains the calculation for 24.
  [PREFIX_SHARDS](../PREFIX_SHARDS.md) explains the disjoint partition at 25.
  [RAY_PREFIX](../RAY_PREFIX.md) adds the two projections and the ray recurrence.

### Products of units and drawing certificates

* [BILATERAL](../BILATERAL.md#units-cuts-and-weights) gives the bijection
  between the pairs in the cuts and the product of the two lists.
  [SWING §1](../SWING.md) explains the scheduler and its finite induction.
  [UNIT_SWITCH §§1–3](../UNIT_SWITCH.md) adds the directed advance of one.
  [LONG_ENTRY §§1–2](../LONG_ENTRY.md) and
  [SWITCH_ENDS §§1–2](../SWITCH_ENDS.md) give the fixed-center estimate.
* [COUPLED_MARKS §1](../COUPLED_MARKS.md),
  [MATCHED_EDGES §1](../MATCHED_EDGES.md),
  [OUTER_CAP](../OUTER_CAP.md) and
  [INNER_TURN §§1–2](../INNER_TURN.md) give the marked credit, including
  the corrections at both ends. [SHORT_RUNS §§1–2](../SHORT_RUNS.md)
  proves the joint linear lower bound on the credit across the two readings.
* [INSERTS §§1–2](../INSERTS.md) and [FIVE §§1–2](../FIVE.md) explain
  exactly where a reversed block is inserted, when it moves to an opening,
  what charge can be kept, and how both readings constrain the same runs.
  These are the only additional comparisons used in the infinite range.

### The finite inventory calculation

* [FLAG_PAIRS §§1–4](../FLAG_PAIRS.md),
  [PRIOR_DOUBLE §§1–2](../PRIOR_DOUBLE.md) and
  [INNER_TURN §3](../INNER_TURN.md) give the directed and incidence tests.
  [FIVE §3](../FIVE.md), [CONCENTRATION §§2–4](../CONCENTRATION.md),
  [SLOTS §§2–5](../SLOTS.md) and [BUDGET §3](../BUDGET.md)
  give the preliminary and detailed profile tests, including the second
  incidence comparison. The integer thresholds are supplied by DIRECT.
* [BLOCKS §§2–3](../BLOCKS.md) gives the two-block interval comparison
  and the extra credit for fully marked doubles. [LIFT §§2–3](../LIFT.md)
  explains how the finite searches combine these and other tests.
* [RETAIN §§2–5](../RETAIN.md), [EXTENDED §2](../EXTENDED.md) and
  [EXCEPT §2](../EXCEPT.md) specify the restrictions on run sizes and
  numbers, the count of centers still available after deletion and the
  final two inequalities. [OPEN_CYCLE](../OPEN_CYCLE.md) and
  [RING §§2–3](../RING.md) are used only at capacities 67 and 61.
* [CENTER_CIRCLES §§2–5](../CENTER_CIRCLES.md),
  [SLACK §1](../SLACK.md), [BLOCKED_CENTERS](../BLOCKED_CENTERS.md),
  [TWELVE](../TWELVE.md) and [RETAIN §3](../RETAIN.md)
  give the smaller compatibility tables. [GAPS](../GAPS.md)
  and [MIXED_GAPS §§2–3](../MIXED_GAPS.md) give the tests for
  concentrated partners, including the two-singleton case.

The numerical checks use [unit profiles](../check_slots.py) and an
[edge-first reconstruction](../replay_slots.py). They share the
mathematical lemmas. Their different parametrizations, loop orders and
independent enumerations check the arithmetic and implementation of those
lemmas. The [capacity 64 calculation](../audit_direct_ties.py) in the
counts stage reconciles the two profile totals, as in Section 8.3 of
the manuscript. No proof assistant or external referee is assumed.

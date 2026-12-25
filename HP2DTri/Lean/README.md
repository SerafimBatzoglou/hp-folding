# Lean verification of T13

**Verified.** [Ratio.twoThirds and Ratio.t13](Ratio/Final.lean) are closed
theorems. For every finite HP word, the same polynomial-time solver
outputs a valid fold with score S satisfying

* 3S ≥ 2 OPT,
* 7S + 39 ≥ 5 OPT.

[Ratio.TwoThirds](Ratio/Target.lean) quantifies over every competing
fold. [Ratio.t13](Ratio/Final.lean) states the inequalities directly
against the unrestricted maximum. The existence result includes the
machine and its polynomial running-time bound. It does not certify the
separate C++ or Python executables or give a practical bound on the
size of the finite control.

## Replay

Use Lean 4.36.0 with the pinned Lake manifest. On a fresh machine run
`lake exe cache get` to populate the mathlib cache. Use Python 3.9+
and a C++20 compiler. From this directory run

```sh
./verify.sh
```

The script builds the library with warnings as errors, runs literal
positive and negative examples in [Sanity](Sanity.lean) and audits all
project declarations in [Audit](Audit.lean). The audit rejects dependencies
other than propext, Classical.choice and Quot.sound among kernel axioms.
The [recorded run](VERIFICATION.txt) audited 232,324 declarations in
755 project modules, including
all 519 generated modules. Audit.lean requires every local source module
under Ratio and Ratio/Generated to be imported. Both final theorems
depend only on the three axioms listed above.

Allow time for a substantial kernel build. The generator writes about
one GiB of Lean source under Ratio/Generated. Run the same command after
an interruption. The generated source cache and Lake's per-module
builds let it reuse completed work. Use the staged script on a cold
checkout to bound the number of simultaneous large compilations.

## How the theorem fits together

1. [Model](Ratio/Model.lean), [Optimum](Ratio/Optimum.lean) and
   [Upper](Ratio/Upper.lean) bound every legal competitor. The
   [encoding](Ratio/Encoding.lean) fixes the fold up to translation
   and determines its score.
2. [Mobile](Ratio/Mobile.lean) and [MobileGoal](Ratio/MobileGoal.lean)
   realize the finite graph by legal geometric moves. [AllRate](Ratio/AllRate.lean)
   verifies certificate A, supplying the additive bound at every length
   and the exact ratio from 73 H letters onward.
3. [Individuals](Ratio/Individuals.lean), [Roots](Ratio/Roots.lean) and
   the modules ending in Chain71 prove [certificate B](Ratio/Final.lean).
   They give a sufficient plan for every nonempty word of at most 71 flags,
   the entire range of 2–72 H letters. The 41,754 individual checks are
   linked to the actual requested words. No bound is imposed on P lengths.
4. [Compile](Ratio/Compile.lean) combines both guarantees. In the finite
   range it can choose the higher guaranteed credit of two valid plans.
   The long range uses the suffix policy. The proof includes the cases
   of zero or one H and the cost of emitting the moves.
5. [Final](Ratio/Final.lean) applies the verified implication to the
   final coverage invariant. No certificate hypotheses remain.

The numbered checkpoints below describe the development in order.

## Statement

[Model](Ratio/Model.lean) uses an explicit list of H and P letters. A fold
maps all indices injectively to integer pairs, with each consecutive
difference among the six allowed vectors. It counts a pair only at its
smaller index and only with separation at least two. [Optimum](Ratio/Optimum.lean)
proves attainment. [Encoding](Ratio/Encoding.lean) proves that the output
fixes the entire path up to translation. One bit per letter is the input.
Every output move uses three bits specifying vanishing coordinates and
the sign. The target requires a deterministic finite-support single-tape
machine with a polynomial step bound in the length of that binary input.
The *same* solver must satisfy both inequalities against every competing fold.

The model, score and optimum development adapts the triangular APX project
`HPTriAPX/Lean/TriAPX` at `1ea731e8`. The output and machine interface
adapt `HP3D/Lean/HP3D` at `24775b67` to this lattice and objective.
The proof compiles the adapted sources here. Neither other worktree
is required for replay.

## Proved in the first checkpoint

* [Score](Ratio/Score.lean) counts geometric H edges twice and subtracts
  the covalent H bonds. [Turn](Ratio/Turn.lean) and [Boundary](Ratio/Boundary.lean)
  prove a directed version of the elementary-triangle argument. Orient
  each mixed boundary edge from H to non-H and pass through its left
  triangle to the other mixed edge. The reverse turn is an inverse,
  and two left turns cannot take a dart back to itself. Thus each
  overlap between the changing chain edges and their image uses a pair
  of consecutive changes, and two overlaps cannot use the same pair.
* [Steps](Ratio/Steps.lean) and [Conflict](Ratio/Conflict.lean) apply
  the count to the actual walk. [Gaps](Ratio/Gaps.lean) parses arbitrary
  words. [Ledger](Ratio/Ledger.lean) proves `Fold.conflict_gaps`, equation
  (1) with both tails in place. In particular this is an upper bound on
  arbitrary competitors, without assuming any geometry of our algorithm.
* [Graph](Ratio/Graph.lean) proves path lifting and concatenation.
  [Rate](Ratio/Rate.lean) proves the universal profile induction (5).
  [Cover](Ratio/Cover.lean) proves the finite profile family argument (8),
  including the endpoint adjustment and threshold change when branching.
  Each shorter node and flag has a unique parent by construction.
  `Layers.open_family` covers every possible suffix assigned to a node.
  [Conclusion](Ratio/Conclusion.lean) proves the two comparisons, the
  cutoff at 72 gaps and the reduction for zero or one H.
* `via_profiles` packages this reduction. Its hypotheses explicitly
  require the algorithm, its time and score proofs, the two verified
  profile systems and all individual comparisons. It is a conditional
  theorem. The closed proof below uses the more general solver compiler.

## Second checkpoint

[Fold.upper_bound](Ratio/Upper.lean) proves the upper comparisons
for unrestricted walks with arbitrary P lengths. The component part
is used up to 35 H sites, as in the direct leaves of T13. The conflict
bound remains available at every length.

* [Halo](Ratio/Halo.lean) adapts the neighborhood estimates in TriAPX.
  [Peel](Ratio/Peel.lean) takes a smallest nonempty part of a connected
  set that can only reach the rest through a single vertex. An extremum
  of twice the first coordinate minus the second has at most three
  neighbors in that part and one outside. If its removal disconnected
  the graph, a smaller such part could be chosen away from the attachment
  vertex. This proves the unrestricted exterior bound by induction.
* [Grid](Ratio/Grid.lean) removes the least row and least column of
  the current set simultaneously. The diagonal projection is injective
  on their union, giving the bound after any number of such cuts.
  [Lines](Ratio/Lines.lean) counts one outgoing edge at the extremum
  of each occupied line and applies the resulting quadratic inequality.
* [Touches](Ratio/Touches.lean) and [Ports](Ratio/Ports.lean) count the
  P neighbors of H along the chain, even when two H sites use the
  same P. [Components](Ratio/Components.lean) proves the partition
  bound for the actual H set, with no connectivity premise.
* [Frontier](Ratio/Frontier.lean) proves it suffices to keep pairs of
  costs with a smaller first and larger second coordinate than the
  discarded alternatives. [components.py](components.py) emits the
  155 pairs in [Table](Ratio/Table.lean) for sizes zero through 35.
  The Lean kernel checks every insertion from a smaller size. Replacing
  the table by the singleton pair (0,0) fails a negative control.
  The upper bound for the string of gaps `00LLLLLLLLL` improves from
  20 to 19. [Sanity](Sanity.lean) checks that example and rejects 18
  as a certificate from these bounds.

## Third checkpoint

[Ray](Ratio/Ray.lean), [Strand](Ratio/Strand.lean) and
[Detour](Ratio/Detour.lean) prove Section 2 for all directions. The
two-column path removes an outer pair and proceeds recursively until
two or three sites remain. With a parallel base edge it first uses
the third ray, exactly as in the manuscript. [Move](Ratio/Move.lean)
and [Tail](Ratio/Tail.lean) realize all three flags and both unbounded
tails. [Paint](Ratio/Paint.lean) identifies the H set of an explicitly
rendered walk. [Earn](Ratio/Earn.lean) counts new oriented H edges.

[Frames](Ratio/Frames.lean) proves the occupancy and scoring invariant
for any move satisfying the local checks. [Realize](Ratio/Realize.lean)
assembles those moves. `Graph.Physical.realize` produces a genuine fold
of the original list scoring at least the credit of a path on the
gap flags. [Reversal](Ratio/Reversal.lean) accounts for the second
orientation, proving equality of the scores with the tails exchanged.

## Fourth checkpoint

[Catalog.valid](Ratio/Catalog.lean) proves the actual walk guarantee for
each of the 519 layouts in either reading direction. [catalog.py](catalog.py)
emits Lean literals from the representative walks. Run it from this
directory with Python 3.10 or newer to rebuild Walks0 through Walks4
and Catalog. The proof does not rely on the generator. The kernel
checks each batch with `decide +kernel`.

[Separate](Ratio/Separate.lean) proves disjointness of two rays if
they separate on x, y or x minus y, with each pointing away from the
other in this coordinate. Zero-direction rays represent points. All
reservations in this data set pass this sufficient test. [Inventory](Ratio/Inventory.lean)
and [Layout](Ratio/Layout.lean) check the moves, keep the actual
H set relative to the current point, and sum the contacts. Each record
passes the upper comparison in both directions for arbitrary expansions
and both tails. Connecting these records to every required leaf remains
part of the finite coverage task.

[Window](Ratio/Window.lean) and [CheckMove](Ratio/CheckMove.lean)
prove the local graph tests. The old occupancy and its translated
version are constant beyond rows ±3 when the vertical shift is at
most one. For vertical rays starting within two rows, the first six
points include both the start and the final stable label. Initial and
terminal tests handle unbounded horizontal tails. Negative examples
reject collisions, overstated credits and loss of an occupancy bit.

## Fifth checkpoint

[Read](Ratio/Read.lean) counts H letters in prefixes and finds the
position of each H. [GapsTime](Ratio/GapsTime.lean) uses these operations
to compute the two tail lengths and query the list of gaps, in either
orientation. [FiniteTime](Ratio/FiniteTime.lean) handles tables over
arbitrary finite labels. [StateTime](Ratio/StateTime.lean) gives a
polynomial-time backward suffix scan and a forward scan whose transitions
may depend on that suffix label. Recomputing labels costs polynomial
time and avoids having to retain the entire dynamic program.

The compiler from stack programs to single-tape Turing machines and the
operations on unary numbers and bitstrings are adapted from HP3D/Lean
at `24775b67` (CubicHP, Cost, Tabulate, Digits and the winner lemmas
from Select). They are checked here under the Ratio namespace. No 3D
folding assumption is used. [StackBridge](Ratio/StackBridge.lean)
and [Cost](Ratio/Cost.lean) describe the machine interface.

## Sixth checkpoint

[Delta](Ratio/Delta.lean) identifies the displacements extracted from a
walk with the adjacent differences of the site list. [ZigSteps](Ratio/ZigSteps.lean)
factors the detour into two straight legs and a turn. [Emit](Ratio/Emit.lean)
and [Render](Ratio/Render.lean) give polynomial procedures for variable-length
blocks, including reversal and negation. [PlanTime](Ratio/PlanTime.lean)
covers every fixed plan. [Policy](Ratio/Policy.lean) assembles the output
for an unbounded sequence of moves chosen by a finite-state policy.

[Select](Ratio/Select.lean) chooses a sufficient move for each triple
of physical state, gap flag and suffix profile. At a missing entry the
choice is arbitrary. The induction proves that a claimed entry always
leads to a claimed entry, a valid geometric step and a sufficient credit.
The choices range over a fixed finite table when both state types are
finite. They require no oracle at run time. This realizes the mathematical
lower guarantee without reproducing the C++ maximizer's tie breaking.

## Seventh checkpoint

[Solution](Ratio/Solution.lean) constructs a single solver and its
time bound from machine outputs satisfying the desired specification.
It treats the empty and all-P inputs separately. [Lookup](Ratio/Lookup.lean)
shows that words of at most 71 flags can use a fixed table indexed by
the flags padded with a distinct end marker. This is an existence proof
with a potentially very large constant. It never enumerates actual gap
lengths. [Short](Ratio/Short.lean) chooses the higher credit of a
universal plan and a plan paying for the finite bound, with either
orientation allowed. [Compile](Ratio/Compile.lean) combines arbitrary
tails, both orientations, the finite cases, and unbounded graph paths.

The theorem `Ratio.compile_profiles` concludes `Ratio.TwoThirds` given
a geometric graph, a lift, a checked universal certificate and a checked
partition with plans for direct leaves. The theorem
`Ratio.Policy.Sufficient.compile` also permits separate verification of
the universal and short plans using different graphs.

## Eighth checkpoint

The mathematical proof uses a quotient of the original physical graph.
It suffices to exhibit *some* geometric lift with the necessary offers.
The compression in [compress.cpp](compress.cpp) starts with states of
the same class and frontier. For a group of states, block the union of
their occupied sites and remember the intersection of their H sites.
Try to find a single action into a single destination group for each
offer. When an offer fails, split the source group by its individual
witnesses, including the H sites that pay for the move, and repeat.
This yields 8,431 geometric variants of 7,227 classes. The resulting
certificate contains 247,036 offers and 281,266 physical witnesses.

The Lean proof is independent of all steps of this search. [Pack](Ratio/Pack.lean)
checks 10,652 distinct spatial records. [Known](Ratio/Known.lean) and
[Tally](Ratio/Tally.lean) prove that a padded six-column bit mask
faithfully implements the required H inclusions and neighbor counts.
There are 52,576 distinct charge records. [Offer](Ratio/Offer.lean)
combines matching spatial and charge records, including the debit
for a covalent bond. [Library](Ratio/Library.lean) turns the initial,
terminal and offer checks into a geometric lift. Each offer must work
from every source variant. The destination variant may depend on the
source. The initial class is 0.

[Mobile](Ratio/Mobile.lean) assembles the kernel-checked literal proofs.
[MobileGoal](Ratio/MobileGoal.lean) specializes the solver theorem to
this graph. A proposed path must use offers of this very graph. No
equivalence theorem about the generator is needed.

To regenerate just the geometric data, run from this directory

```sh
mkdir -p ../.scratch
c++ -std=c++20 -O3 -Wall -Wextra compress.cpp -o ../.scratch/compress
../.scratch/compress > ../.scratch/blocks
python3 data.py
```

The kernel checks use balanced trees of small literal batches, with
intermediate module boundaries to avoid restarting completed work.
The data format is documented in [data.py](data.py). Changing a credit,
variant or bit in a check does not affect any mathematical assumption.
The sanity suite includes deliberate corruptions.

### Arithmetic for profile comparisons

[Lanes](Ratio/Lanes.lean) and [Compare](Ratio/Compare.lean) give an
exact simultaneous comparison on fields of ten bits. [Switch](Ratio/Switch.lean)
and [Network](Ratio/Network.lean) prove that a sequence of checked masks
implements a common function on slot indices in every column. These
lemmas are preparation for the larger profile certificates. They do
not assert any concrete score bound.

## Ninth checkpoint

[AllRate](Ratio/AllRate.lean) supplies the concrete all-length certificate
for the graph. [Asymptotic](Ratio/Asymptotic.lean) combines this certificate
with the actual polynomial-time emitting policy. The unconditional
statement [LargeResult](Ratio/TimedRate.lean) gives one timed solver with
both of the following guarantees for every competing fold of score T.

* On every word the solver's score S satisfies 5T ≤ 7S + 39.
* Whenever the word contains at least 73 H letters, 2T ≤ 3S.

This uses the estimate of Section 5 on every input. The stronger
finite-case argument of Section 6 supplies the other cases below.

### Certificate A replay

The optional regeneration commands are

```sh
c++ -std=c++20 -O3 -Wall -Wextra rate_data.cpp -o ../.scratch/rate_data
(cd ../.scratch && ./rate_data)
python3 wiring.py
python3 rate_columns.py
```

[rate_data.cpp](rate_data.cpp) implements the original profile search and
then greedily chooses enough offers to discharge every claimed coordinate.
Following their destinations from the initial class leaves 6,194 active
columns and 80,387 chosen offers. Each omitted column makes no claims.
The checks still run over all 7,227 classes. For any one profile, the
only requirement is that **some** chosen offer pays the claim.

[wiring.py](wiring.py) routes the 4,442 original profiles alongside
copies of the empty profile to fill 8,192 slots. It sorts the requests,
copies runs, and undoes the sorting. Neither sorting nor any part of
the generation is trusted. The functions on slot indices are defined
by the checked networks themselves. All slots, including the padding,
pass the same obligations. [Prices](Ratio/Prices.lean) proves the
correspondence between routed totals and the mathematical prices.

[Validation](Ratio/Validation.lean) and [Payments](Ratio/Payments.lean)
assign a lane value of zero to a missing claim. A nonzero value must
lie between 98 and 255 and decodes by subtracting 174. A missing child
cannot pay a positive claim, since even six credits times 14 give only
84. For each flag and class, the proof takes the union of the lanes
that pass each edge's payment test. The initial minimum is separately
checked against 131, encoding −43. All actual comparisons, including
the pivot at the empty word, are checked without applying any score
clipping. Each edge is an index into the already certified graph.

[Hex](Ratio/Hex.lean) is literal syntax for faster reading of long
hexadecimal strings. It emits a natural number literal, never a proof.
The kernel checks the resulting equations via `decide +kernel`.
Use [verify.sh](verify.sh) for the complete replay.

## Tenth checkpoint

[Trace](Ratio/Trace.lean) checks a path of edge indices against the actual
graph. It verifies every connection and the final state, recovers the
word and credit and compares the credit with the Lean upper bound.
[Individuals](Ratio/Individuals.lean) gives a sufficient plan for each
of 41,754 entries, with 40,426 forward paths, 320 reversed paths and
1,008 uses of the checked catalog. These figures alone cannot prove that
the list is exhaustive. The coverage proof must use the exact flag word
at each referenced index.

To regenerate these entries after generating the graph data

```sh
python3 -B ../layouts.py > ../.scratch/mobile-catalog
c++ -O3 -std=c++20 ../mobile_cover.cpp -o ../.scratch/mobile_cover
c++ -O3 -std=c++20 leaves.cpp -o ../.scratch/leaves
(cd ../.scratch && ./mobile_cover mobile-catalog mobile-leaves && ./leaves)
python3 cases.py
```

[Band](Ratio/Band.lean), [Links](Ratio/Links.lean), [BandPay](Ratio/BandPay.lean)
and [Range](Ratio/Range.lean) give the corresponding generic results
for the finite layers. The claim is now 3 times credit minus the budget
plus the final flag indicator. The field bias is 115. The price for the
first step out of the empty word incorporates that final flag indicator.
An input slot in a layer must map to a real slot of the next layer.

The optional generators for this work are [layer_data.cpp](layer_data.cpp)
and [layers.py](layers.py). The generated layer modules are large and
reproducible, so their source directory is ignored by Git.

```sh
mkdir -p ../.scratch/bound
python3 -B ../layouts.py > ../.scratch/mobile-catalog
c++ -O3 -std=c++20 layer_data.cpp -o ../.scratch/exportB
(cd ../.scratch/bound && ../exportB ../mobile-catalog)
python3 layers.py
lake build Ratio.Generated.Proof70 Ratio.Generated.Proof71
```

This last build checks the layers in two interleaved chains. Completion
of a layer proof does not by itself establish the prefix refinement
checks. The layer generators conserve only the coordinates used in the
comparison tree and the transfers needed to justify them.

## Eleventh checkpoint

[Prefix](Ratio/Prefix.lean) proves injectivity of a base-four encoding of
flag words, including the empty word. Each dictionary entry either
describes the initial vertex or appends one checked edge to an earlier
entry. Its destination, total credit and flag code must all match.
Strong induction recovers an actual graph path at every index. The
generated PrefixProof has passed those checks on 506,587 entries.

[Requests](Ratio/Requests.lean) assigns a list of outstanding prefix
requests to each suffix slot. For a suffix word w and a request (u,t),
the invariant gives either a short solution for uw or an accepting
graph path for uw with three times its credit at least t + Bill(w).
The latter can be supplied by a checked prefix path ending in a state
whose suffix coordinate suffices. At the empty suffix only, the
individual solution theorem can also pay for the **same word**.

[Slot](Ratio/Slot.lean) reconstructs a slot number by sending its two
base-64 digits through the verified network. [Refine](Ratio/Refine.lean)
checks every preimage slot and all three flag choices. A request at the
new slot is either paid, resolved at the empty suffix, or carried by
the old slot with the added flag and exact price. Thus the proof covers
every suffix word represented at a slot, even when several transitions
share the same target. [Roots](Ratio/Roots.lean) checks the initial
request for each slot and carries forward the accumulated short solutions.
Its theorem `Ratio.Band.exact_of_71` reduces the entire result to the
last such invariant. Later stages with no outstanding requests can
check the root inequalities simultaneously using packed arithmetic.

Run `python3 -B prepare.py` from this directory to generate all modules
for certificate B. This needs Python 3.9+ and a C++20 compiler. The
inputs are in the repository. [prepare.py](prepare.py) uses temporary
storage under the project's .scratch directory and caches the generated
modules under Ratio/Generated. The local hashes only support incremental
builds. All decisions in the proof are checked by Lean. The path, request
and coverage modules come from [prefixes.py](prefixes.py),
[obligations.py](obligations.py) and [chain.py](chain.py).

## Twelfth checkpoint

[check-b.sh](check-b.sh) replays all layers through the requested gap
count. It calls the generator if needed, then uses Lake's incremental
builds. The two transfer chains can run together. Staging the independent
prefix layers avoids running all 34 at once. Large proofs are split
into checkpoint files, usually with asynchronous elaboration disabled.

For example, `./check-b.sh 9` verifies the theorem
`Ratio.Band.complete9`. It covers all nonempty gap words through length
nine, including the largest group of prefix checks. The short case
still allows arbitrary P lengths. This is a useful intermediate replay
on a slower machine. A clean generation test using only the sources
listed in [prepare.py](prepare.py) reproduced all 519 generated files
byte for byte, and the second invocation reused them.

## Final checkpoint

[Final](Ratio/Final.lean) closes the proof. In certificate B, all 71
transfers check. The first 34 layers use the prefix argument and the
remaining 37 pass the direct root bound. The generated data contain
51,654,793 non-base coordinate claims and 151,901,613 payments.
These are counts of the generated witness data. Correctness follows
from the checked implications and kernel reductions on those data.
The top-level command is `./verify.sh`.

## Independent Nanoda replay

**Accepted on 19 December 2026.** The [receipt](NANODA_ACCEPTED.json)
records exit code zero for both the stock exporter and Nanoda. The
[input inventory](NANODA_INPUT.json) lists 244,261 declarations including
dependencies. This count covers a different set from the 232,324 local
declarations in the Lean audit. The 1,654,829,578 bytes delivered to
Nanoda matched the saved export. The run took 5 hours 13 minutes including
export. The maximum resident set recorded across the child processes was
about 7.8 GiB on this Mac. A post-run check repeated the controls and
recomputed the digest and inventory.

On a fresh checkout, after `./verify.sh`, run `python3 -B nanoda.py`
here with the release
toolchain's `leanexport` and `nanoda_bin`. This separate, long-running
check uses one Nanoda worker. It does not require modifying Lean or
Nanoda. The [runner](nanoda.py) and [configuration](nanoda.json) export
the transitive dependencies of **Ratio.twoThirds and Ratio.t13** from
Ratio.Final. Unrelated declarations in the library are outside this
second check. A true equality must pass. Replacing its proof with its
type must fail, and using an extra axiom must fail.

The runner streams a single export to Nanoda while saving the bytes in
`../.scratch/nanoda/`. It also checks the root names, the type of
`Ratio.twoThirds`, and the axiom and quotient inventories. The allowed
axioms are exactly propext, Classical.choice and Quot.sound.

* `status.json` shows the phase, process IDs, last update and bytes
  delivered. Byte counts measure input delivery, not proof progress.
* `ratio.ndjson.part` is incomplete. After a successful export,
  `ratio.ndjson` can be reused with `python3 -B nanoda.py --replay`.
  Replaying restarts checking from the beginning. Preserve the logs
  before a retry. The directory lock prevents concurrent runs.
* `nanoda.log` contains checker diagnostics. Silence is insufficient for
  acceptance. Require `accepted.json`, which records the exit code,
  matching stream and file hashes, both theorem IDs and the controls.

Use a single invocation. A guard refuses to overwrite a completed
acceptance receipt. To make another run on the same machine, preserve the
old run directory separately first. A partial replay or a live process
supplies no second-kernel verdict.

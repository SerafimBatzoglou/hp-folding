# Lean certification of the 69/200 theorem

**Proved in Lean 4 on 21 December 2026.** For every finite Boolean
word, [SquareFold.beyond_one_third](SquareFold/FinalTheorem.lean)
gives a deterministic polynomial-time folding algorithm on the square
grid. Its score is at least ⌈69 OPT / 200⌉, counting nonconsecutive H–H
contacts with both ends free. There are no hypotheses on the input.

* [The final verification record](VERIFICATION.md) includes the proof
  revision, the audit results and the successful fresh-kernel replay
  on 22 December 2026.
* [Independent verification with Nanoda](NANODA.md) passed on 23 December
  2026. The [joint audit](NANODA_RESULT.json) confirmed all 191,513
  declarations across the six exported roots.
* [The statement](SquareFold/PublicStatement.lean) defines legal walks,
  score, a maximizer over all walks and the exact ceiling. True denotes H.
* [The named function](SquareFold/Algorithm.lean) and
  [its correctness theorem](SquareFold/FinalTheorem.lean) use the same
  binary tape function. [The output reader](SquareFold/PublicDecode.lean)
  recovers each site from the three-bit directions.
* [The closing argument](#the-unrestricted-theorem) explains the final
  joins and the algorithmic difference from [the paper](../paper/square-hp.tex).
  The [coverage ledger](PROGRESS.md) gives the exact module endpoints.
* [The independent audit](AuditTheorem.lean) writes the four moves and
  the clock condition explicitly. It rejects any axiom outside the standard
  set. [STATUS](../STATUS.md) holds the current handoff.

This is a proof of the theorem. The archived Python implementation and
the speed of Lean's own evaluator are outside the formal guarantee.

## Rebuild

Use the repository checkout with both SquareFold and HPSquare intact.
The relative Lake dependency is part of the same Git revision. Run here
with the pinned Lean 4.36.0 toolchain and a fresh copy of the committed
manifest. The existing package lock includes the private repository
containing the CubicHP machine library.

~~~sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
export LEAN_NUM_THREADS=1
python3 audit_reports.py
lake env lean -DautoImplicit=false -DwarningAsError=true -M8192 AuditPublic.lean
lake env lean -DautoImplicit=false -DwarningAsError=true -M8192 AuditTheorem.lean
lake env leanchecker --fresh -v SquareFold
~~~

[audit_reports.py](audit_reports.py) runs Lean on [Audit](Audit.lean)
and checks the name and transitive axioms of each requested declaration.
The log must have exactly one report for every request in order, ending
with the unrestricted theorem. This is an additional diagnostic.
The separate [Lean audit](AuditTheorem.lean) enforces the allowlist on
the final declarations within Lean itself. The Python script requires
Python 3.10 or newer.

Warnings are errors and implicit variable creation is disabled.
Compilation checks each declaration, including the proofs of the
computational lemmas as they are added. Each milestone must be auditable
with only the standard Lean axioms of propositional extensionality,
classical choice and quotient soundness. A record of an earlier run
of an external verifier is not a proof term.

## Original proof obligations and chronological record

The following entries record intermediate results as they were obtained.
The [closing argument](#the-unrestricted-theorem) supersedes earlier
statements of open obligations.

1. The hard guarantee concerns the unrestricted model in
   [SquareHP.Model](../../HPSquare/Lean/SquareHP/Model.lean).
   A fold is an injection into pairs of integers. Each step is axial
   of unit length. A contact uses two H sites, separated by more than
   one index, at lattice distance one. Compare the resulting score
   against every legal walk, including when the optimum is zero.
2. Prove the endpoint bound, site selection, all integer rounding and
   the division into three ranges. None of these steps may query
   the optimum when constructing the fold.
3. Prove the interval and unit drawing algorithms physically legal and
   verify their local credit rules by finite-state induction. Derive the
   two product inequalities and the large-population contradiction.
4. Prove the universal order and spacing tests and the intermediate
   integer exclusions in Lean. The 292 requests, prefix classes and
   profile tables require coverage and soundness. A digest or a sample
   of walks establishes neither. Prefer proved compression of the
   search to literal expansion of billions of records.
5. Link the same algorithm to a deterministic polynomial-time machine on
   binary inputs. Existence of a good walk alone would be immediate from
   attainment of the optimum and would miss the computational theorem.
6. Check the final statement from an independent specification, audit
   the transitive axioms, and replay the closed environment in a fresh
   kernel. Keep conditional reductions distinct from completed results.

## Free ends

[Capacity](SquareFold/Capacity.lean) counts the immediate predecessor and
successor of an index separately. Missing neighbors contribute a total
of at most two over the H sites, even on a singleton. Injectivity leaves
at most two contact positions plus these missing neighbors. Every contact
has one endpoint in each index parity. The smaller parity therefore
bounds the score by twice its population plus two. At equal populations
one parity receives at most one extra. At capacities 61 and 67 the bound
improves by one more unless both parities have an H endpoint.

## First reduction and large-range arithmetic

[Selection](SquareFold/Selection.lean) sorts H sites of each parity and
takes the required prefixes. It counts contacts on a subset of the
indices of the same physical walk. This makes the restoration step an
inclusion of two finite sums. [Reduction](SquareFold/Reduction.lean)
proves that the table indexed by Fin 292 is injective, covers every
required target and never uses a special cycle after discarding an H.
It also gives the stronger small-population implication at optimum ≤56.

[Credit](SquareFold/Credit.lean) proves Lemma 7 from the marked counts,
the lower bound on the sum of run minima and the cancellation in
Corollary 9. For the two exceptional bonus types, if either short count
is large, the forced partner inequality and the square of q minus four
times that count bound the missing credit. Otherwise the product of
the two unused margins is nonnegative. [Cubic](SquareFold/Cubic.lean)
proves the elimination and all three identities in Table 3 by integer
arithmetic. The factor 100 scales the slope and 10000 scales the cubic.
[Large](SquareFold/Large.lean) connects this calculation to the actual
populations and score. The remaining geometric hypotheses are listed
as fields of Ledger. They include the two insertion comparisons in
both readings and bounds on the total directed charge.

[Statement](SquareFold/Statement.lean) defines the public target Certified.
The word uses one bit per site. The answer must decode to a square fold
using the verified binary step decoder. A separate Manhattan-distance
definition of the score counts unordered eligible pairs once and is
proved equal to the imported objective. The theorem assemble is a
**conditional** implication. It needs a single family of constructions
with proofs of Small, Middle, Drawings and Efficient. Its proof cannot
supply any one of these missing arguments.

[Fan](SquareFold/Fan.lean) proves injectivity, unit steps and the
designated contact coordinates for all lengths allowed in Section 3.1.
The two-contact path extends in both directions. For the three-contact
path the first index is zero, which is essential for injectivity.

After building, print the current theorem and assumption checks with

~~~sh
LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DwarningAsError=true -M8192 Audit.lean
~~~

The 4,096 MB Lean allocation limit used in earlier audits was reached
while loading the 11,541-job checkpoint. The larger limit only applies
to this reporting process. Resident memory also includes mapped files.

## A proved base case

[Search](SquareFold/Search.lean) tries the paper's two-turn path with
either shared site and reading direction, and its three-contact path.
It enumerates each of three parameters from zero through the word length.
For the three-contact path the offset parameter instead supplies the last
arm length minus one. Comparing actual walks dispenses with a separate
proof of the Python candidate order. There are five legal candidates per
parameter triple. A formal cost proof for the resulting algorithm is
still required.

[Hits](SquareFold/Hits.lean) transfers contacts witnessed by a competitor
to those paths. A competing contact has odd span at least three. Two
partners of one index determine a turn after sorting the indices.
Three partners of the initial index determine the three arm lengths.
The competing walk occurs only in the proof, never in the search.

[Tiny](SquareFold/Tiny.lean) proves Fan.guarantee without further
hypotheses on the word. Write v for the constructed score. If v=0,
no walk scores. If v=1, each minority site has at most one partner in
any walk. If v=2, the initial site cannot have three partners, so the
upper bound becomes twice the minority population plus one. If v≥3,
the bound of six for a minority population of at most two suffices.
This proves three eighths for that population range, even on words
of unbounded length. [Small](SquareFold/Small.lean) removes those cases
from the remaining interval proof and checks the rounding at 26.

## Reducing the interval calculation

[Bonds](SquareFold/Bonds.lean) orients H pairs from even to odd index.
The number of adjacent pairs is exactly the score plus the number of
backbone HH edges. It is bounded by the product of the populations.
[Perimeter](SquareFold/Perimeter.lean) injects the horizontal edges into
the H indices with a larger abscissa somewhere in their row. A rightmost
H in each occupied row is omitted. The same argument applied vertically
loses at least one position per occupied column. If there are n H sites,
the row count times the column count is at least n. The least integer
whose square is at least 4n thus bounds the sum of the two counts from
below. This proves the adjusted upper bound used in the small cases
even with only some backbone HH edges exposed.

[Spacing](SquareFold/Spacing.lean) enumerates selected H indices in
strictly increasing order. The wraparound gap is at least three because
of the added P sites. Consecutive ranks at distance one give distinct
actual HH edges of the word. [Window](SquareFold/Window.lean) proves
that the abstract tests cover the specific samples needed at all sizes,
including words with a large excess on the majority side.

[Compression](SquareFold/Compression.lean) reduces each positive gap to
1, 2, 3 or 4. The latter two are lower bounds for odd and even gaps.
Merging and compressing commute after compression. The true sum of a
sequence of gaps has the predicted parity, is at least the compressed
sum and equals it when the compressed sum is at most two. Consequently
a price computed from compressed data needs a numerical proof only for
lengths 6 through 52 with entries at most four. Realizability of that
price on arbitrary actual lengths remains a separate requirement.

[Projection](SquareFold/Projection.lean) proves the two single-subsequence
projections and the two-way suffix disjunction of Section 3.4. Formally
each successful pruning step exhibits a sublist of the completion with
the desired abstract predicate. This does not yet verify the predicate,
the reduction by symmetry, the implementation of the search, or its
complete coverage.

[The root implication](SquareFold.lean) contains the current outstanding
obligations in one signature. An implication with open arguments is not
a certification of the paper.

## A physical stack of rungs

[Rise](SquareFold/Rise.lean) realizes a vertical climb with one
horizontal excursion. An excursion at height zero needs a free
ray on the incoming row unless its width is zero. An excursion on
the final two rows can leave an occupied ray at the output. Taking
the height to be one, two, three or four yields the link and switch
rules in the paper. [Layer](SquareFold/Layer.lean) reflects the second
arm. [Slide](SquareFold/Slide.lean) lets the new rung move left or
right by one and proves the additional adjacencies. All arm formulas
include the anchor points and every intermediate step.

[Stack](SquareFold/Stack.lean) proves that any compatible layers
compose. Equality of heights at a proposed collision of two successive
pieces would put it on the intervening rung's row. For a collision on
the same side, the lower piece would occupy the ray promised to the
upper piece. For opposite sides, the anchors separate the two rays.
The construction includes the intermediate anchors only once.

[Loop](SquareFold/Loop.lean) and [Close](SquareFold/Close.lean) draw
both odd cap lengths, including one, and restrict the resulting cycle
to any original word that fits. The two arms keep their exact
coordinates. The final [payment lemma](SquareFold/Payment.lean)
compares a set of proposed contacts with the exact score of the
returned fold. Each pair of times needs H witnesses in the original
word, geometric adjacency, and separation of at least two along each
circular arc. Sorting the times of every actual contact covers those
claims even if the word boundary falls between the two sites.

These constructions provide a geometric interface. They do not yet
certify that every schedule used in the paper can be built and scored
from it, or that the required schedules exist for every instance.

For a clean replay of the current import closure use

~~~sh
LEAN_NUM_THREADS=1 lake env leanchecker --fresh SquareFold
~~~

The ordinary multi-module invocation without --fresh crashed in
replayFromImports while locating a module on this Mac. The fresh
single-root invocation succeeded on the checkpoint through Window,
including all its imports, in 298 seconds with 3.87 GB peak resident
memory. That replay predates Compression, Projection and the rung
construction. A second single-worker fresh replay passed for commit
58d2eee including those modules in 306 seconds with 3.87 GB peak
resident memory. The scoring modules below were added after that
replay. A successful replay of a conditional implication does not
close its arguments.

## Counting contacts in a stack

[CreditStack](SquareFold/CreditStack.lean) uses a set of ordered time
pairs. A layer can charge pairs on the two pieces of the word already
drawn. Each charge needs marked H endpoints, sufficient separation on
both arcs and unit grid distance. It cannot be the opening rung.
When a second layer is joined to the first one, its times move by the
length of the first left arm. Its geometry is translated by the
position of the intervening left anchor. Its new pairs use at least one
strictly interior site, while every pair on the old layer uses only
the two old arm intervals. Thus the two sets are disjoint.

[Collect](SquareFold/Collect.lean) credits the opening rung of the
whole stack once and the ending rung of each piece once, omitting
the corresponding unit cap. [Bonuses](SquareFold/Bonuses.lean) proves
the amounts on slides and switches. The proofs work when either or
both arms of a short switch have unit length.

[Hook](SquareFold/Hook.lean) combines a height-one excursion with
a height-three rise. The marked intermediate site lies one row above
the old endpoint. Two such sites are themselves adjacent. This gives
one bonus with one hook, three with two.

[Partners](SquareFold/Partners.lean) gives a decomposition of the
second-partner move with the same contact prices as the manuscript.
Use a rise on the two arms with advances d−2 and v, stopping at the
first partner. In the even case, the partner ray is available if v is
two, its input ray was clear, or both rises can use height four.
The odd case uses height three. Perform a slide with advances two and
the final even partner separation. Deliberately discard *all* credit
on the first layer because the site opposite the first partner need
not be an H. The bonus of the slide now joins the first partner to the
intended H. The slide's terminal rung joins that H to the second
partner, subject to the usual cap deduction. The reflection follows
the same argument.

These are local and compositional results. A complete proof still
needs a search that selects these moves from actual indices and
the global coverage arguments for its value.

## Compiling a schedule

[Schedule](SquareFold/Schedule.lean) compiles any nonempty sequence of
compatible segments. Each segment takes a pair of available rays, spends
part of the inward arc and specifies what remains free. Translating the
labels by its left advance puts the inner segment's origin at the
new left endpoint. The compiler adds all prices. Its score theorem
closes the caps once, pays the opening rung if eligible and restores
the H labels that were omitted from the input sample.

[Moves](SquareFold/Moves.lean) constructs such segments from each move.
A move can give up a ray that it has cleared. Any further use of a
ray must follow from the retained promises. In [Example](SquareFold/Example.lean)
the word HPHPHPPHPHPH uses an ordinary even link and a right slide.
The returned walk has at least four contacts by the general theorem.
Lean also computes its twelve coordinates and verifies the exact list
of eligible pairs by a second enumeration using Manhattan distance.
They are (0,11), (2,9), (4,7) and (4,9). These equalities use kernel
reduction. This regression checks one schedule, without asserting that
a schedule has already been found for every spacing pattern.

## From compressed ranks to physical folds

[Distance](SquareFold/Distance.lean) defines the clockwise distance
between two ranks by sums of successive gaps. Before the seam, the
prefix sum telescopes to a difference of selected indices. With the
last gap included it equals the padded period. Thus the distance from
a chosen cut to any rank is precisely the time of the corresponding
original H. Replacing each short symbol by its physical gap can only
increase an ordered difference. It preserves parity and preserves the
difference exactly whenever its short value is at most two.

[Rules](SquareFold/Rules.lean) specifies all eleven local possibilities
and their guards, mask updates and bonuses. Two auxiliary ranks let
the same record describe intermediate H sites for hooks and second
partners. [Transfer](SquareFold/Transfer.lean) proves that the guards
survive stretching. For a second partner, for example, a first length
of two stays two, a promised ray is available by induction, and an
opposite advance of at least six cannot decrease. The true output
always supplies the rays promised by the test. It is safe to keep
only those promises.

[Build](SquareFold/Build.lean) calls the physical constructors on the
actual advances and proves that all prices agree. [Script](SquareFold/Script.lean)
checks a list of moves on ranks, requiring the next two ranks to lie
strictly between the present ones. Its interpreter maintains that
the remaining arc is precisely the difference of the current times.
Subtracting the left advance from all label times preserves that
invariant and supplies the marked sites for the next move.

[Plan](SquareFold/Plan.lean) closes the two caps, using the opposite
clockwise distance for the outside cap. Its score theorem applies to
any nonempty accepted plan on any subset of H sites in a physical
word. [Interval](SquareFold/Interval.lean) tries all required
populations. For every choice of proposed plans it proves the
corresponding prediction on actual words. An absent or rejected plan
predicts zero. Consequently the implication from_plans in the
[root module](SquareFold.lean) has no physical interval realization
hypothesis. The finite lower bound on the selected plans, the middle
and large cases, and polynomial time are still required. In particular
an arbitrary function proposing plans comes with no time guarantee.

## Finding a plan

[RankSearch](SquareFold/RankSearch.lean) maximizes over rules, new
rungs and auxiliary ranks. Before trying the latter it rejects rank
pairs outside the open inward interval. [Recurrence](SquareFold/Recurrence.lean)
stores a valid continuation for both endpoints and every incoming
mask. A nonempty path is preferred to an empty one on a tie. This
matters if a last unit cap earns zero but the exterior cap earns one.
A competing path decomposes into one of the attempted moves followed
by a suffix. If the stored suffix attains the maximum, the attempted
move cannot do worse than this competing path.

[Cache](SquareFold/Cache.lean) proves that retrieving an entry from the
two rank arrays and four ray states reproduces the entry exactly.
[Depth](SquareFold/Depth.lean) counts ranks whose times lie in the closed
interval. Each inward move loses at least the two old endpoints. Hence
at most (n−2)/2 updates are needed. The table lookup functions are
returned in a structure to keep construction outside the lookup after
compiler arity expansion. This is a reference implementation. It tries
both auxiliary ranks even if a move does not inspect them, so it is
expensive on larger samples.

[Choose](SquareFold/Choose.lean) tries every cut and opening endpoint.
The theorem dominates compares the chosen price with *any* accepted
plan on the same list. Consequently one short plan per required
pattern is enough to prove the remaining numerical hypothesis
Search.Witnesses in from_witnesses. [Five](SquareFold/Five.lean)
derives a score of at least five on the earlier twelve-letter example
by giving the search two consecutive right slides as its competitor.
The certificate verifies both the actual sampled spacings and the
predicted price. The test does not require the kernel to execute
the optimizer. An evaluation of the search on that sample also found
the two slides, with contacts (0,11), (2,9), (2,11), (4,7) and (4,9)
under the independent enumeration.

## All spacings for three minority H sites

[Arc](SquareFold/Arc.lean) proves that the parity of a circular distance
is determined by its two colors. Each gap is positive, so that distance
is at least the number of intervening steps in rank order. Distance one
therefore requires adjacent ranks and a marked gap.

Choose four ranks in clockwise order a,x,y,b. Require a and b to
have opposite colors, and likewise x and y. Use the outer rung (a,b)
and inner rung (x,y). [Quad](SquareFold/Quad.lean) proves the following
rule. When a and x agree in color, a slide gives three contacts before
deductions. Otherwise a switch gives four. In both cases a marked unit
cap costs one. With a switch, a marked unit arm also costs one. List
the possible deductions by their starting ranks, omitting any arc
whose endpoints are not successive in rank order.

[Pair](SquareFold/Pair.lean) accepts either of two certificates.

* A single quadruple keeps three contacts after deducting its entire
  list of possible losses.
* For n equal to six or seven, two quadruples have combined value
  at least n+1 before deductions and the concatenated lists have
  no repeated rank. If u gaps are marked, the two **alternative**
  drawings keep at least n+1−u contacts in total. The occupancy bound
  gives 2·need+u ≤ n+2. Thus at least one drawing attains need.
  The algorithm uses only one drawing.

Choose the three ranks of the minority sites in increasing order.
This parametrizes all colorings in question. There are 20, 35 and
56 cases at lengths six, seven and eight. [Triples](SquareFold/Triples.lean)
supplies 90 single and 21 paired certificates. The three checks
quantify over all increasing triples of the corresponding rank type
and are proved by kernel reduction. No enumeration of the spacings
is needed. [Three](SquareFold/Three.lean) restores the actual word and
proves the three-eighths score comparison against any legal walk for
minority population at most three. The larger population and both
endpoints are unrestricted. This closes the first part of the paper's
small-population argument. It does not establish the required time bound.

To reproduce the table and run a separate physical regression from
this directory, use

~~~sh
python3 three.py | diff - SquareFold/Triples.lean
python3 replay_three.py
~~~

The second program reads the quadruples from Lean, constructs the
rings and counts grid neighbors directly. It checks all 20,094 valid
short spacing assignments and 21,884 drawings, including abstract
circles without enough space for padding. Neither Python program is
a trusted part of the proof.

## Four to six minority H sites

[Marked](SquareFold/Marked.lean) records two lists of ranks. A mark on
the first forces the gap after that rank to be one. A mark on the
second forbids one. Uninspected gaps retain both possibilities subject
to parity. An arc between different ranks is known to be nonunit if it
skips a rank or begins at a forbidden unit. It is known to be unit only
between consecutive ranks with an explicit positive mark.

[PartialStep](SquareFold/PartialStep.lean) proves a conservative
two-state version of the interval rules. An ordinary even link
preserves the clear state. A three-row rise needs two long odd arms
and restores both rays. A slide requires the clear state, earns one
bonus and promises nothing. A switch is available if the state is
clear or both arms are known units. It promises clearance only in
the latter case and pays one bonus per known long arm.
[PartialPath](SquareFold/PartialPath.lean) verifies all the moves in
sequence and takes a rung credit only on a known nonunit arc. The
opening rung uses the opposite arc. The resulting lower bound holds
for every completion.

[Decision](SquareFold/Decision.lean) proves the rule for exposing one
gap. Every actual spacing satisfies one of the two branches. At a leaf
count only distinct exposed unit gaps toward the occupancy adjustment.
A discarded branch must have forced all gaps to be units, contradicting
the seam. [Book](SquareFold/Book.lean) supplies the analogous proof for
the two possible colors at the last undecided rank. A branch with too
few ranks for the remaining minority count is impossible. With the
count exhausted the assignments on all remaining ranks are forced.
[Join](SquareFold/Join.lean) combines independently checked subtrees
using the very same two-color split.

[SmallBooks](SquareFold/SmallBooks.lean) applies this argument to all
nine combinations of minority population and retained excess. The
counts below include every rotation. Proofs use kernel reduction on
the data in the Cases modules. No path or table hash is trusted.

| Minority H sites | Color orders | Binary spacing splits | Successful leaves |
|---:|---:|---:|---:|
| 4 | 406 | 203 | 609 |
| 5 | 1,506 | 2,038 | 3,544 |
| 6 | 5,643 | 10,026 | 15,669 |
| Total | 7,555 | 12,267 | 19,822 |

The declarations are generated deterministically. Reproduce an
individual file from the Lean directory with, for example,

~~~sh
python3 interval_books.py 6 1
LEAN_NUM_THREADS=2 lake build SquareFold.Cases6_1
python3 replay_books.py
~~~

The last command reads all nine Lean files, independently draws each
path for three completions, and recounts nonconsecutive contacts from
coordinates. The shortest completion of six leaves would have been
all-unit. There a free gap is set to three to satisfy the nonunit
condition. The separate test covers 59,466 physical drawings. Only the
Lean proof covers all spacings and lengths.

The initial attempts to compile the largest two tables in single
declarations hit elaboration limits. The generated proof now joins
small checked parts. On this machine the largest resulting module
built in 21 seconds with about 1.8 GB peak resident memory. To bound
peak memory on a clean build, build the individual Cases modules
one at a time before building the root. The checker has no dependence
on the order of the builds.

## Rotations and the balanced cases

[Rotate](SquareFold/Rotate.lean) proves that rotating the gap sequence
takes every directed arc to one of the same length. In particular the
gap formerly crossing the end is handled by exactly the same rule as
every other gap. [Transport](SquareFold/Transport.lean) renames each
rank, including both auxiliaries of every move, and proves equality
of the guard results and the prices.

[Orbit](SquareFold/Orbit.lean) treats a coloring as a binary integer
with rank zero least significant. If any counterexample exists, one
has minimum key. A strict decrease by rotation contradicts minimality
since the plan could be transported back. For a partly specified
coloring the known ones give a lower bound on the key. Assigning one
to every unassigned bit gives an upper bound, or keep these bits zero
if the entire prescribed number of ones was already used. Rotate
the upper completion. If its key is below the lower bound before
rotation, no completion of the prefix can be minimal.

[Neck](SquareFold/Neck.lean) checks this comparison at every pruned
node and checks the full spacing books on the remaining representatives.
Equal keys do not permit pruning. For these balanced samples the target
does not decrease with the number of marked gaps.

| Minority | Balanced orders | Representatives | Pruned prefixes | Paths |
|---:|---:|---:|---:|---:|
| 7 | 3,432 | 246 | 461 | 605 |
| 8 | 12,870 | 810 | 1,373 | 1,784 |
| 9 | 48,620 | 2,704 | 4,350 | 7,453 |

The independent replay enumerates the rotations of every balanced
order at these sizes, compares the set of representatives exactly,
then draws three completions per path. There are 88,992 drawings in
this check across sizes four through nine. To reproduce the last table
and run the checks, from this directory use

~~~sh
python3 necklaces.py 9
LEAN_NUM_THREADS=2 lake build SquareFold.Balanced9
python3 replay_books.py
~~~

[Frontier](SquareFold/Frontier.lean) proves the unconditional score
guarantee through nine and an absolute guarantee of eight for any
larger minority population. [Thresholds](SquareFold/Thresholds.lean)
proves that if the score target stays unchanged when the sample size
increases, the already tried smaller sample suffices. This avoids
separate certificates at 11, 15, 19 and 23. The current root
from_thresholds still requires the remaining short calculations,
the middle exclusion, the large geometric estimates and a machine
time proof. The latest fresh kernel replay passed through the
six-minority theorem at 77f58a2 in 330 seconds with 3.89 GB peak
resident memory. The rotation proof and subsequent additions passed
the normal build and axiom checks after that replay.

## Reusing plans on projected orders

[Merge](SquareFold/Merge.lean) keeps a strictly increasing list of at
least two selected ranks and replaces each gap by the distance to the
next retained rank. Prefix sums telescope, the last gap recovers the
full period and each earlier distance stays unchanged. The original
period exceeds the number of ranks since at least one gap is nonunit.
Hence the merged gaps cannot all be unit. [Subword](SquareFold/Subword.lean)
transports a schedule, including all auxiliary marks, from any such
subsequence back to the original order. It keeps the target of the
full sample. The retained colors may be unbalanced and interchanging
their names has no effect on the local tests.

[Suffix](SquareFold/Suffix.lean) counts the undecided low ranks by color.
Keep all remaining ranks of one color, or apply a disjunction. With
a zeros and b ones, if at least j ones follow the ith zero, keep i
zeros followed by j ones. Otherwise keep b−j+1 ones followed by a−i+1
zeros. The checker requires a proof for each alternative. Both orders
then include the entire already fixed part. [DualOrder](SquareFold/DualOrder.lean)
adds color exchange to the minimum-rotation test on balanced samples.

[Pruning](SquareFold/Pruning.lean) checks these reductions at the nodes
of the color tree. [Region](SquareFold/Region.lean) permits a separate
proof for an exceptional order after all its bits are fixed. The
[ten-site table](SquareFold/Projected10.lean) has one such hypothesis.
The ordinary checker verified 5,445 paths. To regenerate the table from
the Lean directory run

~~~sh
mkdir -p ../.scratch
clang++ -std=c++17 -O3 -Wall -Wextra -Werror paths.cpp -o ../.scratch/paths
python3 projected.py 10 --budget 8
LEAN_NUM_THREADS=2 lake build SquareFold.Projected10
~~~

The generator first tries splits that settle one or both branches
immediately. The budget limits speculative projection attempts. It
does not allow branches to be omitted in a proof. The Lean declarations
state exactly which positions and counts each proof covers.

## A separate test for short rays

[Band](SquareFold/Band.lean) associates three lengths to an arc. The
first is its lower length, the second tests whether the length is
forced to stay short, and the third is the actual length. Use (2,4)
for an uninspected even gap, (2,2) or (4,4) after inspecting it, and
(1,1) or (3,3) for each inspected odd gap. The first length is a
lower bound of the correct parity and is exact up to one. The second
is at least the first and is exact up to two. These assertions are
closed under addition, so they hold for every directed arc.

[RayCheck](SquareFold/RayCheck.lean) verifies the same schedule on
both test sequences. Strict order, parity and all contact credits
transfer from the first. Every ray promised by the second run is
available at actual length. For example, a link restores a spent
ray if the second advance is two. In that case the actual advance
must equal two as well. If an actual swap needs a ray because an
advance exceeds one, the second run also needs it. The corresponding
threshold for a slide is two. Induction gives the full script with
the same price as the first test. This argument covers links, the
low and high straight moves, swaps and both directions of slide.

[Refinement](SquareFold/Refinement.lean) checks the branches for gap
lengths one and two. In the last order of [Ten](SquareFold/Ten.lean),
the eight odd gaps are 3–8, 12 and 19, numbering from zero. The
ordinary paths handle every branch except when 3–8 are all unit
and 12 and 19 are both longer. Then use the first path when gap
zero is two, the second when only the next test finds a two, and
the high move path when both gaps exceed two. The two-run theorem
allows arbitrary remaining lengths. This closes the hypothesis of
Projected10. With ten of each parity the score is at least nine.
At eleven the competitor is bounded by 24, and three eighths of
24 is still nine. The root from_twelve uses this fact.

## Compact path tables and physical audit

[Packed](SquareFold/Packed.lean) stores one natural number per path.
A ticket is a postorder list. Zero proposes the all-unit exclusion.
A value from one to 63 combines the last two proposals by testing
the gap at rank one less than the value. For a larger value subtract
64. The low five bits specify the tail length, followed by two
six-bit starting ranks. Each move has a two-bit tag and two six-bit
ranks. Only the witness is encoded. All guards, spacings, prices,
case splits and completeness tests still go through the earlier
theorems. No correctness assumption about encoding or decoding enters
the result. [Compact12](SquareFold/Compact12.lean) verified 9,228
paths. [Twelve](SquareFold/Twelve.lean) obtains ten contacts for any
word with at least twelve H sites of each parity. At minority count
thirteen, even an upper bound of 28 on the competitor suffices for
the requested 69/200.

[Independent replay](replay_projected.py) parses the printed tables.
It checks disjointness of the regions, counts the completions,
recomputes the strict rotation or complement inequalities, and draws
three completions of every path. In orbit mode it enumerates the
surviving balanced orders, finds the least per orbit independently
and verifies that the sizes of these disjoint orbits sum to the full
binomial count. It embeds a projected word by greedy matching, sums
the physical gaps and draws a lifted path on every representative.
It checks injectivity, unit steps and H contacts from the coordinates.
For the exceptional ten-minority order it also tries all 1,024
combinations of eight unit bits and two even tests. The diagnostics
sample lengths. Universality comes from the Lean proofs.

| Minority | Balanced orders | Representatives | Paths | Drawings |
|---:|---:|---:|---:|---:|
| 10 | 184,756 | 4,654 | 5,456 | 22,046 |
| 12 | 2,704,156 | 56,450 | 9,228 | 84,134 |

~~~sh
python3 projected.py 12 --budget 8 --packed
LEAN_NUM_THREADS=2 lake build SquareFold.Twelve
python3 replay_projected.py 10 12 --orbits
~~~

The original expanded twelve-minority version built in 52 seconds
at 2.36 GB peak resident memory. The compact one took 57 seconds
at 1.74 GB in a separate run. The fresh single-worker kernel replay
of the earlier root at eb0c7b8 passed in 414 seconds with 3.90 GB
peak resident memory.

### Thirteen

[Compact13](SquareFold/Compact13.lean) checks 40,563 ordinary paths
with one residual order. [Complete13](SquareFold/Complete13.lean)
adds ten ordinary paths and three paths requiring the separate ray
promises. The exceptional pattern has unit gaps at ranks 4–11 and
long odd gaps at 16 and 25. Inspect gaps zero and one in order,
stopping at the first two. With neither short, a height-four step
restores both rays. [Thirteen](SquareFold/Thirteen.lean) proves
eleven contacts with thirteen H's on each parity. This gives three
eighths through thirteen, and 69/200 through fourteen since even the
upper bound 30 needs only eleven contacts.

The independent replay checked 325,994 drawings and all 200,170
symmetry classes of the 10,400,600 balanced orders. This includes
all 4,096 combinations of the ten odd tests and two even tests on
the residual order. The Lean table and refinement built in 267
seconds at 2.68 GB peak resident memory.

~~~sh
clang++ -std=c++17 -O3 -Wall -Wextra -Werror paths.cpp -o ../.scratch/paths
python3 projected.py 13 --budget 6 --packed
python3 refine_rows.py 13
LEAN_NUM_THREADS=2 lake build SquareFold.Thirteen
python3 replay_projected.py 13 --orbits
~~~

## An exact numerical split of the middle range

[FiniteCut](SquareFold/FiniteCut.lean) uses the two inequalities of
[DIRECT §2](../DIRECT.md) at the integer threshold. Write W for the
required score, T = 2W−1 and m for the smaller selected population.
If the score is smaller than W, replacing the actual coefficient by
T only weakens the inequalities. Write

~~~text
j = NL + 2m − Tb − (T−2b)a
v = 2(L+2b−T)a − 4b²
96j ≤ 448u − 7u²                 v ≤ 4u .
~~~

The first inequality gives j ≤ 74 by completing the square about 32.
When m ≥ 38 and T² ≤ 2NL, we must have 2b ≤ T. Otherwise replacing
a by b decreases j and the value at a = b is at least 2m.

For fixed b with 2b < T, the smallest a allowed by j ≤ 74 is

~~~text
x = floor((NL+2m−Tb−75)/(T−2b)) + 1 .
~~~

When 5T ≤ 7L and 2b ≥ L, both v and 3j+v are nondecreasing in a.
Hence 96(3j+v) at x cannot exceed three times the maximum of
576u−7u² over integers u ≥ v(x)/4. That maximum occurs at the larger
of 41 and the ceiling of v(x)/4. A failed comparison excludes the
entire count b.

To finish without looping over every larger b, put s = 2b, d = T−s
and A = 2(L−d). Under these same hypotheses A is positive and
0 ≤ 3d ≤ A. Completing the square gives 3(j−124)+4u < 0, so

~~~text
0 > A(j−124)+dv
  = (2(NL+2m−124)−Ts)(L+s−T) − s²(T−s).
~~~

This cubic no longer contains a or u. Expand at the first remaining
s. Nonnegative coefficients contradict the strict inequality for
every larger s as well. The verifier tries this test and, as needed,
up to five individual b values starting at the ceiling of L/2.

[FiniteIndex](SquareFold/FiniteIndex.lean) checks both assignments
of the populations. Exactly 122 of 292 requests pass. [MiddleBridge](SquareFold/MiddleBridge.lean)
connects these checks to the actual sizes of the selected sets and
their paid score, conditional on the common drawing inequalities.

[MiddleSharp](SquareFold/MiddleSharp.lean) certifies that every other
request has a feasible integer tuple even with the unit bounds,
u ≤ 2m and v ≤ 4L. It suffices to try the first two b values and
the least feasible a for each. Thus the remaining 170 need information
beyond these two inequalities. The tuples make no claim of realizability
by a physical word. [audit_middle.py](audit_middle.py) independently
enumerates a and b, maximizes the first bound in u, and compares the
entire set of surviving indices with Lean.

~~~sh
LEAN_NUM_THREADS=2 lake build
python3 audit_middle.py
~~~

## The flag comparison

For the next 34 requests [FlagBridge](SquareFold/FlagBridge.lean)
adds to the drawing ledger the incidence bound p ≤ L and the
strict-alignment flag inequality from the manuscript. These are
still hypotheses about the drawings. The following numerical
implication is proved for arbitrary integer data satisfying them.

[FlagScreen](SquareFold/FlagScreen.lean) uses the same cubic test
for the tail of b. At any smaller b the first score inequality
bounds a below as before, and D ≤ 4L bounds it above. Writing
J = NL+2ab−T(a+b), the largest possible u is at most

~~~text
U = floor((224 + floor(sqrt(224²−672(J+2m))))/7).
~~~

In the flag test increasing u makes the cost condition easier
and increases K = 2u−J. Use U and enumerate the larger flag count
i up to the positive root of i(i−3) ≤ K, omitting the remaining
upper bounds. For the smaller count z only 0 ≤ z ≤ i matters.
For any B in this interval argument,

~~~text
max(0,B−i) max(0,B−z) = max(0,B−i) (B−z).
~~~

Indeed, when the first factor is positive so is the second.
Thus each of the two cost expressions under the minimum is affine
in z. Both must be positive throughout if both are positive at zero
and i. [Flags](SquareFold/Flags.lean) proves this endpoint test and
[FlagTable](SquareFold/FlagTable.lean) checks the 34 requests.

[Inventory](SquareFold/Inventory.lean) spells out the initial tests
through the flag, incidence and coarse credit inequalities before
the marked-unit profile tables. [Survivors](SquareFold/Survivors.lean)
checks an explicit integer tuple at each of the remaining 136
requests. These also meet the two directional quadratic tests at an
evenly split edge count. The keys are checked against the complement
of the other two groups. As before, these are numerical possibilities
only. The generator uses direct loops over both flag counts.

~~~sh
python3 inventories.py
LEAN_NUM_THREADS=2 lake build SquareFold.Survivors SquareFold.FlagBridge
~~~

## A stronger estimate for a directed reading

The notation here follows the manuscript's matrix of marked edges.
Let f and g count fully marked doubles, c and d short first-only
units, i and j second-only units and A and B long first-only units.
The total number of marks on each side is q. Write r = q−f, s = q−g,
v = q−2f and w = q−2g.

[MixedEdges](SquareFold/MixedEdges.lean) uses a constraint supplied
by the same edge matrix as the full profile test. If z counts
second–second edges and h counts paired mixed edges, then z+h ≤ f+i
and g+j−z−h ≤ A. Hence g+j ≤ f+i+A. Interchange the sides to get the
other inequality. Substituting the totals gives

~~~text
2(c+j) ≤ v+w                 2(d+i) ≤ v+w .
~~~

Also c+i ≤ v and d+j ≤ w. When 2c ≤ v and 2d ≤ w, expanding
(v−2c)(w−2d) ≥ 0 gives 2(cj+di) ≤ vw. Otherwise the four constraints
force 2i ≤ v and 2j ≤ w, and the same calculation applies to i,j.
This proves 2(rs+fg−cj−di) ≥ q².

[HalfPrice](SquareFold/HalfPrice.lean) controls the subtractions
for openings. Let n and m be the two long-entry fully marked counts.
Thus d ≤ A+n and c ≤ B+m. With q ≥ 2,

~~~text
3(d+A) ≤ 4(A(g+d)+nd) + 2AB + 3j .
~~~

Indeed (A+n)d ≥ d² ≥ d. For g ≥ 1 or B ≥ 2 the remaining terms
pay for A. For d ≥ 2, use half of 4(A+n)d against d and the other
half against A. Otherwise g = 0, d and B are each zero or one.
Substitution in 2 ≤ d+j+B and A ≤ d+j+B proves all four cases.
Add the result with sides exchanged. If S denotes the protected
second-credit term excluding fg, this gives

~~~text
3(c+d+A+B) ≤ 4S + 3(i+j) .
~~~

Take the first term of the maximum in the manuscript's G₀, replace
the opening minimum by the larger min(f,g) and drop the positive
part on the second credit. Since z+(i−z)₊+(j−z)₊ ≥ max(i,j), combining
the last two displays with 2 min(f,g) ≤ f+g gives **2G₀ ≥ q²−3q**.
At zero and one use the product estimate, nonnegative credits and
integrality directly. [Directional](SquareFold/Directional.lean)
includes the full formula for G₀ and its comparison with this bound.

For two complementary readings q+r = u, the insertion inequalities
give q²−3q ≤ 12u−3(J+2m) and the same for r, where m now denotes
the smaller population. Adding them and completing the square gives
(u−27)² ≤ 729−12(J+2m). If the upper endpoint fails when tested
at the ceiling of half its value, decrease it by one. One direction
must have at least that many edges. The quadratic is increasing at
all such candidate endpoints. [DirectedTable](SquareFold/DirectedTable.lean)
and [DirectedLedger](SquareFold/DirectedLedger.lean) use this upper
bound in the flag test for thirteen more requests. [Remaining](SquareFold/Remaining.lean)
exhibits numerical witnesses for 123 under the stronger scalar tests.
Full profile realizability is a separate issue.

The diagnostic [audit_matrix.py](audit_matrix.py) compares the lower
bound with the manuscript's scalar formula on 218,154 relaxed profiles
through q = 12. It checks the eleven positive-count minima published
in the manuscript and the zero case. Reproduce with

~~~sh
python3 audit_matrix.py
python3 inventories.py --directed
LEAN_NUM_THREADS=2 lake build SquareFold.Remaining SquareFold.DirectedBridge
~~~

## From selected indices to the product bounds

[GroupSites](SquareFold/GroupSites.lean) processes a finite set of
integer sites from greatest to least. Pair the largest with its
predecessor at distance two if present. Otherwise take a singleton.
Equivalently x starts a double exactly when x and x+2 are present
and x+2 does not start one. Thus the first sites of doubles meet
every spacing-two edge. Any matching in the opposite direction sends
each pair to one of these sites, injectively since the pairs are
disjoint. [ReverseUnits](SquareFold/ReverseUnits.lean) applies the
argument in both directions to get equal counts. At most half the
sites start doubles.

[ArmCoordinates](SquareFold/ArmCoordinates.lean) assigns an X site
at index x the coordinate x and a Y site at y the coordinate −1−y.
The coordinates are opposite just when y+1 = x. For the reverse
reading take −x and y−1. The two directed edge counts thus sum to
the number of selected backbone edges between the two arms, including
the end sites with no cyclic adjacency added.

[Classes](SquareFold/Classes.lean) counts the two marks of a fully
marked double separately in the total q. A short first-only mark
at x has a predecessor at x−2, so it must start a double. The other
arm must lack −x−2, since otherwise the second site at x+2 would
also be marked. Negating x therefore gives a distinct long first
mark in the other reading arm. This proves the forced-entry bounds.

[EdgeMatrix](SquareFold/EdgeMatrix.lean) partitions marked second
sites into second–second edges, paired mixed edges, and the rest.
An edge from a second site at x to a double start at −x implies the
mate from −x+2 to x−2. This correspondence is involutive. The
remaining mixed edges inject into marked opposite singletons, which
have long entries by the grouping rule. These counts give the matrix
used in the directed estimate. [AsReading](SquareFold/AsReading.lean)
also recovers the original large-range credit comparison.

[Isolation](SquareFold/Isolation.lean) projects backbone edges to
either arm to bound the number of nonisolated sites. [Products](SquareFold/Products.lean)
sets both edge counts, both credits, the arm counts and the number
of units directly from the selected sites. The remaining drawing
bounds concern the two isolated-run lists, the unmarked insertion
comparison, both marked insertion comparisons, the fixed-center
inequality and, where needed, the flag comparison. The ledger uses
zero for the disposable nonnegative adjustment and min(u,L) for
the permitted incidence upper bound.

[ProductBridge](SquareFold/ProductBridge.lean) names the arm with
more units first, breaking ties in favor of the selected smaller
parity. For middle requests already met by a returned drawing there
is no need for further comparisons. The conditional theorem
from_products uses the shared drawing bounds at the other 169
requests as needed and at every large population. It still requires
the short thresholds, the remaining 123 requests and the machine.

[The site-count audit](audit_units.py) compares seventeen numbers
computed by Lean with direct grouping of consecutive spacing-two
clusters and the manuscript's scalar credit function. It uses all
4,096 words of length twelve, both choices of X parity and both
directions. All 16,384 comparisons passed.

~~~sh
LEAN_NUM_THREADS=2 lake build
python3 audit_units.py
~~~

## Exact product of cuts and insertion counts

[Heads](SquareFold/Heads.lean) maps a second site to the head two
steps earlier, leaving every other site fixed. Its fibers have size
one or two. Summing the fiber sizes gives the number of selected
sites. Summing the excess over one gives the number of doubles.
Subtract to get the head count. [Assign](SquareFold/Assign.lean)
uses common coordinates for the two head sets A and B. The product
sum of 2 plus the product of fiber sizes is therefore 2ab + NL.
Project each actual backbone edge to the heads of its endpoints.
Their multiplicities sum to u, without any cyclic edge at the
free ends.

In its own reading, each arm takes the preceding representative
for every isolated site of the other parity, wrapping to the maximum
if needed. This partitions the isolated sites whenever both arms
are nonempty. [Slots](SquareFold/Slots.lean) sorts the keys, keeping
the positive lengths with multiplicity. A function vanishing at zero
has the same sum before and after deletion. Apply this twice to min
and to the product of the two nonzero indicators. The sums over all
head pairs are exactly Z and PQ. This argument needs no equality of
run lists in different readings.

[CutIndex](SquareFold/CutIndex.lean) counts representatives of each
type strictly before a coordinate. Write these counts as A(x) and
B(x), their sum as r(x), and n = a+b. Give (x,y) in A × B the cut
index

    j = A(x) + B(y) + 1 − b [x < y],     c = j + n [j < 0].

Lift ranks before c by one period. For the separate counts the
periods are a and b. Considering x < y and y < x shows that x is
in the first b positions from c, y in the remaining a positions,
and the lifted A(x) and B(y) sum to c+b−1. Each lifted count is
strictly increasing on its own arm. Thus pairs at one cut are
nested with no repeated endpoint.

[Nested](SquareFold/Nested.lean) proves completeness. Fix x. Its b
partners have distinct cuts, hence distinct positions of x, all in
the first b slots. They exhaust the slots. Interchange arms for y.
Thus the formula recovers precisely the ordered matching at every
cut. [Opening](SquareFold/Opening.lean) bounds openings in any
subproduct. An opening uses the first A and the last B from that cut.
If the cut starts at an A, charge it to that A. Otherwise charge it
to the last B. Two different cuts starting at B cannot have the
same last B since each would have the other's start before that
last B in its rotated order. The two injections give r+s.

[BlockTransfer](SquareFold/BlockTransfer.lean) moves a block from
positions b−1 and b to the cut at its Y. At the destination the X
and Y have positions n−1 and 0. The converse holds, so every such
opening gets exactly one block. Summing any function of the pair
over all cuts gives the same product sum for both the base label
and the block destination. The drawing itself still requires a
geometric argument.

[The rotation audit](audit_cuts.py) compares Lean evaluation with
literal list rotations and the manuscript's gap assignment, for
all twelve-letter words, either choice of X and both directions.
It checks heads, costs, edge multiplicities, both gap lengths,
opening status and both cut indices. The 16,384 readings contain
72,900 pairs and 24,778 boundary transfers, 4,262 with positive
block length. All comparisons passed.

~~~sh
LEAN_NUM_THREADS=2 lake build
python3 audit_cuts.py
~~~

## From individual cuts to both insertion comparisons

[CutSum](SquareFold/CutSum.lean) assigns each pair its base price,
minus twice the number of actual backbone edges between its units,
plus a specified bonus. At the block destination a block of length
h gets 2h + r if h is positive, zero otherwise. Assume that at
every cut the sum is at most 2v+1 half contacts. Summing, using
both product identities and subtracting the base term, gives

    sum of bonuses + 2Z + r PQ ≤ K.

Take r = 2 with zero bonus and r = −1 with the marked bonus.
[CutBridge](SquareFold/CutBridge.lean) chooses the reading with
the larger numerical marked credit G₀, breaking ties in favor of
the forward reading. It suffices that the bonus sum in that
reading reaches its G₀. Then the marked inequality holds for
either numerical credit with the very same lengths. The ordinary
inequality uses this reading too. The selected arms are disjoint
and nonempty at all required populations. These facts supply the
product ledger for the existing arithmetic.

The root theorem from_cuts is conditional. Its CutBounds hypothesis
still asks for the two per-cut score bounds, sufficient total marked
credit, the center comparison and the flag comparison where needed.
The other hypotheses are unchanged.

## Explicit marked bonuses on the unit product

The [inner-turn proof](../INNER_TURN.md) uses coordinates increasing
in each arm's own reading. In the Lean normalization the heads x,y
have x+y equal to 0 or 2 at outside distances one and three, and to
−2 or −4 at inward distances one and three. These are ordinary integer
equalities. The P padding excludes short distances across the free ends.

[OuterEdges](SquareFold/OuterEdges.lean) counts the distance-one
first-marked pairs by removing edges with a second endpoint on
either side, adding back the z double removals. This gives e. At
distance three both entries must be short since the opposite mark
forces the site two positions earlier. Count these exceptions once
on either arm. For the joint bound with distance one, a head
contributing at both distances forces two opposing first sites
spaced by two. The later of those sites cannot be the start of a
double and its predecessor two steps earlier cannot pair into it.
Thus the mark at the second site of our original unit is absent,
and the head belongs to the short first-only class. The combined
count is at most t+c on X and w+d on Y, in the notation of the
inner-turn proof.

[ShortStops](SquareFold/ShortStops.lean) handles the special case
of h=f=g positive with A=B=c=d=0. The h mixed pairs account for
every first-marked unit on Y. If the least first-marked x on X
had a distance-three exception with y=2−x, the mixed pair at y
would require another first-marked X at −y−2=x−4. This proves
the h−1 refinement. Together these arguments give the scalar S.

[CreditSets](SquareFold/CreditSets.lean) partitions the first credits
into the product of the first-marked units and the compatible pairs
with a second-only unit. The latter class excludes second-only against
short first-only. [SecondCredits](SquareFold/SecondCredits.lean)
counts five disjoint products within the first-marked pairs, giving
F. At distance three only fully marked short doubles can occur in
those products, so at most min(S,f−n,g−m) such second credits
can be lost.

[DeepOverlap](SquareFold/DeepOverlap.lean) reserves two extra
credits for every second-second edge. Fully marked pairs among
these use different units from the h mixed pairs. Hence at least
Z′ = max(0,z−min(f,g)+h) of the distance-three overlaps have a
second-only unit. [SingleOverlap](SquareFold/SingleOverlap.lean)
handles a second-only mark away from these z edges. It cannot
meet a first site of a double since the other mixed edge would
force the missing mark. It therefore meets a singleton. These
overlaps give at least I = max(0,i−z)+max(0,j−z) pairs. They
are disjoint from the distance-three pairs by the coordinate sum.

[KeepCredit](SquareFold/KeepCredit.lean) retains first credits on
the first-marked product except narrow openings, and on the other
compatible pairs except openings, restoring the compulsory overlaps
in this second group. There are at most r+s openings on the entire
marked product. Alternatively count losses separately, at most e+S
on the first-marked product and at most r+s on the other group,
which retains at least I+Z′ credits in any event. Take the larger
lower bound. For second credits discard all narrow pairs, even if
they do not open a cut. Finally add the two extra credits per deep
overlap and one more for each of the I compulsory singleton cases.

[MarkedBonus](SquareFold/MarkedBonus.lean) turns these sets into
an explicit price on each actual pair. Its theorem enough proves
that their sum reaches the full G₀, with the opening bound from
the cyclic matching. [MarkedBridge](SquareFold/MarkedBridge.lean)
removes the bonus-sum assumption in from_prices. It remains to
prove that the drawings can pay the assigned prices.

[The bonus audit](audit_bonus.py) uses the paper's original tables
and literal rotations. It verifies both the lower bound on the sum
and the available charge for every individual pair. On 8,192
readings of twelve-site words it passed 36,450 pairs, including
1,072 overlaps at distance three, 3,984 at distance one and 3,300
ordinary openings assigned positive credit. Reversing the word
permutes this test family.

~~~sh
LEAN_NUM_THREADS=2 lake build
python3 audit_bonus.py
~~~

## The ten labels and physical cap prices

[TagPrice](SquareFold/TagPrice.lean) reads the ten labels of
[the published price table](../matched_edges.py) directly from the
unit and its incoming marks. A kernel computation over all 100
ordered label pairs verifies the ordinary first and second credit
guarantees. [RegularPair](SquareFold/RegularPair.lean) places every
nonoverlapping pair in these cases. At an opening, a first or
second credit can survive only with two marked heads and outside
distance different from one and three. The outside contact then
has a budget of two half contacts. Its physical realization is
part of the remaining drawing problem.

[TerminalPair](SquareFold/TerminalPair.lean) verifies the terminal
rule. At inward distance one with an overlap, either a singleton
is marked or both doubles are fully marked. The charge of four
leaves two after the cap. A compulsory singleton pair never also
uses the second-credit product. At distance three two doubles
have both their second sites marked. If a second product credit
is claimed, both first sites are marked too, so the terminal rule
allows four. Otherwise three cover the first credit and the two
deep-overlap credits.

[PairEdges](SquareFold/PairEdges.lean) matches the actual backbone
edges of a unit pair bijectively to member pairs whose coordinates
sum to zero or minus two. At a distance-one overlap there are two
edges with one double, three with two doubles. At a distance-three
overlap the two doubles again have three edges. Deducting two per
edge pays precisely the base charge. Elsewhere the outer heads
and inner tips can cost at most one cap each. Their two unit-distance
conditions cannot both hold. [CapPrice](SquareFold/CapPrice.lean)
therefore bounds the previous per-cut sum by the table price.

[TableBridge](SquareFold/TableBridge.lean) separates the shared
requests into insertion, center and flag obligations in from_tables.
All concern the same returned fold. The insertion rule uses the
two block prices 2h+2 and 2h−1 for positive h and the published
base and cap prices. No arbitrary bonus function or scalar marked
bound occurs in this statement. Drawing the lists and, for the
marked rule, paying the loss when a block precedes a base pair
remain to be proved.

[The whole-cut audit](audit_prices.py) collects both prices by
their actual cuts, then compares with the score reported by the
original unmarked and marked insertion generators. It includes
rotations suppressed by the generators when their plans are empty.
On all twelve-site words in both arm orders it passed 69,120 cut
comparisons with 61,084 emitted plans. Of the comparisons, 11,033
require score above two and 5,851 meet the half-contact bound with
equality. This checks the price calculation against the manuscript
generators. It does not test a walk or replace the drawing proof.

~~~sh
LEAN_NUM_THREADS=2 lake build
python3 audit_prices.py
~~~

## Finite induction for both insertion schedules

The [paper](../paper/square-hp.tex) uses two closure calculations
for the insertion rules. A record carries two pending lists of
advances, a face (horizontal with two bits, or vertical with a
specified lower arm) and a lower bound on twice the contacts minus
the price read. The replay uses negative signs for a mark immediately
before the destination of an advance. [ReplayMoves](SquareFold/ReplayMoves.lean)
implements the even, odd and marked move tables of the independent
replay in these coordinates. A move consumes nonempty prefixes,
may split the partner prefix and may exchange the two arms. It adds
the computed gain in half contacts. A record can be weakened by
forgetting horizontal rays and reducing its promised balance.

[ReplayFeed](SquareFold/ReplayFeed.lean) defines the permitted next
inputs. The modes distinguish an ordinary ending, one reversed
pair alone, other reversed endings, the root, and the terminal
test. Openings use the first sites and optionally a second partner.
On an orientation change a record with an odd pending first
advance cannot continue. For the remaining records, each new first
advance is odd with minimum three if no site was pending there,
five otherwise. The pending lists of the other moves are appended
in order. Every input subtracts its price exactly once.

### The induction

[ReplayCheck](SquareFold/ReplayCheck.lean) checks a finite family
of nodes. The first node must be the root. Every node must allow
stopping at a balance of at least −1, with the single exception of
the unmarked lone reversed opening where −2 suffices. For each
permitted input the certificate names a successor node, and for
every record of that successor supplies a predecessor record, an
opening choice and a sequence of moves. The checker recomputes
all moves and verifies the resulting record covers the promised
one. Terminal inputs need only one path with balance at least −1.

Induct on the number of inputs. At the root the placeholder is
available. In the inductive step each target record has its own
witness from an available source record. Thus every record in the
target is available, possibly by different paths. This proves the
stopping assertion for any legal history. The proof never assumes
that an omitted record or path can be recovered. Each witness uses
up to four moves per input. The cap is only a restriction on
proposed witnesses and plays no role in the induction on histories.

### Smaller checked families

[The generator](generate_replay.py) starts with the manuscript's
replay, clips positive balances to zero, discards balances below
−4 and removes redundant weaker records. Next it tries to remove
one record at a time while retaining coverage of every input.
Finally it supplies actual witness paths for the resulting families.
The kernel proof uses none of the search heuristics. Both certificate
equalities reduce with `decide +kernel`.

| Family | Nodes including root | Records including placeholder | Transitions | Terminal checks | Paths |
|---|---:|---:|---:|---:|---:|
| [Unmarked](SquareFold/ReplayPlain.lean) | 20 | 46 | 189 | 0 | 333 |
| [Marked](SquareFold/ReplayMarked.lean) | 72 | 192 | 2,495 | 992 | 4,380 |

[The independent audit](audit_replay.py) reads back the nodes and
offered inputs from Lean, then checks closure with the original
forward programs in their own face numbering. It imports none
of the replay generator. All 2,684 transitions and 992 terminal
checks passed. Regeneration produced identical Lean sources.

~~~sh
python3 generate_replay.py
LEAN_NUM_THREADS=2 lake build
python3 audit_replay.py
~~~

### From unit prices to table paths

[ReplayLabels](SquareFold/ReplayLabels.lean) identifies the exact
signed label of a grouped head with its incoming advance and the
optional advance of two. In particular a singleton at the head
of a cluster has a long entry. [ReplayAlphabet](SquareFold/ReplayAlphabet.lean)
checks both ordinary rules on the 100 ordered tag pairs. Each
requested input is offered at the required price, changing at most
some marked lengths to their unmarked versions. The terminal input
on the two first sites always offers at least the terminal price.
The opening inputs use only the sizes because the first advances
are replaced by the opening or change-of-orientation rule.

[ReplayEvents](SquareFold/ReplayEvents.lean) charges the first
reversed pair four and continuations two in the unmarked rule.
This sums to 2h+2. In the marked comparison charge one then two
per continuation, giving 2h−1. The scheduling rule actually offers
three at the first reversed pair. Hold the difference of two
through the rest of the block. It covers the bonus lost on the
return to an ordinary pair or the reduction to three for a
terminal pair after a reversal. The outside credit at an ordinary
opening is separate.

[ReplaySchedule](SquareFold/ReplaySchedule.lean) telescopes the
reserve inequality. For nominal price H excluding the end
adjustments, some path has final balance plus total input prices
at least H−1, except possibly for a lone reversed pair of price
four. The latter has no positive end adjustment and fits the
score-two convention. [ReplayBridge](SquareFold/ReplayBridge.lean)
applies this result at each required cut. A cut of charge at most
five needs no drawing for the comparison.

**Scope.** These are the finite inductions of the last two rows of
the paper's closure table, using smaller witness families. They prove
existence of paths in the specified move tables. The conditional
root from_schedules still requires the event list and end adjustments
for each necessary cut and the physical payment for a table path.
In particular it remains to embed the vertical interfaces and
marked advances in actual self-avoiding walks and relate the chosen
fold to their scores. The previously proved interval rules cover
only part of this geometry.

[ReplayPayment](SquareFold/ReplayPayment.lean) compares the price of
one abstract event to the previous cut price. When returning from
a reversed block, allow the full two units even if the ordinary
bonus is smaller. This matters when a block transferred to the front
precedes the first base pair. In that case it can displace an outside
credit of two. A marked terminal pays its table value minus two for
a unit cap, and an unmarked terminal is omitted.
[ReplayBlock](SquareFold/ReplayBlock.lean) appends a nonempty block
of arbitrary length, with arbitrary short or long continuation bits.
Its nominal charge is exactly the insertion summand at the shorter
of the two assigned lengths.

## Physical interfaces and all five openings

The six [faces](SquareFold/DrawingFace.lean) describe empty sites
available to the remainder of a drawing. A horizontal face uses the
edge from (0,0) to (1,0). Its free region is the strict upper half
plane plus the indicated outward rays at height zero. Face 6 uses
(0,0) to (0,1) and reserves the sites above height one and both
leftward rays. Face 7 is its reflection with the ends exchanged.

A [tile](SquareFold/DrawingTile.lean) moves both anchors along
disjoint simple paths. Either path may have length zero. New sites
must be free at entry. The translated output region must be free at
entry and disjoint from the paths. Therefore any inner path with
interior in that region meets the tile only at its endpoints.
Concatenation gives a simple path of the required length. Repeating
this operation [compiles a stack](SquareFold/DrawingStack.lean).
Any positive odd remainder closes by a U, rotated or reflected for
the vertical faces. A weaker ray guarantee is always safe when the
corresponding bit is dropped. [Horizontal layers](SquareFold/DrawingFlat.lean)
already proved for the interval algorithm satisfy these conditions.

For a remaining interval [0,R], a [claim](SquareFold/DrawingPay.lean)
has times u,v satisfying 0 ≤ u and u+1 < v ≤ R and excludes the
pair (0,R). The sites must be adjacent and both times must carry
selected H letters. On moving d and e steps, outer claims use only
[0,d] and [R−e,R]. Inner claims translated by d use [d,R−e].
A common pair could only be (d,R−e), which the inner rule excludes.
The [exterior arc](SquareFold/DrawingLoop.lean) makes the same
argument at the outer seam, additionally checking nonconsecutiveness
around the other side. Restriction to the linear word thus keeps every
claim, even when the artificial cut crosses a claimed pair.

[Opening.seed_fold](SquareFold/DrawingRoot.lean) decodes the five
successful initial choices in Replay.seed. Let a be the odd distance
on the outer cap before the optional extra partner. For digit zero,
use a downward U. Its rung scores precisely when a and R both exceed
one. For digit 6, append two steps to that U through (1,1) and (0,1).
The [general turn](SquareFold/DrawingTurn.lean) of even length r
passes through (r/2,0) and (r/2,1), requiring the right ray only if
r exceeds two. Rotating the two-step version yields digit 2.
Reflection with reversal supplies digits 7 and 1. In each double,
the two rungs are distinct and the tests a > 1 and R > 1 apply
separately. If a ≥ 5 and both inner neighbors on the U are selected,
they form a further contact. The length condition excludes an edge of
the chain at the very bottom of the U. These rules give exactly the
claimed lower bound with a deduction of two half contacts per unit
end. The single case allows both deductions even if they concern
the same pair.

As a separate regression check, run `python3 audit_openings.py` here.
It evaluates Lean's paths and compares them, site by site, with
the archived S59 renderer after aligning the origin. For all five
choices and all odd a,R from 1 to 39 it checked 2,000 circuits and
5,201 distinct noncovalent claims summed over those circuits.
This check is outside the proof. The Lean theorem requires the marked
times, an inner stack and the length conditions. Producing these from
the cuts and replay records remains an obligation.

## Physical proof of the even and odd move tables

[Request.unsigned](SquareFold/DrawingOdd.lean) quantifies over the
actual output list of Replay.even or Replay.odd. The compressed
advances D,E,U and the real distances d,e,r have the same parities,
and each real distance is at least the recorded one. Zero and two
are exact. The two first advances are at least two and of like
parity. The optional partner advance is even. For a remaining arc
of length R we require d+e+r < R and selected H sites at the old
anchors, both new anchors and the first partner.

A gain 2(j+1) gives a [route](SquareFold/DrawingRoute.lean) earning
j contacts plus the last rung if R−d−e−r > 1. A route is one tile
or a concatenation. Its proof attaches it to any compatible inner
stack. Reflection exchanges the arms and maps a claimed pair (u,v)
to (R−v,R−u), preserving its separation, freshness and multiplicity.
This accounts for the side bit in the decoder. A rise that clears
more space than expected can trim the surplus rays at its last tile.

* On a flat input the link, slide, height-three switch, height-one
  square and two-partner layer reuse the interval proofs. If a
  turn follows a link, the intermediate rung scores without a cap
  test since the turn consumes at least two further steps.
* From face 6 the [pivot](SquareFold/DrawingPivot.lean) moves the
  lower endpoint t steps left, goes up, comes back to column −1,
  and rises to height h. This takes 2t+h−1 steps. The upper endpoint
  rises h−1 levels in columns at least zero. The two paths are
  separated after their starts and the left ray at the top is
  clear. Height three uses the height-two link on the upper side.
  Height five allows a height-four link, clearing both sides.
  Reflecting the height-four version proves the high odd switch
  from face 7. In the special (2,2) move the new lower-arm endpoint
  at (−1,1) also touches the previous upper endpoint at (0,1).
* For the [low odd switch and the side switch](SquareFold/DrawingSplit.lean),
  split after one step of the left arm and e of the right. The
  intermediate left site may be P. On the low switch the reflected
  height-two pivot leaves both rays clear. A right slide consumes
  d−1 and r, touching the first partner as well as the final one.
  On the side switch, the first right arm makes a U of height one,
  earning a contact between the old and first right sites. A link
  of height two then earns the final rung. Neither proof needs an
  intermediate rung.

The independent check `python3 audit_moves.py` compares the Lean
lists with the S83 generator on 960 inputs and 1,274 options. It
checks 24,104 instances including longer realizations of the same
advances. This is a regression test. The proof itself has no length
cutoff. It concerns positive partner splits. The separate signed
horizontal table uses a split digit of zero.

## Signed bonuses and the local decoder

[Drawing.signed](SquareFold/DrawingSigned.lean) proves the remaining
table. A bit is zero or it is one with evidence for the claimed
contact. To add up to three bits, form singleton or empty sets.
Prove the three candidate pairs distinct and exclude the final
rung before adjoining it.

* On a right slide the first cross contact is (d,R). A last mark
  on the long left arm gives (0,d−1) and a first mark on the long
  right arm gives (R−e,R−1). Reflect to slide left.
* In a height-four link, the first and last interior sites of
  each arm are on rows one and three. Each row pays a cross contact
  if both marks are present.
* In a height-two link, the middle site on each side lies directly
  above its starting point. On a long arm either the first or last
  mark reaches this position, touching the opposite endpoint of
  that arm along a gap of at least three. Which endpoint depends
  on the chosen excursion. On a short arm a marked middle site
  contributes only to the cross contact. The two same-arm claims
  lie in disjoint time intervals and the cross contact uses one
  interior site in each. This proves the product term even when
  the last rung lies across a unit cap.

Run `python3 audit_signed.py` here to compare the 416 Lean options
to the archived ledger and independently recount nonconsecutive
adjacent pairs. All 6,752 drawings tested gave equality for the
bonus when only the specified sites were selected.

[Chain](SquareFold/DrawingChain.lean) describes a gap list occupying
an actual measured interval. Each step carries the size inequality,
parity and exact small lengths. A negative sign requires the site
immediately before the destination. Summation preserves the size
rules. In particular, on a long interval an initial −2 supplies a
front mark, and a negative last entry supplies a back mark. On a
two-step interval there is just one entry, so its negative sign
supplies the middle site. [Drawing.options](SquareFold/DrawingOptions.lean)
therefore proves both split conventions directly from two chains.

[Pending.move](SquareFold/DrawingPending.lean) splits the two lists
at the decoded positions, invokes the option theorem in the selected
orientation and transfers the unconsumed suffixes to the new interval.
If the old pending lengths were A,B, they become A−d,B−e and the new
length is R−d−e. Grid parity forces d and e to have the same parity.
Let L(R) be two for R=1 and zero otherwise. In half contacts, earned
value is at least the balance increase plus L(R)−L(R−d−e).
Indeed R>1 whenever there is a move and only the last rung might be
covalent. The [composition rule](SquareFold/DrawingPass.lean) cancels
all intermediate terms. Forgetting rays and lowering a balance do
not consume sites. [Pending.follow](SquareFold/DrawingFollow.lean)
proves the result for every successful local decoding, including
the stop digit. This deals with moves *after* a feed. It requires
valid chains when the feed is seeded.

## From placed histories to a common fold

[Layout](SquareFold/DrawingHistory.lean) gives the positions and
labels needed by a nonempty list of feeds. The event order is
reverse chronological in Lean, as in Replay.Schedule. One initial
layout [suffices for every seed](SquareFold/DrawingBasis.lean).
At the first feed each arm offers one head and optionally one
further site exactly two steps away. A double consumes one such
extra site and shortens the remaining distance R by two. On the
left, also advance the time origin by two modulo the padded length.
The old head moves to time n−2 and old times at least two decrease
by two. This transports both the marked pair and all remaining
sites, even if the origin crosses zero.

Let A,B denote the physical lengths of two pending lists, measured
from the current anchors. The distance C = R−A−B between the last
two sites offered to the decoder is common to all paths. Record
the available future sites by a predicate W on [0,C]. A later feed
specifies two [chains](SquareFold/DrawingFeed.lean) in that interval,
one forward and one backward. If their lengths are d and e,
the new interval has length C−d−e, with W shifted by d. At a
continuation append the chains. At an orientation change start the
two new chains with nominal gap three, measured from the last sites
offered. A valid decoder can make the switch only if the first
pending entry on each side is even. All subsequent pending entries
are even by induction, since the offered letters are all even and
only a switch can insert an odd gap. Thus a nonempty discarded list
has even total length at least two. Combining it with the first new
gap gives an odd distance at least five, exactly what the switch
requests. The [switch proof](SquareFold/DrawingSwitch.lean) keeps
every step of that combined distance.

For one path, let v be its current balance, P the sum of feed prices,
K the outside credit minus the opening unit-cap deduction, and
L(x) the two-half-contact loss at x=1. The [partial drawing](SquareFold/DrawingFront.lean)
can be completed by any compatible inner stack of score j. It then
produces a fold paying at least v+P+K−L(R)+2j half contacts on the
selected sites. The initial case follows from the five opening
proofs. A new feed subtracts its price from v and adds it to P.
The local decoder preserves the inequality by cancellation of the
intermediate losses. At the end close with the positive odd length
R. Since 0 < C ≤ R, the possible deduction L(R) is at most L(C).
This proves Layout.paid for every successful path. Combining it with
the certified finite schedule gives Layout.bound, including the
score-two convention for the exceptional lone reversed event.

A [placement for a charged cut](SquareFold/DrawingCut.lean)
requires an admissible event list, its layout, the arithmetic
comparison with the charge and the exceptional single-event check.
It assumes no fold or score bound. If every charge above five
has such a placement, take the largest charge over both marked
and unmarked cuts and draw just that one. Its witness suffices
for both tables. If all charges are at most five, or there are no
cuts, a straight line suffices by the score-two convention.
[The resulting theorem](SquareFold/Drawing.lean) is
`insertion_exists`. It is conditional on HasPlacements and proves
existence. The final algorithm must still realize the witness with
a deterministic polynomial bound and compare it to other candidates.

[The worked example](SquareFold/DrawingExample.lean) instantiates
the theorem on placed histories. Take P followed by 29 H letters.
Use the last letter as origin, exterior gap five and two initial
two-step tails. The unoffered distance starts at 21. Two switches
consume three steps on each side apiece. The final feed consumes
four on each side, leaving one. The outside pair offsets the
unit-cap loss. Nominal price 15 thus gives at least seven contacts
on the linear word. This tests the placement and drawing interface
without assuming any path, contact or fold in the input.

## From cut positions to actual sites

The [reading convention](SquareFold/DrawingReading.lean) matters for
the reverse scan. In that scan use indices reflected about the midpoint
of the linear word. Reverse the finished walk to return to the original
order. A paid pair (i,j) is taken to (rev j, rev i), preserving distance,
nonconsecutiveness and both marked endpoints. This is a bijection even
at the two free ends.

Use an even period n equal to the word length plus four plus the
parity bit. [The board](SquareFold/SitePeriod.lean) uses ordinary
signed coordinates for the forward scan and negated coordinates for
the reverse scan, with the appropriate offset to index the read word.
The right arm uses coordinate y at common site −1−y. Thus the remaining
distance from x to that site is −1−x−y. Both arms advance by increasing
their own coordinates. [The opening](SquareFold/SiteStart.lean) converts
these statements to actual marked sites, including an optional pair
one step outside the first two heads.

[The common frame](SquareFold/SiteFrame.lean) records periodicity, hits
and parity on both sets, and width at most n−5. [Selection](SquareFold/SiteSelection.lean)
proves these facts for every word, arm split and direction. [Lift](SquareFold/SiteLift.lean)
adds n to sites whose joint rank precedes the cut. Matched heads are
then separated by a positive odd distance less than n. Since the total
width is at most n−5, distances at most three on either side have to
be the corresponding raw differences without padding. Apply the same
width bound to the two tips as well. This excludes an inner unit cap
across the padding even after both doubles are consumed. Thus both unit
cap tests, overlap of tails and availability of outside credit can be
read from the original pair. See [the cap identities](SquareFold/SiteMatch.lean).

[Order](SquareFold/SiteOrder.lean) proves that consecutive ranks in
either arm give consecutive lifted heads. [The distance proof](SquareFold/SiteDistance.lean)
measures the advance from the *tip* of the old unit. If c−2 is selected,
its representative is c−2 or c−4 and has tip c−2. No other head can
intervene. Conversely, a two-step advance forces exactly this neighbor
by the width bound. [The labels](SquareFold/SiteLabel.lean) and
[entry rule](SquareFold/SiteEntry.lean) therefore realize the table's
short and long gaps and any required marks on the word.

[A history](SquareFold/SiteHistory.lean) carries the two tips, feed
mode, schedule, layout and a lower bound on the price after reserving
the current inner cap loss. [The ordinary steps](SquareFold/SiteOrdinary.lean)
start a history with opening credit or extend it by the assigned charge.
For a terminal overlap the marked rule keeps only the heads. The plain
version omits this pair at zero cost. A lone overlapping pair costs
at most four and so needs no high-price placement.

## A fold paying the base table

For a fixed cut [collect all pairs bearing that label](SquareFold/SiteFiber.lean).
Their left ranks are distinct, and increasing left rank is equivalent
to decreasing right rank. Any earlier head in either inward order lies
on the matched arc of that side and therefore has a partner in the
collection. This identifies the first pair with the opening test.
[Successive pairs](SquareFold/SiteNeighbors.lean) have consecutive
heads on both arms. A later pair also certifies that the previous
two tips do not overlap, since each arm advances by at least two
and the later heads are still separated.

[Induct on prefixes](SquareFold/SitePrefix.lean) by erasing the greatest
left rank. If this leaves a nonempty prefix its greatest element is
consecutive to the erased pair in the entire cut. The induction yields
[an approach to the next pair](SquareFold/SiteApproach.lean), either an
opening or a history with the correct tips and entry distances. Pay the
previous pair and approach the next one. On the last step an overlap
is allowed. If the only pair overlaps its charge is below the threshold.

[The induction theorem](SquareFold/SiteInduction.lean) also admits a
charge before the first pair and one after each pair, given rules to
traverse each such interval. It keeps the initial charge separate in
case the cut contains no ordinary pairs. With all extra charges zero
it gives an unconditional placement whenever the base charge exceeds
five. [Taking the maximum](SquareFold/SiteBase.lean) now yields one fold
with twice the comparison score plus one at least the base table bill
for every cut under both marking rules. Recall that the comparison
score has a floor of two. This is an existence theorem for each word,
request and direction. It reduces the remaining insertion obligation
to charges exceeding **both** five and the corresponding base bill.

[The independent regression](audit_sites.py) literally rotates the
archived groups. It compares head and tip positions, both ranks,
opening, overlap and cap cost on all words through length ten in
both parities and directions. All 8,188 readings and 21,668 pairs
agreed, including 8,456 crossing the padding, 3,666 overlaps and
7,494 unit caps. This check is outside the proof.

## Paying reversed blocks

An isolated pair must have both gaps odd and at least three. The
[three reversed steps](SquareFold/SiteSwitch.lean) use an opening
with no outside credit, a switch after a base pair, or an even
continuation. The continuation selects a short move independently
on each arm exactly when that advance is two. Both caps are free
of losses. In a switch either arm advances an odd distance at least
three.

[Pair two nonempty finite sets](SquareFold/SiteBlock.lean) by taking
both least elements and repeating after erasure. Suppose every cross
pair has the required gaps and hits. Strictly increasing advances are
even by comparing the odd gaps against a fixed opposite site. The
process stops after h pairs, where h is the minimum cardinality.
The opening or switch pays one marked or four plain half contacts,
and each further step pays two. This gives 2h−1 or 2h+2. A final
block yields a placement. A block followed by an ordinary pair
uses its two outgoing odd gaps to resume the base induction.

[Intervals](SquareFold/SiteIntervals.lean) assembles these steps,
including cuts with only a transferred block. A nonempty block after
a pair itself excludes overlap of that pair. [Dispatch](SquareFold/SiteDispatch.lean)
splits the sum on the destination cut. Retained charges follow their
pair. The sum of incoming transfers is zero or one term by transfer
injectivity. [Owners](SquareFold/SiteOwners.lean) proves that taking
predecessors and excluding adjacent sites on the two integer arms
recovers exactly the two isolated counts in the insertion price.
[Routing](SquareFold/SiteRouting.lean) reduces both marking rules to
the same two geometric assertions for positive volumes. Each needs
sets of isolated sites with the specified minimum cardinality, legal
cross pairs, and odd gaps to the neighboring base heads or tips.

## Unconditional insertion witness

The two [owner lists](SquareFold/SiteOwners.lean) are now located
on the padded circle. Measure each distance forward in the owner's
inward reading from the head of its unit. Let n be the period, g
the distance from the X head to the Y head, and d and e the distances
to two isolated sites on the respective lists.

* [Travel](SquareFold/SiteTravel.lean) proves that d is odd, lies
  between three and n−3, and exceeds the owner's tail length by at
  least three. Any subsequent head of that arm, even the owner on
  the next lap, is at least three steps beyond d. This follows by
  maximality of the predecessor and exclusion of both adjacent sites.
  The same holds for e on the other arm.
* [The representative](SquareFold/SiteSpan.lean) of the first
  isolated site is a Y head at distance u = d or d+2 from X.
  In the second case it begins a double. Whenever the distance back
  from the Y owner to this head is in (0,n], the preceding travel
  bound applies to e at that head.
* [Ranks](SquareFold/SiteArc.lean) fill the integer interval of
  positions. Away from the X-to-Y division the two matched heads
  have an intervening head. If it is X, it is at least d+3 steps
  from the first head, so u < g. The distance back from the Y owner
  to the representative is then g−u. Hence e+3 ≤ g−u, giving
  g−d−e ≥ 3. If the intervening head is Y exchange arms. The
  outside distance increases by d+e and is also at least three.
* At the division there is no intervening head, so u ≥ g. Use an
  additional lap. Now 0 < g+n−u ≤ n and the same argument gives
  g+n−d−e ≥ 3. The outside gap is d+e−g. If u > g, parity implies
  u ≥ g+2, so d ≥ g. When u = g and d < g, the representative
  is the Y owner itself and begins a double. Thus e ≥ 5, enough
  to cover d = g−2. [Both separations](SquareFold/SiteSeparation.lean)
  hold for every cross pair in the two lists.

[The lifted sets](SquareFold/SitePool.lean) have exactly the original
cardinalities. Their sites are actual hits by periodicity. At a
[transfer](SquareFold/SiteTransfer.lean), the old X is last and the
old Y is first in the destination order. Move both anchors back one
lap in their respective inward coordinates. The available distance
becomes g+n and all matched heads follow the block. In the retained
case use the original anchors. The travel bounds supply the odd
entry and exit gaps to neighboring units.

[Assembly](SquareFold/SiteComplete.lean) proves Routing for every
frame, hence HasPlacements unconditionally. For any word, request
and direction, one injective unit-step fold meets all marked and
unmarked insertion bills simultaneously under the score floor two
and the one-unit rounding allowance. In particular this holds for the
preferred direction. This theorem proves existence. To discharge the
algorithmic obligation one still needs an efficient deterministic
candidate that attains these bounds together with the other rules.

The [independent block test](audit_blocks.py) compares those exact
coordinates with physical rotations and the archived gap generator.
It tries every word through length ten and seventy longer inputs in
both directions and parities. All 8,468 readings agreed. There were
2,344 positive blocks including 1,688 transfers and 856 unequal lists.
The check covered 5,700 cross pairs and the longest block had nine
pairs. Run `LEAN_NUM_THREADS=1 python3 audit_blocks.py` here. The
test does not enter any proof. A one-worker fresh kernel replay of
`SquareFold.SiteComplete` at ee37006 passed in 171 seconds with
2,835,464,192 bytes maximum resident set, as reported by time -l.

## Combining full and center selections

[Keep the first, third and subsequent alternate sites of each forward cluster](SquareFold/Centers.lean).
Compute them by omitting the first members of doubles in the reverse
reading. As proved in `center_forward`, a selected site is kept exactly
when no center occurs two steps earlier in forward order. Their number
is the original number a of units. Two retained sites therefore cannot
be two steps apart. Thus the new
units are all singletons. Each Y site has at most one neighboring
center, and the number p of such edges is at most M = min(u,L),
where u counts all X-to-Y backbone edges and L is the Y size.

[Restricting the frame](SquareFold/Subselection.lean) to subsets
of the original arms preserves every geometric hypothesis. Keep
the original board of sites so the returned fold is evaluated on
the original selection. Apply the insertion bound first to the
full arms and then to the centers against Y. With b Y units and
T equal to twice the comparison score plus one, the unmarked
price sum on the reduced arms gives

    a L + 2ab − T(a+b) ≤ 2p.

Subtract this left side from D = 2a(L+2b−T) − 4b². The difference
is R = (a−b)(L+2b−T) − b(2b−L). Therefore
[D ≤ 2M + R](SquareFold/CenterPrice.lean). If a = b, then L ≤ 2b
gives D ≤ 2M. More generally R ≤ 2M suffices for the required
D ≤ 4M. This reuses the proved insertion construction and avoids
a separate equal-count circular alignment argument.

[Select the winner](SquareFold/JointPrice.lean) by actual contacts
on the original selected sites, keeping the first candidate on a
tie. Every cut bound is monotone in that score. Both comparisons
remain true if another proposed fold wins. [The joint reduction](SquareFold/JointBridge.lean)
uses this fact in the same middle and large plans. It limits the
directed obligation to a > b and R > 2M. It also allows an independent
proposal to supply the finer middle bounds.

The theorem `seeded_exists` uses classical choice for existence.
The reduction `from_joint` in [the root module](SquareFold.lean)
takes a named candidate with the two tests, the other proposal,
the outstanding coverage, directed, flag and finer results, and
a polynomial-time proof for the resulting plans. A choice witness
cannot by itself discharge the time hypothesis.

## Forming the two token rows

Work with arbitrary center and partner identities. [Cut the list](SquareFold/TokenCut.lean)
after its first minimum partial sum, giving centers weight +1 and
partners weight −1. Every prefix of the rotated list is nonnegative
when the total is positive. [Scan from the right](SquareFold/TokenScan.lean).
Keep a residual prefix whose sum is no greater than any of its own
prefix sums. A partner extends this prefix. A center does too if the
residual sum is negative. If the residual sum is zero, that center
survives and begins a new piece consisting of the plain center and
the balanced residual run. This is a direct way of implementing the
cancellation test without a stack.

At the end the residual sum must be zero by the nonnegative prefix
property. There are exactly a−b pieces. As a>b, append this balanced
prefix to the final run and begin at the first surviving center.
[This second rotation](SquareFold/TokenCircle.lean) preserves the
entire circular order, and also each color's order separately.

In each run pair its two lists by ordinal. At partner i the prefix
already has at least i centers. [The ordinal proof](SquareFold/TokenOrdinal.lean)
also shows that between center i and partner j with i<j there is
another partner. [The slot list](SquareFold/TokenSlots.lean) has
a columns, b of them marked, rank zero on each plain center and
ranks one through the run length on marked columns.

[Adjacent ranks](SquareFold/TokenSlope.lean) rise by at most one
even across the boundary between copies of the same row. If a
marked slot supplies a center because its rank is lower, or equal
with priority, every earlier slot in its run also supplies a center.
Consequently a center and a used partner in one run occur in the
correct order and cannot be consecutive in the original token list.

[The rotation regression](audit_token_rows.py) compares with the
archived forward stack on every binary token pattern of length at
most thirteen with a>b, in both readings. The zero-partner case
uses direct identity order. All 15,108 oriented rows agreed, with
45,498 plain and 68,398 marked slots. The longest tested run had
six partners.

## Accounting for one fixed priority

The manuscript averages the two tie priorities. The following
accounting works for either priority by itself. Charges here are
in half contacts. Fix two runs with lengths v,w and consider a flag
at the end of the first run. Let W(j) be 1 when that row supplies
the center against opposite rank j, and 0 otherwise. Thus W(j)
is the indicator of v < j, with equality included exactly when
the first row has priority. It is nondecreasing and W(0) = 0.

A switch loss at an opposite singleton j requires the first row
to have supplied its partner at the preceding column. For j = 1
that column is against a plain slot. The resulting loss bound is
1−W(j−1). Compare this with the discarded-singleton saving when
the final mark of the first run aligns with j itself. That saving
is 1−W(j). The difference is exactly W(j)−W(j−1). For a double
both the loss and this saving are zero, and the difference bound
is still valid. For an unflagged run the loss vanishes. This is
[the local inequality](SquareFold/SwitchCredit.lean).

[Summing over the run](SquareFold/SwitchRun.lean) leaves just
W(w) at a flagged end. At aligned ends this is precisely when
the first run supplies the center. Do the same with the other
row. The two savings are disjoint because each double mark
discards exactly one partner. [The insertion payment](SquareFold/SwitchPair.lean)
covers both residuals and leaves exactly one extra unit from
the insertion if both runs are flagged. Other unused savings
can only improve the estimate. [Summing over run pairs](SquareFold/SwitchTotal.lean)
therefore preserves an extra product of flag counts.

[The independent test](audit_switch_credit.py) compares the Lean
components with the archived priority calculations for every pair
of nonempty runs of length at most five, arbitrary singleton patterns,
both flags and either priority. All 30,752 tests agreed. Equality
including the extra unit occurred 1,274 times. In 574 tests the
discard savings alone would not have paid for the loss.

[Shift enumeration](SquareFold/SwitchShift.lean) counts each ordered
pair of positions once. [Extracting the ranked marks](SquareFold/SwitchRows.lean)
from the actual slots recovers the run lists in the comparison.
[Column charges](SquareFold/SwitchColumn.lean) sum both offers,
deduct four per double mark, and refund one for a discarded singleton.
[Row prices](SquareFold/SwitchFace.lean) sum to L+2b per copy,
where L counts all partner sites and b the partner units.

[Reading.estimate](SquareFold/SwitchEstimate.lean) concludes that
the column charges over all a shifts, less the modeled losses and
plus the modeled end insertions, are at least

    2a(L+2b) − 4b² + flags(A) flags(B).

This is an accounting result. The [directed implication](SquareFold/SwitchDirected.lean)
still requires an upper bound on these adjusted charges by 2aT+4p.
That proof needs actual ordered rows and flags, the switch and
insertion geometry, the split into two nested lists per shift,
their physical drawing and the bound on losses at the ends.

A single-worker fresh replay of `SquareFold.SwitchDirected` at
1395891 passed in 97.67 seconds with 1,698,709,504 bytes maximum
resident memory.

## Physical token inventories

The X centers are fixed in both directions. In each reading put the
Y token at its last site. [The tip bijection](SquareFold/TokenTips.lean)
recovers its head by subtracting two exactly when a double starts
there. This preserves the number of units and the total number of
Y sites. [Merging the inventories](SquareFold/TokenMerge.lean) by
their last positions preserves both projections and has no ties.
[The two readings](SquareFold/TokenReading.lean) therefore have the
same a, b and L for every pair of disjoint arms with a>b. Mark a
run end when the next position in this reading is a surviving center.
A crossing of the padding cannot be a one-step advance.

The first physical regression exposed a center-choice discrepancy.
On HHHPPPH with X even, the earlier definition used positions 2
and 6, while the archived scan uses 0 and 6. The distinction
changes the two bills. The corrected definition uses reverse-unit
tips for X and proves the forward greedy rule in `center_forward`.
[The regression](audit_readings.py) now compares the exact center
and partner-tip orders, ranks, flagged locations and counts, and
both adjusted prices against the archived generator before splitting.
It passed on 738 unequal cases with nonempty partner lists from
exhaustive words through length nine and 400 seeded longer words.
There were 4,870 shifts counting priorities, 587 inputs with a flag,
176 flagged in both directions, and 439 with distinct priority bills.

[The remaining alignment statement](SquareFold/AlignmentBridge.lean)
uses these specific physical rows. For a hard request it suffices
to show that one priority has adjusted total at most 2aT+4p, with
p the actual number of edges from the fixed centers to the opposite
arm. The [root reduction](SquareFold.lean) is `from_rows`. No
drawing theorem for this adjusted total has yet been assumed away.

## Ordered offers for each shift

[Attach the preceding run to each plain slot](SquareFold/AlignCell.lean).
Empty runs leave no entry. This is a rotation of the list of pieces
by one step backwards, so [the ordinary slots are unchanged](SquareFold/AlignRow.lean)
and the nonempty predecessors are a permutation of the run list.
A plain slot also remembers the last partner site of that run.

[Emit at most one match per column](SquareFold/AlignEmit.lean). At a
double mark, use the center from the lower rank with the chosen
priority on ties. At a single mark the opposite center is plain.
The preceding rank on the marked side is the current rank minus
one, including rank zero before the first mark. Hence the plain
center's predecessor and the current mark determine the singleton
deduction. When both slots are plain, their two predecessor
records determine any end insertion. Use the final site of the
discarded partner against the opposite plain center. This places
the insertion in the column it consumes, which can move a final
insertion to the start of the cyclic list.

[Summing over the two rows](SquareFold/AlignTaxes.lean) gives
exactly the two deduction sums and one insertion sum. The
[ordered-list theorem](SquareFold/AlignLists.lean) proves that
the sum of emitted charges is the adjusted total and that each
shift emits at most a matches. It also proves a summation identity
for arbitrary weights on matches, used to handle backbone edges.

[The independent comparison](audit_offers.py) reconstructs the
archived output, allowing just the specified boundary insertion
move. It checks orientation, center, tip, multiplicity, charge
and insertion status. All 4,870 shifted lists agreed, covering
19,203 matches, 919 insertions, 2,034 singleton deductions and
745 insertions across the list boundary.

## Backbone budget over shifts

[AlignEdges](SquareFold/AlignEdges.lean) uses signed coordinates in
the two opposite readings. Two sites are backbone neighbors exactly
when their sum is 1 or −1. Count both sites of a double by counting
its tip and the site two steps before its tip. The latter contributions
are indexed bijectively by pair starts. Thus for each center the sum
over all partner units equals the sum over all selected Y sites.

[AlignProduct](SquareFold/AlignProduct.lean) lifts this identity to
cells. Each orientation of the full Cartesian product counts exactly
p actual edges. [AlignBudget](SquareFold/AlignBudget.lean) gives an
ordinary match a budget of two half contacts per incident edge.
Each aligned column uses at most the sum of its two possible incidence
counts. Summing over the shifts at one fixed priority counts every
column pair once, so the total budget is at most 4p half contacts.

The adjusted price subtracts this budget from the charge. Insertions
get zero budget by definition. Their geometric freedom from unit caps
still needs proof. If the adjusted price of each list before splitting
is at most 2(2v+1), summation proves Alignment.Bound at score v.
The expanded [independent check](audit_offers.py) compares even the
zero budgets to the real sequence edges, including both sites of each
double. It found 4,285 incidences within 7,064 allowed over the sample,
no insertion adjacency, and no excess for either priority on any word.
The complete build and 636 axiom checks passed.

## Discrete circular split

[ArcTurns](SquareFold/ArcTurns.lean) replaces the manuscript's circle
interpolation with an integer argument. Use the two signed *first*
coordinates x,y of each match. Put b = 1 if x+y ≥ 0 and 0 otherwise.
The inner span is nb−x−y. From one match to the next let d and e be
the raw coordinate differences, adding n for each nonincrease. The
number j of these additions plus the change in b is nonnegative.
Indeed a drop in b forces at least one coordinate to decrease. Then

    d + e + next span = current span + n j.

Thus j = 0 yields exact nesting. If each arm can be rotated to strictly
increasing order, it contributes at most one nonincrease around the
circle, including the closing edge. The changes in b cancel. The
[cyclic sum](SquareFold/ArcSum.lean) of j is at most two.
[Cutting](SquareFold/ArcSplit.lean) at positive transitions gives
at most two intact chains and preserves any local relation that holds
in every rotation. This also covers an empty list or just one match.

[The executable splitter](SquareFold/ArcCompute.lean) searches at most
length + 1 rotations for internal sum ≤ 1, then at most length + 1
split points for two internal sums of zero. Lean proves it succeeds
under the order hypothesis and that no match is lost.
[ArcBridge](SquareFold/ArcBridge.lean) and [from_arcs](SquareFold.lean)
reduce the unequal comparison to this order hypothesis and a bound of
2v+1 on each computed nested part. The hypotheses still require proof
for the actual generator and drawing algorithm.

The [archive comparison](audit_offers.py) called the old split routine
on its original unrotated input. It checked both complete linear pieces
up to exchange, with no rotation within a piece. All 526 one-piece
and 4,344 two-piece cases matched. The full build and 671 declaration
audits passed with only standard axioms.

## Last double and cap payments

[ArcCap](SquareFold/ArcCap.lean) expresses both closing lengths in
terms of the sum s of center and tip and the partner width w (0 or 2).
The representative sum is s−w. With padding and opposite parity the
inner span G is in (0,n), the opening arc is n−G and the final arc is
G−w. If G−w ≤ 0 then w = 2 and s = 1. Both partner sites neighbor the
center, covering the entire price of four. If the opening arc has
length one then s = w+1. If the final arc has length one then s = −1.
The two losses together are bounded by twice the incidence count,
including for a single match. This uses the explicit Shape hypothesis,
which includes the correct incidence count for insertions.

[ArcTrim](SquareFold/ArcTrim.lean) implements the deletion of at most
the final match. Its theorem trim_bill bounds the original adjusted
price by the retained total charge minus the two endpoint losses.
[ArcEntry](SquareFold/ArcEntry.lean) measures d and e from the last
sites of the preceding match. For nested consecutive matches the
preceding final arc has length d+e plus the next span. Every allowed
entry gives d+e ≥ 4. Thus all nonfinal matches have clearance ≥ 5
and every retained match has positive clearance.

[ArcRules](SquareFold/ArcRules.lean) proves the opening price bound for
every emission. For a list satisfying Geometry, it supplies both trimmed
lists with the local hypotheses of the drawing lemma and reduces the
remaining comparison to their bills. Drawable records these local
conditions. It does not assert the existence of a fold or that the
sites occur in the requested word.

The independent test now checks trimming, caps, floor division and both
actual advances against the archived routines. It passed with 477
dropped doubles, 3,331 unit caps and 9,989 transitions. The root build
and 694 declaration audits passed.

## Physical shape of every emission

[PlainNext](SquareFold/PlainNext.lean) rotates the inventory to a
surviving center. The next token, if any, is another center because
a balanced run cannot begin with a partner. In the sorted inventory,
if any larger token exists, the circular successor is the least such
token. Consequently a Y site one step after a surviving center would
force a center within three steps. This covers a Y double whose tip is
two steps farther on. [PlainGap](SquareFold/PlainGap.lean) excludes
this situation using four-step center separation.

[PlainColor](SquareFold/PlainColor.lean) proves that separation from
the selected parity and fixed center rule, for both directions.
[PlainCells](SquareFold/PlainCells.lean) recovers the precise physical
inventories from cell membership, including the final partner tip of
a flagged run and the center one step later.

To check [an insertion](SquareFold/PlainOrigin.lean), write x for its
plain center and y for its partner in the opposite reading. If x+y=1,
the centers −x and y+1 would differ by two in the partner reading.
If x+y=−1, the partner −y would follow the plain center x by one step.
Both are impossible. The zero budget is therefore exact.
[PlainPlan](SquareFold/PlainPlan.lean) proves Origin and Shape for
every emitted match of the physical rows at every shift and priority.
The only remaining fields of Geometry are the two arm orders and the
local entry rules on the pieces.

All 723 declaration audits and the complete build passed. A fresh
one-worker kernel replay through ArcRules at dd2d927 passed in 132 s
with 3.05 GB peak resident memory.

## Circular order of column markers

Keep one token per column in each row. In a plain column keep its
center as an order marker. In a marked column keep the supplying
center or the tip of the supplying partner. These markers include
columns which will disappear and the skipped center of an insertion.

[TraceRank](SquareFold/TraceRank.lean) shows that every opposite
window lies in a doubled row and that the center-supplying indices
of a marked run are precisely an initial segment. Thus the
[projected run](SquareFold/TraceRoute.lean) consists of the first k
centers followed by all partners after rank k.
[TracePiece](SquareFold/TracePiece.lean) proves this is a sublist of
the underlying tokens. For k positive the kth partner lies after
the first k centers and separates the selected groups. For k zero
a nonempty run starts with an unselected center.

[TraceRoom](SquareFold/TraceRoom.lean) makes the separation precise.
No two successive tokens of the original inventory can be a selected
center followed by a selected partner. [TraceRows](SquareFold/TraceRows.lean)
proves this survives concatenation and the seam, since each piece
begins with a center. [TracePlan](SquareFold/TracePlan.lean) applies
both conclusions to each entire aligned row. They persist under
sublist selection. Moving an insertion or a double back from its
order marker to its true first site remains a separate step.
The complete build and 750 axiom checks passed.

## Markers of the actual matches

[MarkerSeam](SquareFold/MarkerSeam.lean) identifies the previous piece
in the circular zip, including a sole piece following itself. A nonempty
balanced run ends in a partner, since a final center would leave a prefix
with negative balance. [MarkerFlag](SquareFold/MarkerFlag.lean) expands
the two consecutive pieces. The recorded final tip and the current plain
center are successive tokens. A flag guarantees a center one step after
the tip, so the sorted successor must be this very center.

[MarkerEmit](SquareFold/MarkerEmit.lean) and
[MarkerPlan](SquareFold/MarkerPlan.lean) recover each emitted marker
from the match alone. A center uses its own position, an ordinary
partner its tip, and an inserted partner the plain center one step
later. Removing the unused columns preserves order and separation.
The theorem plan_anchor_order concerns these markers. The transfer
to actual first sites is still needed. All 764 axiom checks and
the complete build passed.

## Exclusion of reused partner tips

[PriorChain](SquareFold/PriorChain.lean) checks circular predecessor
relations on two concatenated copies, so even a singleton has a
predecessor. [PriorPart](SquareFold/PriorPart.lean) proves that a
plain cell recording a previous run follows the marked cell carrying
the recorded tip and the recorded final rank. The proof is unaffected
by rotating the opposite row. [PriorUnique](SquareFold/PriorUnique.lean)
recovers a simultaneous predecessor and proves uniqueness of a marked
column with any specified partner tip on either side.

When an insertion uses the tip in one row, the rank comparison and
priority at the immediately preceding column used the center in that
row. That column is the only possible source of the corresponding
ordinary tip marker. Thus [plan_unused](SquareFold/PriorUnused.lean)
excludes that marker from the entire alignment. The full build and
780 axiom checks passed.

## Physical nesting at every shift

[HeadRoom](SquareFold/HeadRoom.lean) turns the no-adjacent-token
condition into a one-step exclusion in physical coordinates.
[HeadMove](SquareFold/HeadMove.lean) transfers strict order from
markers to first sites, by the following four cases.

* Center markers are four apart. An inserted site moves back one.
* A later partner marker cannot be one step after an earlier center
  marker by the separation condition. Parity makes the gap at least
  three, so even a two-step move back preserves strict order.
* A later center marker can move back one only for an insertion,
  whose tip is excluded from the partner markers.
* Two partner markers differ by at least two. Equality cannot cause
  a collision because the earlier tip cannot also start a pair.

[HeadPlan](SquareFold/HeadPlan.lean) checks these cases against every
actual emission. The theorem [physical_parts](SquareFold/HeadBridge.lean)
proves that at every shift and either priority, the executable splitter
on opposite-parity physical inputs returns two nested chains. No
cyclic order assumption remains. The new root reduction
[from_drawings](SquareFold.lean) leaves local entry rules and a score
comparison on trimmed lists of bill greater than five in the directed
part. Smaller bills follow from the score convention. Full build and
795 axiom checks passed.

## All local distance bounds

[EntryLength](SquareFold/EntryLength.lean) measures the advances d,e
to the new center and partner from the last sites on those arms.
A wrap contributes at least five steps. Without a switch centers
advance at least four. Partner tips are never two apart by the
pairing recurrence. Equal tips cannot be used once as an insertion
and once ordinarily by plan_unused. Hence advancing to a new partner
takes at least two steps for a double and four for a singleton.
[EntryPartners](SquareFold/EntryPartners.lean) proves the entire
unchanged-orientation entry rule.

[EntryRoom](SquareFold/EntryRoom.lean) shows that a later partner
marker lies at least five steps after a center marker. There is an
intervening token, which is either a center four or more steps after
the first or a partner four or more steps before the second.
[EntrySwitch](SquareFold/EntrySwitch.lean) obtains the required odd
advances on a switch. A new partner is at least three steps away
and at least five for an ordinary singleton. A new center is at
least one step away. Equality requires that the preceding partner
was ordinary and that the new center is exactly one beyond its tip.
An insertion has its own distinct skipped center there instead.

[EntryPrice](SquareFold/EntryPrice.lean) reduces the switch table
to two implications, Discount and Paired. The complete build and
813 axiom checks passed. A one-worker fresh kernel replay through
HeadBridge at 02f9ddf passed in 126 s with 3.05 GB peak resident
memory.

## Two-credit insertions

[PairedPlan](SquareFold/PairedPlan.lean) identifies the ordinary
emission immediately before an insertion. If the insertion price
exceeds one, both flags hold. Hence the partner of the preceding
ordinary match ends precisely one step before the inserted center.
[PairedFilter](SquareFold/PairedFilter.lean) proves that filtering
empty columns preserves this predecessor because the rule itself
requires it to be nonempty. The resulting Paired relation holds
in every rotation and hence in both computed pieces. The full build
and 820 declaration audits passed.

## Certified directed entry table

[DiscountStep](SquareFold/DiscountStep.lean) shows that the next cell
either increments rank or is a plain at rank zero. A reset with no
prior record requires the previous column also to be plain.
[DiscountLink](SquareFold/DiscountLink.lean) uses the ordered full
marker list to recover adjacency. An ordinary partner and the
following center one step later cannot have another marker between
them, even in the columns discarded by filtering.

[DiscountFlag](SquareFold/DiscountFlag.lean) shows that the receiving
center is plain. Otherwise both ranks increment, preserving the
previous comparison and precluding a switch. The new plain record
points to the used tip. Its flag holds because the center is exactly
one later. The marked opposite rank increased by one, so the win
indicator in the pricing formula is zero and the charge loses one.
[DiscountPlan](SquareFold/DiscountPlan.lean) verifies both orientations
against emit, establishing Discount.

[EntryBridge](SquareFold/EntryBridge.lean) proves the complete entry
rule in every rotation. For either computed and trimmed list,
drawn_arms supplies nesting, physical origins, exact edge accounting,
positive clearance, opening prices and every transition of the local
table for all words and both priorities. These are the input hypotheses
for the directed drawing lemma. Constructing a legal fold at the stated
price is still open. The root reduction [from_scores](SquareFold.lean)
now only asks for score coverage of the concrete bills within this
directed part. The complete build and 839 axiom checks passed.

## One winning directed list

[DirectedChoice](SquareFold/DirectedChoice.lean) uses the fixed priority
favoring the first row. The bound proved for that priority alone is
sufficient. Take both trimmed pieces at each shift and start the
comparison with an empty list. Scan in increasing shift order, keeping
the earlier draft on an equal bill. There are exactly twice as many
candidates as centers. Lean proves the winner still has all local
drawing conditions and every physical origin. Its bill dominates every
bill in this family. This is a proved deterministic selection rule.
The cost bound on the final tape implementation remains open.

[DirectedWinner](SquareFold/DirectedWinner.lean) returns the empty list
for the unused equal-count case. For the others, a single fold paying
the winning bill above five achieves the necessary coverage. The
actual number of selected contacts must be at least the floor of half
that bill. Comparing this fold with the insertion candidate and any
other proposal by their selected contacts preserves coverage. The new
root reduction is [from_winner](SquareFold.lean). Its premise PaysWinner
is the remaining directed drawing obligation, not a supplied axiom.

The [regression test](audit_offers.py) compares the winner's bill with
the independent maximum at the first priority in the archived code.
All 738 winning bills agreed. All 4,870 alignment comparisons also
passed. The complete build and 850 axiom checks passed. A fresh
single-worker kernel replay of EntryBridge and its imports at 2e3c3be
passed in 129 seconds with 3.06 GB peak resident memory.

## Directed moves on physical arms

For a directed list we keep left and right in their original physical
order. One replay digit can choose either as the local center. Reflection
changes the face and swaps the two lists, then undoes that change on
exit. This avoids changing coordinates of a partially built fold when
the role of center changes.

[Short routes](SquareFold/DirectedShort.lean) fill the missing unit-gap
cases. Two unit steps use the straight rung, subject to the inner cap
loss. Against an odd partner of length at least three a free facing ray
allows an additional same-arm contact. Turning onto a further partner
two steps away, or starting from the vertical face, uses the corresponding
proved bent tiles. The other orientation follows by reflection.
[Route soundness](SquareFold/DirectedRoutes.lean) covers the ordinary
even and odd tables too. The entries give twice the number of contacts.

A [strand](SquareFold/DirectedStrand.lean) records positive physical
gaps, their certified compressed sizes and selected endpoints. Split
both strands at the prefixes chosen by the [decoder](SquareFold/DirectedMove.lean).
Use route soundness and shift the origin for the remaining endpoints.
Each [pass](SquareFold/DirectedPass.lean) can thus be attached to any
continuation in the smaller interval. The lost rung at unit separation
is charged by the difference of the two boundary corrections, so these
charges telescope over a sequence of moves. Weakening rays or lowering
the recorded balance preserves this interpretation. The result
`Pending.follow_ok` applies to arbitrary input records and decoded
paths. The finite closure and the connection to winning lists are separate.

## Directed switch closure

[The checker](SquareFold/DirectedCheck.lean) uses one root and physical
left and right copies of the 25 nonroot states from the archived
`replay_switch_ends.py`. There are four first inputs, then nine inputs
per state. On a switch both pending spans must be even. Forgetting any
nonempty pending list increases the incoming lower bound on its arm by
two. A retained target record needs a path from a named source record,
with exactly its pending lists, enough free rays and at least its balance.
The checker also requires a record of balance at least −1 in every state.

Induct on the input history. The root record has the empty path. At the
next input each target record gets a path by extending the named source
path and weakening the result. This preserves support of the whole
target state. Thus every legal history has a path with final balance
at least −1. Different records may have different paths, so one need
not commit to an online choice.

[Python](generate_directed.py) merely proposes the 51 nodes, 285 retained
records, 454 transitions and 1,264 path witnesses. Run
`python3 generate_directed.py --check` to reproduce the data.
[Bank.checked](SquareFold/DirectedBank.lean) recomputes them by kernel
reduction. Separate negative tests checked rejection of a root edge to
the wrong orientation, an incorrect double opening, a zeroed switch
path and omission of the last state's tickets.

## Directed histories pay contacts

[At a switch](SquareFold/DirectedSeed.lean) the physical pending
distance on an arm has the parity of its compressed span. If the
backlog is nonempty and that span is even, the physical distance is
at least two. Absorb it into the next gap, increasing its lower bound
by two. The new bound is at least three, so no exact small distance
is required. Without a switch append the incoming strands unchanged.

[The front](SquareFold/DirectedFront.lean) keeps the free interval
between the last offered sites common to all paths, while the exposed
anchors depend on which sites that path has consumed. After adding
a feed the price subtraction cancels the increased accumulated cost.
After a move, the pass lemma pulls any continuation back to the old
anchors, preserving the contact inequality. At termination the free
interval is positive and no longer than the remaining anchor span,
so its loss covers any unpaid unit rung.

[A layout](SquareFold/DirectedLayout.lean) supplies the initial marked
positions and each later pair of physical strands with positive room.
These data imply legality. Use the checked bank to choose a path, apply
the front argument by induction, and stop. If the total price is T,
the opening adjustment K and the final gap C, the resulting fold pays
at least (T + K − loss(C) − 1)/2 contacts in the specified set. This
is an existence statement. It leaves algorithmic extraction separate.

## Directed sites and opening

A [marked match](SquareFold/DirectedSites.lean) has its two heads
and both final sites on the selected board. Recover the center from
the subset of selected centers and both partner sites from the
origin proof. Left coordinates are actual indices. Right coordinates
are their negatives. Adding the span to the left head reaches the
right head modulo the board period. The same identity with an offset
gives the last partner. This handles both lifts across the cut.

[Open the layout](SquareFold/DirectedOpening.lean) by placing the
heads at distance equal to the span. It is odd and strictly between
zero and the period. The extra advances are zero or two and sum to
the width, leaving exactly the positive inner span. The initial
placement theorem for the padded circle can therefore be reused with
zero bonus and the prescribed outer loss. Every opening digit either
leaves the extra site pending or consumes it in the opening tile.

## Directed winner pays its bill

[Compress an entry](SquareFold/DirectedCode.lean) as follows. With
unchanged center orientation use four on the center arm, and four
or an exact two on the partner arm. At a switch use one or three on
the center arm. For a singleton partner distinguish three from five
or more. For a double use three for all odd partner distances. This
is precisely the price distinction needed at a switch. In all cases
the letter pays at least the charge on the match.

[Restore physical order](SquareFold/DirectedAdvance.lean) by putting
the center on the specified arm. The lead distance on each side is
the corresponding head advance less the old extra distance. The two
leads plus the new span equal the old inner distance. A lifted left
advance changes a representative by at most one period. Nesting
therefore identifies the right sites too, using the right-head identity
at the new match. Append the extra sites after the leads to obtain
[the two strands](SquareFold/DirectedHistory.lean). They leave exactly
the new inner distance and satisfy the decoder's input assumptions.

[Induct along the list](SquareFold/DirectedPaid.lean) with the sum of
charges less the outer loss. Stopping at the last match subtracts
the inner loss and leaves at most one half-contact unpaid. The empty
list uses the straight line. Applying this to `winningList_ok` proves
`pay_winner` for all words and requests, including bills at most five.
`winner_exists` uses choice, as does the earlier insertion witness.
Neither choice supplies the required polynomial tape computation.

## Joint coverage of the large range

[Joint coverage](SquareFold/JointCoverage.lean) combines two families
on the very same selected set. Compare the seeded insertion candidate
with the better of the directed winner and an arbitrary additional
candidate, keeping the first in a tie. The selected score dominates
both estimates. The winner covers both trimmed bills at its priority
for each offset. The proved cyclic and token sums therefore give the
center bound, while the seeded fold gives both insertion inequalities.

Every large request uses exactly these inequalities. The product
ledger and the large arithmetic theorem prove the stronger bound
69 times the capacity is at most 200 times the number of selected
contacts. Restore the remaining H sites and apply the capacity upper
bound to any legal competitor. This is `Plans.Basic.against_large`
for at least 450 H sites in each index parity. The same estimates
prove all 122 middle entries marked `Middle.easy`, with no hypothesis
about short cases, flags or the other entries.

`joint_coverage` supplies both candidates uniformly by choice. The
score statement is independent of the third candidate. A final
algorithmic proof must exhibit efficient witnesses for the comparison
or prove the time bound for an equivalent construction.

## Two matrices before flags

Use both marked insertion comparisons already certified for every
basic request. Write J and D for the two integer expressions at a
failing score, u for the total backbone incidence and q for either
directed incidence. The two complementary readings obey
q² − 3q ≤ 12u − 3J. This uses the half-credit inequality, the
isolation bound and cancellation of the two run terms. It requires
no estimate on flags. Completing the square and checking the last
possible odd split give 12J ≤ 729 and u ≤ adjusted(J). Also D ≤ 4u.

[MatrixScore](SquareFold/MatrixScore.lean) derives these necessary
conditions directly from the ordinary ledger and the two physical
matrices. [MatrixTable](SquareFold/MatrixTable.lean) checks 11 more
indices. In both population orders, the previous cubic tail and finite
bounds on the two unit counts reduce the calculation to cells where
either 729 < 12J or 4 adjusted(J) < D. Either contradicts failure.
The extra indices are 77, 95, 107, 116, 125, 134, 151, 160, 172,
198 and 207.

[BasicMiddle](SquareFold/BasicMiddle.lean) combines these cells with
the earlier 122 for a total of 133. The kernel counts 36 remaining
flag entries and 123 finer ones. The root `from_basic` now requires
the flag implication only on the 36 entries and only if the chosen
fold scores below the required integer. It still requires an efficient
construction for the same plans. The earlier L56 handoff miscounted
the original flag group by one. The two original lists have 34 and
13 entries, giving 47 in all before removing 11.

## Credit from separated centers

This refinement uses the same drawings and the original target ratio.
The argument saves three more middle cases. It avoids proving the
stronger flag comparison for them.

Let q count the marks in one orientation. Suppose P of the marks have
their X sites in the retained centers and P ≥ 6. No two centers differ
by two in the word. Reflection gives the same separation on the marked
Y sites. For each doubly marked unit choose its first mark if it does
not belong to this subset and its second mark otherwise. These choices
are distinct and outside the subset. Thus, writing f,g for the doubly
marked counts, P ≤ q−f and P ≤ q−g.
[SpacedMarks](SquareFold/SpacedMarks.lean) proves the injection.

Write s = max(q−f,q−g), and c,d for the two short first-only counts,
i,j for the second-only counts. In the notation of the manuscript the
long doubly marked counts satisfy n ≤ f and m ≤ g. The forced partners
give d ≤ A+n and c ≤ B+m. Consequently i,j are each at most s−c−d.
The second-credit term S = A(q−g−j)+(f+c)B+nd+cm is at least c²+d².
Putting z = c+d gives

    cj+di−S ≤ z(s−z)−z²/2 ≤ s²/6.

In the credit maximum keep the first product and the signed argument
of the nonnegative correction. The rectangle is at least Ps. The two
opening costs and the correction cost at most 3s after the overlap
rebate. Hence 6G ≥ 6Ps−s²−18s. If s ≤ 2P, the difference from
5P²−18P is (s−P)(5P−s−18) ≥ 0. Otherwise q ≥ s > 2P and the
earlier half-credit bound suffices.
[SpacedCredit](SquareFold/SpacedCredit.lean) proves both cases.

[SpacedBridge](SquareFold/SpacedBridge.lean) uses the exact incidence
of retained centers in the unequal-unit case. The directed bound
gives D ≤ four times this incidence. At least one reading then has
P = ceil(D/8) marks at centers or more. The integer failure test
uses D at the failure threshold, which only lowers the requirement.
The insertion inequalities give 2G ≤ 12u−3J for **each** reading.
[SpacedScore](SquareFold/SpacedScore.lean) and
[SpacedTable](SquareFold/SpacedTable.lean) check the contradiction at
indices 86, 190 and 237. The 136 covered middle requests and the
large case use the same two drawing families. The new root
`from_centered` still needs 33 flag cases, 123 finer entries, short
coverage and a machine bound.

Independent check, run with `python3 audit_spaced.py` after the build.
The archive's scalar calculation satisfied the new bound on 608,877
oriented profiles with six to fourteen marks, using the largest subset
size consistent with the two counts of doubly marked units. Direct
enumeration over the two unit counts and backbone incidence, without
the cubic or square-root cutoff, matched the two lists of exclusions
on all 292 indices. These diagnostics supply no Lean assumptions.

## Remembering the previous double

The [S93 checker](SquareFold/PriorCheck.lean) keeps the center mode and
one bit saying whether the last offered partner had two sites. The bit
is computed from that partner's list length even if the decoder has
already consumed both sites. When roles stay the same, a previous
double permits both a six-half-contact double match and the four-unit
charge for a restored X against a singleton Y. At a switch, the old
pending spans must be even and the skip rule is unchanged.

As before, each target record must have its own path from the preceding
state. The target mode and bit must both agree with the input. Induction
therefore supports all target records, including one that can stop with
balance at least −1. [The certificate](SquareFold/PriorBank.lean) expands
the 50 noninitial states of the normalized archive into both physical
orientations. It has 101 states with the root, 849 records, 1,580
transitions and 5,348 checked paths. Reproduce the data with
`python3 generate_prior.py --check`. Kernel tests in Audit.lean reject
a flipped memory bit and an incomplete double opening and distinguish
the two possible prior bits on an entry that requires a double.

[Layout.bound](SquareFold/PriorLayout.lean) interprets these paths as
actual folds. The opening proof only needed positive remaining gaps on
each arm, so the previous two-arm geometry now serves both alphabets.
The resulting bound has the original opening and closing corrections.

## Restored sites and both cap losses

Attach a gain g to an original offer, at most one for a singleton
partner or two for a double partner. When positive, use the selected
site two steps earlier than the X center. Only its arm's incoming head
shifts. The final sites and the entire inner arc stay fixed. Thus one
can keep the split into nested lists computed on the original heads.

[Physical placement](SquareFold/PriorSite.lean) requires actual
membership of the center, the restored site when used and both ends
of the partner in their respective parity selections. Apply the
padded-word distance bound at the two earliest sites as well as the
two last sites. The former check matters when the earliest sites on
both arms have moved two positions.

[The cap calculation](SquareFold/PriorCaps.lean) uses all backbone
incidences between the used sites, including those of insertions.
If the inner span is nonpositive, the partner is double and the sum
of final coordinates is one. If the outer span is nonpositive,
X has been restored and this sum is one more than the partner
width. In either case the two or three incidences pay the entire
charge of the skipped match. A unit inner cap requires sum −1, a
unit outer cap requires sum one plus both widths, and these are
distinct. In each case a backbone edge covers the lost rung.

## Paying a restored circle

[Open at the two actual heads](SquareFold/PriorOpening.lean). The
outer span lost two exactly when the center was restored. An opening
against a double can pay six half-contacts. Against a singleton it
can pay four. [Entry coding](SquareFold/PriorCode.lean) reuses the
ordinary entries when no site was added. For a restored offer the
incoming center distance must have been at least three. Subtract
two, retaining either the exact short step or the proper long
parity. [The price proof](SquareFold/PriorEntry.lean) uses the
preceding same-role double for either a restored singleton match or
a second unit of gain. A switch into a restored double earns at most
one extra. [Appending the two strands](SquareFold/PriorStep.lean)
lands at exactly the old final sites, so no displacement accumulates.

[A history](SquareFold/PriorHistory.lean) maintains the sum of charges
net of backbone costs, with a reserve for stopping at the current
inner endpoint. A new match covers its own reserve. An unopenable
match can be skipped at the beginning by the cap calculation. After
opening, any match with an invalid inner span must be the last one
since two positive advances and the next positive span would otherwise
fit inside it. Its net contribution is nonpositive.

[Pay the nested list](SquareFold/PriorPaid.lean) by stopping, then
apply the original two-arc decomposition and take the better of the
two actual folds. Thus on opposite-parity sets A and B, every cyclic
alignment with physical membership, one turn on each arm, and the
local restoration conditions has a fold paying V contacts on A ∪ B
with total net charge at most 4V + 2. The geometry does not assume
a comparison over shifts. That comparison and the token-row
hypotheses are separate steps in the flag proof.

## Paying flags from marked insertions

For each reading group X and Y separately, with a singleton first
in every odd cluster. Call an X tip r exposed if Y contains r−1
and omits r+1 in signed reading coordinates. We use an upper bound
for any number i of exposed tips. This replaces the separate symmetric
flag drawing argument for this particular comparison.

Each exposure marks r in X and −r in the reflected Y inventory.
On X it is a second site or a singleton, excluding the first sites
of doubly marked units and the short first-only marks. On the
reflected Y side the missing r+1 means the marked site has no
predecessor at distance two. The same two counts are therefore
excluded, counting just one mark from each fully marked unit.
Thus i ≤ q−f−c and i ≤ q−g−d in the existing matrix notation.
The proof of [both counts](SquareFold/FlagSites.lean) works for
arbitrary finite signed sets.

Multiplying the two nonnegative bounds gives a rectangle covered
by the main credit before opening deductions. Indeed the deductions
for short entries c and d fit since the second-only counts on X
and Y are at most q−f−c and q−g−d. The opening deductions total
at most 2q. The [matrix lemma](SquareFold/FlagCredit.lean) now gives
i(i−3) when 2q ≤ 3i. For 2q > 3i and i > 3 the earlier half bound
(q²−3q)/2 suffices. For i ≤ 3 use nonnegativity of K.

Each pair of nonempty bins contributes at least one to the sum of
minimum lengths. Hence the marked comparison covers the preferred
credit and therefore both credits. [Joint.exposed](SquareFold/FlagBudget.lean)
bounds the obstruction for the larger of the two counts by K at
the same witnessed score. It needs only the full-arm comparisons
in Joint. Actual flag membership and the directed price estimate
are separate tasks.

The full build and 1,020 declaration audits passed. The L61 fresh
kernel replay of SquareFold.PriorPaid passed in 139.75 s with
3,310,010,368 bytes maximum RSS. As an independent diagnostic,
`python3 audit_flags.py` uses cyclic adjacent cancellations on all
18-site masks in both directions and both parity assignments.
Of 355,988 positive rows, 82,120 had strictly more exposures than
flags and 352 had at least four exposures. Additional families
exercise each count from 4 to 100 simultaneous flags. The tests
supply no Lean assumptions.

## Actual flags in the two readings

[PriorReading](SquareFold/PriorReading.lean) regroups X independently
for each signed direction. Select just the tips of the resulting X
units. These sites are separated, so applying the earlier center
operation to this subset fixes it. Its unit count is exactly a.
The one-row lemmas now apply to each of the two selections. Both
readings have the same a, b and partner mass L.

[FlagCount](SquareFold/FlagCount.lean) gives one token to each Y
tip y with y+1 a plain center. Each flagged run has this token at
its last Y. Flattening the pieces rotates the original Y inventory,
so summing over the pieces cannot use any token twice, even across the
cut. By the plain successor lemma y+2 cannot belong to Y. Otherwise
it would give a Y tip at distance one or three after that center
before any other X tip. Hence y ↦ y+1 injects the counted tokens into
the exposed tips of L62.

[Prior.obstruction](SquareFold/PriorReading.lean) proves the first
flag inequality for the actual counts if the disjoint arms have
opposite parities, a > b and Joint holds at the comparison score.
Full build and 1,037 audits passed. The directed inequality is open.

## Retaining singleton savings

[FlagRebate](SquareFold/FlagRebate.lean) charges a switch loss
only against the savings associated with the final rank of a flagged
run. The earlier telescoping inequality bounds this charge plus
its end correction. At a pair of singleton ranks where neither can
be charged, the full unit saving survives. At every other comparison
the two charges fit in the existing discount. Summing and applying
the insertion price leaves both the flag pair and the product of
the retained singleton counts. This works for either tie priority.

[FlagSingles](SquareFold/FlagSingles.lean) counts these ranks.
The final ordinal occurs only once in a run, so each flag removes
at most one singleton. Four times the number of marks minus the
raw price gives exactly 2b−L singletons per reading. The surviving
product is at least (k−i)₊(k−j)₊.

[PriorExpense](SquareFold/PriorExpense.lean) bounds the remaining
doubled restoration estimate for nonnegative early counts p and q.
Order the two deficits as l ≤ r. If p+q ≥ l, the early term pays
yl. Otherwise 4(l−p)(r−q) ≥ 4r(l−p−q), since the difference is
4q(r−l+p). Comparing y with 4r gives the lesser of yl and 4lr.
This avoids rounding or enumerating the early counts.

[PriorLedger](SquareFold/PriorLedger.lean) sums the actual circular
offer lists. Its conditional flag_of_counts combines L63 and the
directed argument for a common witnessed score. Counts requires
the restoration lower bound over both priorities and at most 2u+x
incidences per priority over all shifts. Paid requires the individual
net score inequalities. These hypotheses still need constructive
proofs. No additional entries are counted as covered here.

The build and 1,057 declaration audits passed. The extended
`python3 audit_switch_credit.py` compared Lean with direct enumeration
of 30,752 flagged run pairs through length five including both
priorities. The retained product was positive in 23,762 cases and
the strengthened bound attained equality in 2,108.

## The full incidence bound

[PriorProducts](SquareFold/PriorProducts.lean) expands every X tip
to its entire unit, even when a shift might use just one member.
Summing a function over these units recovers the sum over the
original sites by sending each double tip to the first site two
steps earlier. After the same expansion on Y, the full product of
cells in either direction therefore has exactly u backbone edges.

[PriorCollision](SquareFold/PriorCollision.lean) uses signed plain
centers x in the forward row and y in the backward row. A forward
flag names the partner x−1. Adjacency to y requires x+y ∈ {0,2}.
The first case puts a Y site at y+1 in the backward row, violating
the plain gap. The reversed flag gives the same alternatives. Thus
a paid adjacency requires x+y=2. Then −y=x−2 is an X site and x
is a tip, making x−2 the first member of a forward double. It
determines x and y uniquely. Summing over all shifts costs at most
the number of X doubles, even allowing both choices of supplying
direction within a fixed priority.

[Prior.cap_sum](SquareFold/PriorUsage.lean) now bounds the actual
incidences by 2u+x per priority, where x denotes the number of X
doubles. The only condition on a positive gain is that the offer
is ordinary and the earlier site exists. This discharges the caps
field of Counts for every such rule. Full build and 1,075 audits
passed. The independent test `python3 audit_prior_caps.py` compared
the Lean totals with explicit bonds in 738 pairs of regrouped rows
at both priorities. It exercised 90 inserted adjacencies and restored
every ordinary double for the purpose of testing incidence counts.

## Counting gains on the actual offers

Keep each column together with its cyclic predecessor. Both projections
have the same multiplicities as the original row. [PriorWindows](SquareFold/PriorWindows.lean)
counts the X doubles, flagged predecessors, singleton partners and
double partners. A double center is eligible unless the slot is plain
after a flag. Give each eligible center of rank zero or one an early
token. Give a later eligible center weight two less the singleton
indicators on its own and the preceding slot. Every singleton is
subtracted at most twice. [PriorWeights](SquareFold/PriorWeights.lean)
therefore gives total weight at least twice the positive part of
x−k−i−p with p early tokens, and the analogous bound in the other row.

We use a restricted form of the S93 rule. When the supplying center
is early, ask for one extra against a double partner. When late and
eligible, ask only for the opposite slot's weight. Otherwise ask for
zero. In particular, some legal restorations in the archived program
are omitted. The [two-priority proof](SquareFold/PriorPrize.lean)
checks unequal ranks and ties separately. At unequal ranks only the
earlier slot can contribute an early token against a double, since
rank zero has no partner. Its two wins suffice for that term or for
the product of the two weights, each at most two. In a tie each
side supplies once, and summing the two corresponding half bounds
gives the same conclusion.

[PriorLookup](SquareFold/PriorLookup.lean) computes the gain by
two unique lookups in the cyclic rows using the actual center and
partner. An insertion has gain zero. [PriorAsk](SquareFold/PriorAsk.lean)
shows that summing these actual gains over the shifts gives the
product sum just analyzed. [Prior.counts](SquareFold/PriorGains.lean)
proves both fields of Counts for this concrete function, with no
drawing hypotheses. [from_prior](SquareFold.lean) now uses the
per-shift payment inequality for 33 indices instead of the flag
inequality itself. It remains a conditional theorem.

Full build and 1,112 declaration audits passed. The independent
`python3 audit_prior_gains.py` check matched 22,168 Lean offers on
765 row pairs and 5,248 shifts counting both priorities. The first
test version chose an insertion by the current doubly plain ranks.
After correcting the test to compare the preceding ranks, the full
rerun passed. It covered 5,416 restorations, including 1,123 gaining
two and 720 against singletons. The restricted rule earned a lower
charge than the archived algorithm on 1,393 shifts. All tested
physical memberships, turns, prices and entry conditions passed.
These diagnostics supply no Lean assumptions.

## Regrouped geometry and entry clearance

[PriorLocations](SquareFold/PriorLocations.lean) proves the required
physical membership of every used site, the correct partner width
and the local price caps. For a later center the prize loses a unit
when the receiving partner is single, so the opening bound always
fits. An inserted partner uses its tip alone.

The proof reuses the aligned traces, predecessor lemmas and marker
order of the earlier fixed-center construction. For each side take
its own selection from L63 and the actual opposite row of equal
length. [PriorTips](SquareFold/PriorTips.lean) proves that an inserted
tip cannot also label a used partner, by uniqueness of the column
carrying that tip and the comparison in the preceding column.
[PriorTurns](SquareFold/PriorTurns.lean) then transfers both orders
from the markers to the physical first-site coordinates used to split
the offers. Restoring a center leaves those split coordinates fixed.

Within one role assignment the previous spacing arguments apply
to this side's chosen set. Across a switch the earlier separation
and price rules again hold. In particular at distance one the
supplying center must be plain after a flagged run. The rank rule
both discounts the singleton price and prevents any restoration
there. [Prior.free_circle](SquareFold/PriorFree.lean) proves the
ordinary entry rule and the required clearance for a positive gain
in every rotation. The extra condition on the preceding partner
in Follows remains to be proved.

The full build and 1,157 declaration audits passed. These proofs
extend the earlier S89 plan arguments to two different choices of
X representatives. No assertion about a fixed center common to the
two directions is used.

## Simultaneous coverage of 169 middle requests

[PriorMemory](SquareFold/PriorMemory.lean) proves that any requested
gain of two or any positive gain against a singleton comes from a
supplying rank of at least two. The receiving rank is at least as
large. Both preceding slots are therefore marked, with each rank
reduced by one. The same side wins the comparison at the same tie
priority. The receiving weight forces the preceding partner to be
a double. [PriorSupport](SquareFold/PriorSupport.lean) identifies
the actual preceding offer. Since it exists in the immediately
preceding column, deleting empty columns preserves this condition.
[PriorFilter](SquareFold/PriorFilter.lean) proves Follows around the
whole circle, applies L67 and obtains a legal paying fold for every
shift, including the cut between last and first columns.

[PriorWinner](SquareFold/PriorWinner.lean) lists the 2a priority and
shift pairs and takes the largest net charge, retaining the first
trial in a tie. Its witness pays all of them. Comparing the winner
with the other families gives the same score for the flag inequalities,
the marked and unmarked insertions and the fixed-center bound.
[Regrouped](SquareFold/Regrouped.lean) now proves the 33 flag
requests without geometric hypotheses, in addition to the 136
previously covered. The count 169 and the complementary count 123
are checked by kernel reduction. The unconditional theorem
`regrouped_witness` gives one family satisfying the large bound
and every non-finer middle request for every admissible word.

The root [from_regrouped](SquareFold.lean) still requires short
coverage from 14 on, the 123 finer requests and a deterministic
polynomial-time realization for the same plans. The selection of a
shift is executable. The fold witnesses in the existence theorem
still use classical choice. This distinction is essential to the
remaining machine proof.

Full build and 1,184 declaration audits passed using only subsets of
propext, Classical.choice and Quot.sound. A fresh single-worker
kernel replay of L66 SquareFold.PriorBridge also passed in 356.60 s
with 4,559,650,816 bytes maximum RSS.

## The isolated site correction

The 123 remaining requests have numerical witnesses against the
earlier scalar tests. The manuscript proceeds to directed profiles.
The following intermediate bound handles three requests analytically
using the same drawings. Here J includes the 2m term, as in Lean's
`Middle.j`.

**Matrix bound.** In a reading with q marks, use the manuscript's
class counts f, c, i, A and g, d, j, B. Put I=f+c+i. Then

    q² ≤ 2G + 6I + 9.

The same inequality holds with I=g+d+j. Here G is the full lower
credit, including the second-credit term F. The existing half bound
proves this for q ≤ 3 or 2I ≥ q. Otherwise q ≥ 4 and A > c+i.

Here are the details of [OverlapCredit](SquareFold/OverlapCredit.lean).
Charge at most f for the subtracted minimum, and use z plus the two
positive parts for second-only overlaps to pay i. The main term in
the maximum gives

    G ≥ (q−f)(q−g) + fg − cj − di + F − 3q + f + 2g + 2i + j.

The forced long-entry counts imply F ≥ c²+d²+Ag+AB+fB.
Twice the first four terms of the right side minus q² equals

    (q−2f)(q−2g) − 2cj − 2di ≥ (A−c−i)(q−2g),

since j and d are each at most q−2g. Adding 2Ag gives at least
q(A−c−i), hence at least 4(A−c−i). Now add the remaining terms
of 2G and 6I, using 2f+c+i+A=2g+d+j+B=q. The excess over q²
is at least 2(c²−c)+2(d²−d)+2i+2B(A−1), which is nonnegative.
The swapped argument uses the same credit and the other bound on
the subtracted minimum.

**Physical meaning.** Each marked second has a preceding site two
steps earlier, as does each short first-only mark. These disjoint
sets have total size I. Their opposite sites have two selected
backbone neighbors. In signed coordinates a bond has coordinate
sum zero or minus two. The opposite sites inject into the
intersection of those two incidence sets, while their union covers
every nonisolated site. [OverlapSites](SquareFold/OverlapSites.lean)
and [OverlapIsolation](SquareFold/OverlapIsolation.lean) therefore
give I ≤ u + isolatedY − L on the X reading and the corresponding
bound on the other side. Each reading satisfies

    q² ≤ 2G + 6(u+Z−m) + 9,

since Z, the sum of minimum run lengths, is at least the smaller
isolated count and both populations are at least m.

**Elimination.** The insertion inequalities already prove
2G+6Z ≤ 6u−3J+6m. Combining them gives q² ≤ 12u−3J+9.
Adding the two readings and using their sum u gives

    (u−24)² ≤ 612−12J.

[OverlapScore](SquareFold/OverlapScore.lean) combines this with the
previous upper bound on u before the affine flag tests.
[OverlapTable](SquareFold/OverlapTable.lean) uses kernel reduction
to check indices 114, 150 and 168, corresponding to requests
(392,136), (496,172) and (548,190). The old request predicate excluded
finer cases. [OverlapBridge](SquareFold/OverlapBridge.lean) instead
derives the price comparisons directly from the three winners at
every admissible selection size.

**Audit and frontier.** The L68 fresh replay of SquareFold.Regrouped
passed in 339.69 s with maximum RSS 4,563,632,128 bytes. L69 passed
the full build and 1,213 declaration audits. The proof uses no new
axioms. Run `python3 audit_overlap.py` for an independent check.
All 616,994 relaxed profiles through 14 marks and 65,536 directed
mask tests passed. Direct integer loops considered 3,175,592,
6,379,913 and 8,578,951 count tuples at the three requests, retaining
1, 8 and 2 possibilities respectively after the preliminary
half-credit and flag checks. None survived the new bound.

The unconditional [corrected_witness](SquareFold/OverlapBridge.lean)
covers the large range and 172 middle indices. The current root
[from_corrected](SquareFold.lean) still needs short coverage, the
120 remaining profiles and a polynomial-time implementation on the
same plans. Its Corrected hypothesis has an existence proof by
choice. The numerical witnesses in Remaining are witnesses against
earlier tests only. They have no asserted physical realization.

## Exact isolation and omitted centers

[DegreeOne](SquareFold/DegreeOne.lean) proves the exact formulas in
the manuscript's section on isolated sites in a stronger, one-reading
form. Use any two sets of selected sites on the linear chain. Write
N and L for their sizes, E and F for their isolated populations,
u for the number of selected backbone edges, and q for the number
seen in the current reading. Use the actual numbers of long first
marks, including those on fully marked doubles, λX = A+n and
λY = B+m in Lean's matrix notation.

For a site x on the first arm the possible neighbors have coordinates
−x and −x−2. A mark at x in the first direction only corresponds
under negation to a mark on the second arm with no predecessor two
places earlier. Such a mark must be a first site, since a second
site has its paired predecessor. Partition these first sites by
whether the whole double is marked. This is a bijection with the
two disjoint classes counted by λY. The union of the two directed
mark sets on the first arm is in bijection with its N−E nonisolated
sites, by injectivity of its coordinate map and the signed unit-step
criterion. Count this union by all u−q sites marked in the opposite
direction and the λY remaining sites. Exchanging arms gives

    λY + u + E = q + N,       λX + u + F = q + L.

Summing over readings recovers both formulas of the paper. The
individual identities also force the difference of the two λY
counts to equal the difference of the directed edge counts, and
likewise for λX. There is no wraparound at a free end.

[Omissions](SquareFold/Omissions.lean) counts the lost edges. Let
a be the number of X centers, x = N−a, p the total number of edges
touching a center, and D the number of omitted nonisolated X sites.
In a reading with v edges touching a center, the centers are spaced
on X, hence their reflected neighbors are spaced on Y as well.
By [separated_loss](SquareFold/SpacedMarks.lean) they miss one
mark per fully marked double on each arm, so max(f,g) ≤ q−v.
The other inequality q−v ≤ D follows by mapping each missed mark
back to its nonisolated omitted X site. Consequently

    D ≥ max(max(f₊,g₊), max(f₋,g₋), ⌈(u−p)/2⌉).

A Y site adjacent to two centers would separate them by exactly
two, which is forbidden. Thus p ≤ L−F. Substituting this upper
bound and subtracting the resulting lower bound on D from x gives
the paper's d*. At most d* isolated sites are omitted. Of the
a centers at most p are nonisolated, so at least
max(E−d*, a−L+F) are isolated. The Lean statement uses the
actual isolated sets throughout.

The full build and 1,224 declaration audits passed. The separate
`python3 audit_omissions.py` check constructed all 65,536 masks of
length 16 and used both parity assignments and both readings.
Direct neighbor counts agreed in every case. Of the 131,072
ordered pairs, 20,809 had u−p = 2D with D positive. These tests
include the empty selections and endpoint H sites.

## A tighter credit budget for flags

[SurplusBridge](SquareFold/SurplusBridge.lean) combines 19 additional
requests with the cases already certified. All requests use the same
three winners. The calculation below tightens the numerical tests of
the manuscript without changing the target or adding drawing trials.

**A lower bound for the marked product.** Use the notation from
the isolated site correction. Let P be the product
(q−f)(q−g)+fg−cj−di and F the protected second credit excluding
fg. Let n and m count fully marked doubles with long entry on the
two arms. Write H = A+B. The two bounds on unpaired mixed edges
give g+j−f−i ≤ A and f+i−g−j ≤ B. With the size identities they say

    |(i−c)−(j−d)| ≤ H.

Expand the following identity and substitute q−2f−A = c+i and
q−2g−B = d+j.

    2P−q²+2(Ag+AB+fB) = qH+AB+(i−c)(j−d).

The last product is at least −H²/4 by the difference of squares.
Since AB−H²/4 = −(A−B)²/4 ≥ −qH/4, and
F ≥ c²+d²+Ag+AB+fB, we have

    2(P+F) ≥ q² + 3qH/4 + 2(c²+d²).

**Keeping the actual openings.** In the main branch of the credit
formula the short opening loss on fully marked doubles is bounded
by min(f−n,g−m). Expanding gives

    G ≥ P+F−3q+2f+2g+i+j+z+singles−min(f−n,g−m).

Set I = q−A−n. By the degree-one identity this is the number of Y
sites with both neighbors selected. Subtract q²+q from 2G+6I.
Use min(f−n,g−m) ≤ f−n and n ≤ f, then substitute the two size
identities. After subtracting a further (3q/4−5)H the lower bound
is at least

    2c² + 2(d²−d) + c + 3i + 3B + 2z + 2 singles ≥ 0.

The same argument applies to I = q−B−m on the other arm.
[Surplus](SquareFold/Surplus.lean) proves both inequalities with
integer coefficients. For q ≥ 7 the term (3q/4−5)H is nonnegative.

**An upper bound on the edge count.** Here J includes twice the
smaller target population, written M to distinguish it from the
matrix entry m. In either arm I ≤ u+Z−M for the smaller of the two
values of I, since the run sum Z is at least the smaller isolated
population. The combined insertion inequalities give
2G+6Z ≤ 6u−3J+6M. Hence q²+q ≤ 12u−3J for q ≥ 7.
If u ≥ 13, the larger directed count has q ≥ 7 and 2q ≥ u.
Consequently (u−23)² ≤ 529−12J. For u ≤ 12, the older bound
(u−27)² ≤ 729−12J gives 12J ≤ 504. In all cases

    12J ≤ 529,    u ≤ U = 23 + ⌊√(529−12J)⌋.

See [SurplusCap](SquareFold/SurplusCap.lean).

**Charging flags.** For a positive count v of actual flags in one
reading put r = q−f and s = q−g. The exposed tips give v ≤ r−c and
v ≤ s−d. If c is positive then s−j ≥ 1 by c ≤ B+m and m ≤ g.
If d is positive then r−c−i ≥ 1 by d ≤ A+n and n ≤ f. Thus

    rs−cj−di−r−s
      = (r−c−1)(s−d−1)−1 + c(s−j−1) + d(r−c−i−1)
      ≥ (v−1)²−1 = v(v−2).

This main credit is at most G. The budget after insertion therefore
bounds twice v(v−2) by 12U−3J. The [flag proof](SquareFold/TightFlags.lean)
also allows counts at most two unconditionally. In either case an
upper bound is 1+⌊√(1+max(0,⌊(12U−3J)/2⌋))⌋. Use this for the larger
flag count and the existing affine endpoint test for the smaller one.

**Verification.** [SurplusTable](SquareFold/SurplusTable.lean)
uses kernel reduction for both population orders. The full build
and all 1,248 declaration audits passed with standard axioms only.
Run `python3 audit_surplus.py` for two independent checks. All
1,367,263 profiles with individual long counts through 12 marks
passed the two new credit inequalities. Direct loops over integer
counts, including the interior flag counts, examined 317,488 tuples
after the initial bounds. The preliminary inequalities retained 813
possibilities across these requests. None survived the tightened
tests. The independent script supplies no evidence to the kernel.

**The resulting theorem for actual words.** In
[CertifiedRanges](SquareFold/CertifiedRanges.lean), `covered_words`
quantifies over an arbitrary binary HP word with free ends. One family
of plans gives a binary output decoding to an injective unit-step walk
and meeting the 69/200 inequality against every legal competitor
whenever any of these conditions holds.

* The contact budget B is at most 31.
* The budget B is at least 461.
* The budget is at least 61 and its request is one of the 191
  certified middle indices.

In particular, if the smaller H population on even and odd indices
is at most 14 or at least 230, the word is covered. The first range
uses the direct small theorem through 14. If B ≤ 31 and the minority
exceeds 14, eleven contacts suffice, and the interval construction
already supplies them. When B ≥ 461, the target ⌈69B/200⌉ is at least
160. A kernel check shows every pending middle index has target at
most 159. The finite reduction now suffices until the existing
large-input proof applies. Restoring unselected H sites cannot
decrease the score. Normalizing the walk for binary output preserves
the score and the ordinary, noncyclic legality conditions.

The theorem is about the selected constructions. The witnesses
for the best drawing families still use classical choice. Proving a
deterministic polynomial-time implementation and filling the remaining
word ranges are separate obligations in `from_budgeted`. The full
build with the range corollary and 1,253 declaration audits passed.

A single-worker fresh kernel replay of `SquareFold.SurplusScore`
and its dependencies passed in 148.55 s, with maximum resident
set size 3,324,166,144 bytes. The assembly and range corollary
were checked by the ordinary full build and axiom audit.

## Folding one run against the opposite arm

The manuscript bounds the sizes of runs by matching units on two arcs.
Here a weaker bound sufficient for an initial partition test follows
directly from the existing cut construction. Work with either direction
of a selected word. Assign each isolated X to the next Y representative
around the circle, and each isolated Y to the previous X representative.
These are the actual bins used in the insertion inequalities.

Keep one nonempty X bin and all Y sites. Recompute the X units.
Each new representative is one of the retained sites, so it still
has the same next Y representative. Cutting just before that Y puts
all Y representatives before all X representatives. When keeping
one Y bin instead, cutting just after its owner achieves the same order.
[GapCut](SquareFold/GapCut.lean) proves both claims using the circular
predecessor, including when the gap crosses the physical ends.
Rotate to the first X. Now every X precedes every Y. If some X lies
outside the first arc of length equal to the number of Y units,
every Y lies on the second arc. Otherwise the first arc contains every X.
The cut matching thus covers every representative of at least one arm.

[GapPrice](SquareFold/GapPrice.lean) uses the ordinary insertion rule.
There are no selected backbone edges across the restricted arms.
A pair of units of sizes r and s earns 2+rs half contacts, at least
both 2r and 2s. Sum over the covered arm, discarding any insertion
bonus. The resulting charge is at least twice the smaller retained
site count. Since the cut price is at most 2t+1 for the comparison
score t, that smaller count is at most t.

[GapRuns](SquareFold/GapRuns.lean) lifts the restricted cuts to the
original linear word without removing any positions. Take one largest
bin on each side and use the higher scoring of the two candidate
folds. Its score, floored at two as in the manuscript, satisfies all
the run bounds simultaneously by monotonicity. If an arm of owners
is empty its conditions are vacuous. This is an existence proof for
the additional candidates. The machine implementation remains open.

The full build and 1,270 declaration audits passed. The independent
`python3 audit_gap_runs.py` test used both parity assignments on every
word of length 14. Literal rotations and the archived unit generator
verified all 43,656 nonempty bin restrictions. In 5,472 of them the
half-contact bound was attained exactly.

## The run partition and flag counts

[RunBridge](SquareFold/RunBridge.lean) uses the two additional trials
of the preceding section alongside all the previous trials, taking the
highest score on the same selection. Every proved inequality is
monotone in that score. The numerical test below closes 20 further
indices for this common family.

**Run inequality.** For positive run lengths summing to E and F,
write P,Q for the two list lengths. The sum Z of pairwise minima
satisfies

    Z ≥ PQ + min(E−P,F−Q).

Indeed, subtract one from every length on each side. Each minimum
drops by one and the residual sum of minima is at least the minimum
of the two residual sums. If both E and F exceed the score t then
the bin size bound implies P,Q ≥ 2. Hence PQ ≥ 2 max(P,Q), and

    2Z−PQ ≥ 2 min(E,F).

[RunPartition](SquareFold/RunPartition.lean) proves these statements
for the exact positive bins used by the ordinary and marked insertions.

**Common parameters.** Let q be the larger of the two directed
edge counts and G the larger of their matrix credits. Either reading
may supply either maximum. Write u for the total number of edges.
Let I be the smaller count of sites with two backbone neighbors,

    I = min(u+E−N, u+F−L).

This is independent of the reading. In a reading with q marks
the exact isolation identity gives I = q−max(A+n,B+m′), with n,m′
the two long fully marked counts. Thus 0 ≤ I ≤ q. Since n ≤ f and
m′ ≤ g, the size identities give q−2I ≤ A+B.
The [mixed product bound](SquareFold/RunBudget.lean) at q ≥ 7 gives

    q²+q ≤ 2G+6I,
    4(q²+q)+(3q−20)(q−2I) ≤ 8G+24I.

Let W be the desired score, m the smaller requested population and
J the expression including 2m evaluated at T = 2W−1. Under failure,
u ≤ 2q, min(E,F) ≥ m−2q+I and the two insertion inequalities give
2G+6I ≤ 24q−3J. When W ≤ m−2q+I the marked insertion inequality
and the run inequality also give

    G + 2 min(E,F) ≤ G + 2Z−PQ ≤ 4q+2m−J,
    2G+4I ≤ 16q−2J.

See [RunComparison](SquareFold/RunComparison.lean). A flag requires
a marked X tip without an adjacent Y in the opposite direction. By
the one-direction count the larger number i of flags is at most q−I.
It satisfies i ≤ 2 or i(i−2) ≤ G. The restored comparison with 2q
in place of u only weakens the requirement. All three restrictions
hold for the same i by [RunFlags](SquareFold/RunFlags.lean).

**Finite test.** For q ≥ 7, q²+q ≤ 24q−3J implies
2q ≤ 23+⌊√(529−12J)⌋. This last inequality is automatic for smaller q.
For any upper bound 2G+6I ≤ B+eI, put d = 3q−20. If q ≥ 7 the
mixed product inequality gives

    I ≥ ⌈(dq−4(B−q²−q))/(2d+4e)⌉.

First take B = 24q−3J and e = 0. If the resulting lower bound
forces both isolated totals to reach W, repeat with B = 16q−2J
and e = 2, retaining also I ≥ ⌈(q²+q−B)/2⌉. Substitute the largest
valid lower bound into the bounds on G and i. For q below seven,
use I ≥ 0 and the ordinary budget only. [RunLimits](SquareFold/RunLimits.lean)
justifies each step with integer division. [RunTest](SquareFold/RunTest.lean)
checks q and the larger flag count over the resulting intervals
and both endpoints of the smaller flag count. The [table](SquareFold/RunTable.lean)
is proved by kernel reduction, and [RunScore](SquareFold/RunScore.lean)
applies it to actual selections. The maximum tested count is an
upper bound on the larger reading, even when the split is very uneven.

**Validation.** The full build and 1,306 declaration audits passed.
`python3 audit_run_budget.py` independently enumerated actual u, q
and I, checking the least flag count passing with any second flag
count. It tested 7,043 preliminary edge inventories of which 1,208
passed that flag test, followed by 41,820 isolation trials. Of these,
1,170 passed the credit comparison and none passed the simultaneous
flag bounds. The same script tested the partition inequality on
261,121 pairs of ordered positive compositions.

## Concentrating the largest runs

[DeepRanges](SquareFold/DeepRanges.lean) proves the contact guarantee
against every legal competitor for the decoded output of a common
family of plans. This includes every word with at most 14 or at least
159 H's on its less populated index parity. In the upper range the
budget is at least 319, so the requested score is at least 111.
All remaining middle requests have score at most 110. The proof of
existence still uses choice.

**A stronger partition inequality.** Put M = W−1. Suppose each
list has sum at least r and r ≤ 2M. If r ≤ M, the elementary estimate
Z ≥ r suffices for Z ≥ 3r−2M. Otherwise both sums exceed the score
under failure, so each part is at most M. Write r = M+h with
0 < h ≤ M. For each x ≤ M the sum of min(x,y) over the opposite
list is at least x+min(x,h). If no y reaches x the sum is at least
M+h. Otherwise remove one such y. Its contribution is x, and the
rest have total at least h. Now sum over x and use this same row
estimate at h on the first list. This gives

    Z ≥ M+h + h+min(h,h) = M+3h = 3r−2M.

[RunConcentration](SquareFold/RunConcentration.lean) proves this
without assuming the lists have the same sum or number of parts.

**Budget.** Use r = m−2q+I. This is at most m and at most each
isolated total. The [comparison](SquareFold/RunDepth.lean) checks
m ≤ 2M before applying the estimate. Twice the marked insertion
bound plus the ordinary insertion bound cancels PQ and yields

    2G+6Z ≤ 3(4q+2m−J),
    2G+18I ≤ D = 48q−3J−12(m−W+1).

Write i₀ for the proved lower bound on I from the previous section.
For all q we have 2G ≥ q²−3q from the matrix bound in the larger
reading. Therefore D ≥ q²−3q+18i₀. For q ≥ 7 we also require
D ≥ q²+q+12i₀. [DeepTest](SquareFold/DeepTest.lean) checks these
and intersects the upper bound for 2G with D−18i₀ before testing
the flags. Using three additional levels of interval splitting,
[DeepTable](SquareFold/DeepTable.lean) closes six more requests,
including the previous largest. [DeepBridge](SquareFold/DeepBridge.lean)
uses the same competitions without any additional candidates.

**Validation.** The L73 proof through RunBridge passed fresh kernel
replay in 373 seconds with peak resident size 4.58 GB. The expanded
build and all 1,328 declaration audits passed. The independent
`python3 audit_run_budget.py` check used actual u in r = m−u+I.
For the six requests, 2,095 of 6,148 preliminary inventories passed
the first flag test. There were 130,341 isolation trials, 441 left
after the credit comparison and none after the joint flag test.
The partition check now also tests the concentration estimate for
each eligible r on the same 261,121 pairs of compositions.

## Giving priority to doubles

[PriorityPeaks](SquareFold/PriorityPeaks.lean) strengthens both
single-bin trials of L72. The construction specializes the manuscript's
interval matching to two separate arcs. It needs only the existing
ordinary insertion construction on smaller selections.

**Restriction.** Keep a subset of the heads and all the sites assigned
to each retained head. Regroup from the original end. If the status of
any retained site as a double start changed, take the last such site.
A double start still has its mate, and a new double would also have
had both sites available in the old selection. In either case the rule
for starting a double gives a change at the next site, a contradiction.
Thus we can choose n whole units with exactly the smaller of n and
the number of doubles contributing a second site. Also no restriction
can increase the total number of doubles. Map each new double to
its own start if that was an old double start and to the site two
steps later otherwise. Both alternatives give old starts, and
different new doubles have disjoint sites.
See [KeepUnits](SquareFold/KeepUnits.lean).

**The matching.** Take one bin of e isolated sites and the entire
opposite arm. Recompute the units on the bin. Retain n units on each
side, where n is the smaller unit count, giving doubles priority.
[ThinGap](SquareFold/ThinGap.lean) uses the old bin boundary to order
the two arcs even if the representative defining it is gone. The cut
covers one whole arm, and both projections of its pairs are injective.
Equal sizes therefore give a perfect matching. For masses r,s in
{1,2} the price satisfies 2+rs ≥ 2r+2s−2. There are no backbone
edges, so the sum of the two retained populations minus n is a
lower bound on the comparison score. See [EqualCut](SquareFold/EqualCut.lean).

Let x be the original number of doubles on the bin side, y on
the other side and L the opposite population. The recomputed bin
has at least max(⌈e/2⌉,e−x) units. If all its units fit, we earn
at least e plus the number of retained opposite doubles. If they
do not fit, we earn at least L. Thus [RunPriority](SquareFold/RunPriority.lean)
proves the bound

    min(L, e + min(y, max(⌈e/2⌉, e−x))).

This is nondecreasing in e, so using just a largest bin on each side
and keeping the better fold suffices. It implies the previous bin
bound. The argument includes empty bins and empty arms.

The full build and 1,350 declaration audits passed. The expanded
`python3 audit_gap_runs.py` recomputed the units after both restrictions
and tried literal rotations on all 43,656 nonempty bins of length-14
words in both parity orders. The new bound improved 25,040 of the
old bounds. Its half-contact price was attained in 26,696 trials.

## The common cap with priority

[PriorityRanges](SquareFold/PriorityRanges.lean) proves the decoded
word guarantee for every word whose less populated index parity has
at most 14 or at least 130 H sites. The last threshold gives a budget
of at least 261, hence a target of at least 91. Individual additional
middle cases are included through the proved index test.

**Cap.** Suppose the score is below W and W ≤ m. In the notation of
the preceding section, L ≥ m, so

    e + min(y, ⌈e/2⌉) ≤ W−1.

Consequently either e ≤ W−1−y or 3e ≤ 2(W−1). Interchanging the
two arms gives the other bound. Use the following common cap to
ensure that the earlier concentration argument applies up to r = m.

    M = max(⌈m/2⌉, ⌊2(W−1)/3⌋, W−1−min(x,y)).

[RunComparison](SquareFold/RunComparison.lean) and
[RunDepth](SquareFold/RunDepth.lean) now allow the cap to differ
from the score. J still uses 2W−1. The consequences under failure are

    2G+18I ≤ D = 48q−3J−12(m−M),
    2G+4I ≤ 16q−2J when m−2q+I > M.

**Using the mixed inequality again.** With d = 3q−20 and q ≥ 15,
the denominator 2d−48 is positive. Substitute the first bound into
the mixed product inequality of L73 and solve for I to obtain

    (2d−48) I ≥ 4(q²+q−D)+dq.

[PriorityLimit](SquareFold/PriorityLimit.lean) takes the greater of
this lower bound rounded up and the previous one at cap M. When
q < 15 it keeps only the previous one. Call the result I₀. Bound 2G
by both 24q−3J−6I₀ and D−18I₀. If m−2q+I₀ > M, also use
16q−2J−4I₀. [PriorityTest](SquareFold/PriorityTest.lean) applies
these bounds to the flags and checks the two matrix requirements
on D. [PriorityTable](SquareFold/PriorityTable.lean) closes 19
more requests by kernel reduction. [PriorityBridge](SquareFold/PriorityBridge.lean)
uses the two priority trials in place of the original single-bin
trials and preserves all their conclusions.

**Validation.** The full build and 1,376 declaration audits passed.
For the new requests, `python3 audit_run_budget.py` found the cap by
trying individual lengths and both choices of opposite arm. It used
the actual total edge count and tested all isolation counts without
dividing by 2d−48. Of 14,021 preliminary inventories, 9,951 passed
the first flag test. The credit check left 117 of 629,321 isolation
trials. The joint flag check left none.

## Occupied centers and the marked run charge

[DemandList](SquareFold/DemandList.lean) states the rounded result
directly in terms of the optimum of the original word. The two
uniform ranges are unchanged. [DemandBridge](SquareFold/DemandBridge.lean)
also proves the comparison for five more individual middle requests
for the same plans. No new fold is needed.

**Occupied centers.** Spaced X centers cannot both neighbor a common
Y site. Project each incident edge to its Y site. This injection
misses all F isolated Y sites. Thus the actual incidence is at most
L−F ≤ u−I ≤ 2q−I. The existing directed comparison now requires
the alignment deficit to be at most 4(2q−I) for unequal unit counts.

**Marked charge.** Let the positive bin lists have sums at least r,
each entry at most M and lengths P ≥ Q after exchanging the lists if
necessary. Assume r > M and

    2Z + 2PQ ≤ K ≤ 2r + 6M + 6.

We prove 2Z−PQ ≥ 4r−2M−2. First P ≥ Q ≥ 2. Removing one from every
entry gives Z ≥ PQ+r−P. Thus K ≥ 4PQ+2r−2P ≥ 2r+6P, so P ≤ M+1.
If Q ≥ r−M+1, the claimed bound follows from the same lower bound
for Z and (P−2)(Q−2) ≥ 0.

Otherwise set h = r−M+1−Q > 0. After subtracting one per entry the
second list has sum at least M−1+h and all entries are at most M−1.
For any residual entry x in the first list, the row bound of L74 gives
at least x+min(x,h). The first residual sum is at least r−P ≥ h.
Consequently the sum of the minima with h is at least h, giving

    Z ≥ PQ + r−P + h.

Substituting h leaves exactly the nonnegative product (P−2)(Q−2)
as slack in the claim. [MarkedRun](SquareFold/MarkedRun.lean) handles
both orders and uses the ordinary price K of the very same lists.

[RunDemand](SquareFold/RunDemand.lean) uses r = m−2q+I and
K ≤ 4q+2m−J. Thus 8q−J−2I ≤ 6M+6 suffices for the upper bound on K.
The marked bill G+2Z−PQ ≤ K then requires

    2G+8I ≤ 24q−2J−4(m−M)+4.

For q ≥ 7 the left side is at least q²+q+2I. For each of the
three tests on I one may use the lower bound I₀ of L76 to infer
a contradiction valid for all larger I. [DemandTest](SquareFold/DemandTest.lean)
does so on the rows surviving the previous comparison.

**Remaining obligations.** [DemandTable](SquareFold/DemandTable.lean)
closes indices 37, 38, 44, 51 and 61. The exact 51 remaining indices
are 0 through 36, then 39, 40, 41, 42, 43, 45, 49, 50, 52, 58, 59,
68, 290 and 291. The last two are the additional requests for
populations 62 and 68. The highest remaining target is 90 at index
68, population 258. The short proof via Later 14 needs precisely
the ten table sizes 14, 16, 17, 18, 20, 21, 22, 24, 25 and 26.
The first of these asks for 12 contacts to serve larger words.
The requested ratio itself already holds through minority size 14.
Both lists are checked in Lean. The polynomial-time machine
requirement is independent of this finite arithmetic.

**Validation.** Full build and 1,401 declaration audits passed.
The independent `python3 audit_run_budget.py` test used 3,091
preliminary edge inventories, 2,671 passing the first flag test and
147,788 isolation trials. Two trials passed the credit and incidence
tests and neither passed the joint flag bounds. Over 261,121 pairs
of compositions, 49,065 choices of r admitted at least one valid
cap for the new marked bound. Each was checked at the smallest
admissible cap.
The literal word test in `python3 audit_gap_runs.py` also checks
the center injection for 32,768 ordered choices of word and parity.

## Extra credit against unmarked doubles

[FreeSearch](SquareFold/FreeSearch.lean) allows ordinary and marked
trials on both readings. For each reading include both priority trials.
Keep the best score on the original selection. This still gives all
earlier comparisons, since one reading is the old preferred one.
Separate bin lists may be used for the two readings.

**New products.** A free double has neither site marked. A long
double has its first site marked and no site on its arm two positions
before that first site. Its second site may be marked or unmarked.
Pair a long X double with a free Y double or a free X double with a
long Y double. The two products are disjoint. The free endpoint
excludes both products from the previous first and second credits.
An inward overlap would mark at least one of its sites and is also
impossible. Outside the opening, the ordinary table pays one extra
half contact for either order of labels {4,8} against {1,2}.
[FreeDouble](SquareFold/FreeDouble.lean) verifies these facts for
all actual unit pairs.

Write B(i,j) = max(0,ij−i−j). For a product of sizes i,j at most
i+j pairs are openings by the injection used in the original proof.
[FreeProduct](SquareFold/FreeProduct.lean) sums each remaining extra
credit once, in addition to the entire previous award. A lower bound
on the number of free X doubles is max(0,x−q+f), because q−f X
units have at least one mark. A lower bound on the number of long X
doubles is max(n,A+n−(2a−N)). All long fully marked doubles contribute
and at most 2a−N long first marks can be singletons. The symmetric
statements hold on Y. [FreeCounts](SquareFold/FreeCounts.lean) proves
these bounds and monotonicity of B on nonnegative integers.

**Combined comparison.** Add B of the long X and free Y lower counts
and B of the free X and long Y lower counts to the original matrix
credit for this reading. Call the resulting lower bound G′.
[FreeBill](SquareFold/FreeBill.lean) uses exactly the marked prices
already paid by the physical trials. With Z,P,Q for this reading,

    G′+2Z−PQ ≤ K,           2G′+6Z ≤ 3K.

Using r = m−u+I and the common cap M, this gives the word-level
bound 2G′+6 max(r,3r−2M) ≤ 3(2u+2m−J) in each reading.

**Validation.** Full build and 1,428 declaration audits passed.
`python3 audit_free_product.py` compared all 8,192 parity choices on
length-12 words plus 160 longer trials, directly grouping the original
sites, rotating the representatives, and reading the archive's
ordinary, terminal and opening prices. All nine quantities agreed
on every trial, including both surviving product sizes, the old credit
and the summed posted price. The lower bound was positive on 60
trials for 1,500 additional half contacts in total. Forty trials
had nonempty surviving products on both sides. The table count
is unchanged at this checkpoint.

## Keeping the isolated populations separate

[UnequalBridge](SquareFold/UnequalBridge.lean) uses the new products
in the reading with the larger directed population q. The fold with
the highest comparison score satisfies this reading's bounds even
when the other reading earns the larger matrix credit.

**Bounding long marks.** Write λ=A+n for the number of long first
marks on X, including n fully marked long doubles. In this paragraph
G is the old credit in the chosen reading and G′ the new one.
Set d=3q−20 and assume q ≥ 7 and y ≥ q+2. Write
s=min(d,8(y−q−1)). Since at least y−q free doubles occur on Y,
the new product adds at least B(n,y−q). This gives

    s(n−1) ≤ 8(G′−G)+8.

Indeed the left side is nonpositive if n=0. For positive n use
(n−1)(y−q−1) = n(y−q)−n−(y−q)+1. The original mixed matrix bound
retains d(A+B), which is at least sA. Thus

    4(q²+q)+s(λ−1) ≤ 8G′+24I+8 ≤ 4(24q−3J)+8.

For the last step use the ordinary budget at r=m−u+I and u ≤ 2q.
[LongLimit](SquareFold/LongLimit.lean) divides by the positive s
to get an integer upper bound Λ on λ. The exact degree identity
F = L+q−u−λ now gives F ≥ L−q−Λ.

**Unequal totals.** Use the common cap M for Y. On X retain the
stronger inequality e+min(y,e−x) ≤ W−1, hence every entry is at
most H=max(W−1−y,⌊(W−1+x)/2⌋). Write I₀ for the previous lower
bound on I, E₀=N−2q+I₀ and h=min(H,L−q−Λ−M). When H ≤ M,
H ≤ E₀ and h ≥ 0, every X entry z has a row sum at least z+min(z,h)
since F ≥ M+h. The X total E is at least E₀+I−I₀. Apply the same
row lemma to X at h using cap H and total at least H+(E₀−H).
This yields

    Z ≥ E + h + min(h,E₀−H).

Combine this with 2G′+6Z ≤ 3K and q²+q ≤ 2G+6I. The excess I−I₀
in E cancels the same excess in the matrix bound. The result is

    q²+q+6(E₀+h+min(h,E₀−H)) ≤ 3(4q+2m−J)+6I₀.

[UnequalRuns](SquareFold/UnequalRuns.lean) proves this comparison
for the actual populations. [UnequalTable](SquareFold/UnequalTable.lean)
excludes indices 28 and 45, bringing the total to 243 of 292.
It also checks the exact remaining list. The trial construction
continues to be an existence proof using choice.

**Validation.** The L76 fresh kernel replay through PriorityRanges
passed in 925.99 seconds with one worker and 4.66 GB peak resident
memory. The full L79 build and 1,449 declaration audits passed.
`python3 audit_run_budget.py` tested 754 preliminary inventories,
670 after the first flag test, and 28,579 isolation trials. It
enumerated possible long counts and long fully marked counts directly
on the surviving rows, avoiding the division by s. None survived.

## Joint charge for the two populations

[PairedBridge](SquareFold/PairedBridge.lean) proves the decoded,
rounded comparison for all words with lo ≤ 14 or lo ≥ 104. Here
lo counts H sites on the less populated index parity. The theorem
also gives a comparison against every legal competitor for the
covered individual requests. The construction still uses choice.

**The larger reading.** Use q marks and put λ=A+n, μ=B+m′, where
m′ counts fully marked long Y doubles. The isolated counts are
N+q−u−μ and L+q−u−λ, hence at least E=N−q−μ and F=L−q−λ.
We have I=q−max(λ,μ). Separated centers use distinct nonisolated
Y sites. Their incidence count is at most u−q+λ ≤ q+λ, giving
D ≤ 4(q+λ). For either reading with q′ marks, a restored flag
requires an X site marked only in that direction. Their count is
q′+N−u−|isolated X| ≤ μ. In particular the larger flag count is
at most μ even when it comes from the other reading.

**Credit.** With G for this reading's matrix credit, the surplus
and full charge from L72 imply

    8G ≥ 4(q²−q)−8I+(3q−12)(A+B).

To see the linear terms, substitute 2f+c+i+A=2g+d+j+B=q
in the full charge, use c² ≥ c and d² ≥ d, and discard the
nonnegative stopped and single terms. When λ ≥ μ use the
opening deduction at most f−n. After subtracting the displayed
bound the remaining linear slack is 4(c+i+B). When μ ≥ λ the
other arm gives 4(d+j+A). See [PairedCredit](SquareFold/PairedCredit.lean).
For q ≥ 7, y ≥ q+2 set d₀=3q−12 and s=min(d₀,8(y−q−1)).
The free product pays s(n−1)−8 in units of eight times the
supplement. Also 2λ−q ≤ A and 2μ−q ≤ B because every long
fully marked double uses a second mark. Thus eight times the
supplemented credit G′ is at least

    C = 4(q²−q)−8I + d₀ max(0,2μ−q)
        + max(d₀ max(0,2λ−q), s(λ−1)−8).

**Marked charge.** Write P,Q for the positive run counts, R=min(E,F),
M for the common cap and K₀=4q+2m−J for the cost limit. Suppose

    M < R,    K₀+6 max(E,F) ≤ 8R+6M+6.

Then P,Q ≥ 2. Strip one site per run. The remaining sum Z′ of
pairwise minima satisfies Z=PQ+Z′ and Z′ ≥ R−max(P,Q).
Since PQ ≥ 2 max(P,Q), the ordinary bill 2Z+2PQ ≤ K₀ implies
6 max(P,Q)+2R ≤ K₀. Consequently each peeled lower bound
E−P and F−Q is at least the other's excess over M−1. If both
are below M−1, their minimum is at least E−P+F−Q−M+1. Otherwise,
say F−Q ≥ M−1, use the two-part row lemma on the peeled Y list
with cap M−1 and excess h=F−Q−M+1. Sum over the peeled X list,
whose total is at least h. This gives Z′ ≥ E−P+h. Exchanging
the two lists handles the other order. In all cases, using
(P−2)(Q−2) ≥ 0 gives

    2Z−PQ ≥ 2E+2F−2M−2.

[PairedRuns](SquareFold/PairedRuns.lean) proves the claim. Apply
G′+2Z−PQ ≤ K₀ to it and also use 2G′+6Z ≤ 3K₀ with the L79
unequal bound at E,F. If F covers the X cap then Z ≥ E even
when F falls short of M, by summing the individual row minima.

**Finite proof.** [PairedTest](SquareFold/PairedTest.lean) uses
a direct interval for b. Since 12J ≤ 529 gives J ≤ 44, the
test T²+88 < 2NL+4m forces 2b < T. Indeed when 2b ≥ T, replacing
a by b only decreases J, giving 2J ≥ 2NL+4m−T²+(2b−T)².
The same J bound supplies the lower endpoint for a. The upper
endpoint comes from D ≤ 4L and a ≤ N. Scan both orders, then
q and the remaining μ,λ in the indicated intervals. The real
counts satisfy all these conditions by [PairedSupply](SquareFold/PairedSupply.lean).
[PairedTable](SquareFold/PairedTable.lean) checks indices
35,36,42,43,49,52,58,59,68 by kernel reduction. This leaves 40
of 292. All remaining targets are at most 72, so budget ≥ 209
suffices, which follows from lo ≥ 104.

**Validation.** Full build and 1,481 declaration audits passed.
`python3 audit_paired.py` enumerated actual u, both flag counts,
and 700,062 isolation trials. It used long double counts directly
on the survivors. Of 466,489 partition pairs through total 15 per
arm, 62,004 met the marked hypotheses and 6,236 attained equality.
Index 50, deliberately tested separately, still fails this scan.

## Paying for unmarked X doubles

The scan in [PairedTest](SquareFold/PairedTest.lean) now uses
[SparePrice](SquareFold/SparePrice.lean). The key estimate
retains the loss from the two long first-only counts separately.
In the surplus identity bound (A−B)² by λA+μB, using
A ≤ λ and B ≤ μ. Set d=4q−12−λ and e=4q−12−μ. In the
preceding matrix proof the quadratic remainder includes
8(c²−c+z+singles). Here z+singles ≥ i, while c²−c ≥ c−1
and c²−c ≥ 0 for integer c. Thus the remainder is at least
8 max(0,q−2f−A−1). [SpareCredit](SquareFold/SpareCredit.lean)
proves

    8G ≥ 4(q²−q)−8I + dA + eB + 8 max(0,q−2f−A−1).

For any nonnegative coefficient w use the previous first-product
estimate with slope min(w,8(y−q−1)). Denote the resulting lower
bound on wA plus eight times the first bonus by

    P(w) = max(w max(0,2λ−q), min(w,8(y−q−1))(λ−1)−8).

If μ ≥ k+3, at least three Y doubles have long first marks since
there are k=2b−L singletons. At least x−q+f X doubles are free.
The second free product pays at least 2(x−q+f)−3, using three
long Y doubles. Add this to q−2f−A−1 and the fully marked
count cancels. Hence in the bound for 8G′ we may replace dA
by the larger of P(d) and P(d−8)+8(2x−q−4), using both
products once each. Otherwise use P(d). The Y term always
pays e max(0,2μ−q). Both d−8 and e are nonnegative for q ≥ 7.

This closes index 50 (206,72) in addition to all nine previous
checks. All 39 remaining middle requests have target at most 63.
Budget ≥ 183 suffices and follows from lo ≥ 91. The root build
and 1,488 dependency audits passed. `python3 audit_paired.py`
ran 834,766 isolation trials, retaining the exact imbalance
square and directly enumerating the fully marked X, short
first-only and second-only counts on surviving rows.

## Sharing the long marks between products

[TradeCounts](SquareFold/TradeCounts.lean) counts long X doubles
D and free X doubles U. Each of the λ long marks is either on a
long double or in the hit set outside the doubles. The number of
hit units is q−f, of which x−U are doubles. Hence

    D+U ≥ x−q+f+λ ≥ x−q+n+λ,     D ≥ n.

Let w=min(d,8(y−q−1)). When μ ≥ k+1 also put
z=min(w,8(μ−k−1)). For any a,b ≥ 0 and 0 ≤ s ≤ 8(b−1),
eight times the spare product is at least s(a−1)−8. Thus the
two bonuses contribute at least w(D−1)+z(U−1)−16 in these
units. Splitting wD as (w−z)D+zD and using the two counts above,

    dA + 8(bonus X + bonus Y) ≥ w(λ−1)+z(x−q+λ−1)−16.

[TradePrice](SquareFold/TradePrice.lean) takes the better of
this bound and the preceding charge. The finite proof now
covers indices 26 and 33 as well, leaving 37 middle requests.

**Validation.** The full build and 1,492 declaration audits
passed. The independent test enumerated assignments of long
marks to singletons and doubles, with 886,986 isolation trials
across the twelve requests. The kernel checked the table in 94 s.

## Paying for Y long marks either way

[SplitPrice](SquareFold/SplitPrice.lean) handles small μ−k. We
can use the true count m′=μ−B of fully marked long Y doubles
as a lower bound on long Y doubles. This gives the slope
z=min(w,max(0,8(m′−1))) in the shared product proof. When z=0
use nonnegativity of the second spare product. Also increase
d to 4q−8−λ when λ ≤ μ. This uses the 4A previously discarded
from the linear remainder 4(d₁+j+A), where d₁ counts short
first-only Y units.

Put h=x−q+λ−1. For h ≥ 0 and μ ≥ 1, the remaining terms
eB+zh are at least

    min(wh, min(8h,e)(μ−1)).

Indeed if z=w the first bound applies. In the other case, pay
for B terms at rate e and up to m′−1 terms at rate 8h. When
m′=0 the B terms alone suffice. Thus the second bound holds
for either sign of m′−1. The new test adds this minimum to
4(q²−q)−8I+w(λ−1)−16 and takes the maximum with the previous
product bounds.

Indices 27 and 34 now pass as well. The enlarged table ran in
175 seconds. The full build and 1,501 declaration audits passed.
The six new table batches depend only on propositional
extensionality. Independent enumeration tested 965,282 isolation
trials across the fourteen requests and passed.

## Truncating the larger population

[TrimRuns](SquareFold/TrimRuns.lean) extends the paired marked
charge. Put R=min(E,F) and

    T = ⌊(8R+6M+6−K₀)/6⌋.

Assume M < R and K₀ ≤ 2R+6M+6, hence T ≥ R. Use the smaller
lower bounds min(E,T) and min(F,T). Their minimum stays R and
their maximum is at most T, exactly the room condition for
the paired charge. Thus

    2Z−PQ ≥ 2R+2 min(max(E,F),T)−2M−2.

[ChargeTest](SquareFold/ChargeTest.lean) permits either rejection
test given a proof that it cannot reject two actual run lists
obeying the bills. Both use the same witness, and the earlier
kernel reductions remain valid. [TrimTable](SquareFold/TrimTable.lean)
adds request 40 (177,62). [TrimBridge](SquareFold/TrimBridge.lean)
connects the score to legal words. This leaves 34 middle requests.

**Validation.** The full build and 1,517 audits passed. The check
of request 40 took 72 seconds, with an observed process resident
size around 10 GB. Independent enumeration tried every admissible
truncation level on surviving rows and ran 1,036,544 isolation
trials across all fifteen requests.

## Retaining the square in the matrix

[CurveBridge](SquareFold/CurveBridge.lean) adds index 41 (180,63),
so every target ≥ 62 is covered. Budget ≥ 177 suffices. For the
same plans the rounded comparison now holds when lo ≤ 14 or
lo ≥ 88, and the pointwise comparison applies to each covered
request independently.

**Matrix term.** Use c,d for short first marks on X,Y, i,j for
second-only marks, and f for fully marked X doubles. Write
D=4q−12−λ and V=4q−12−μ, adding 4 to D if λ ≤ μ, otherwise
to V. This keeps the 4A or 4B from the linear remainder. Before
discarding squares in the surplus argument, the exact second
product is Ag+AB+fB+cμ+dλ. The mixed-edge constraint gives
|(i−c)−(j−d)| ≤ A+B. Use this in the product identity, retaining
P²=(i−c+j−d)², and use (A−B)² ≤ λA+μB as before. In detail,

    8(product+second) ≥ 4q²+(4q−λ)A+(4q−μ)B+8(cμ+dλ)+P².

Assume μ ≥ 2 and set a₀=max(0,q−2f−λ) ≤ c+i.
We have d ≤ λ, so P ≥ a₀−λ−2c and d(λ−1) ≥ 0. For any
0 ≤ t ≤ 2μ−4, the tangent inequality P² ≥ 2tP−t² gives

    P²+8(c(μ−1)+d(λ−1)+z+singles)
      ≥ 8a₀+t(2(a₀−λ)−t) = H₀.

Here z+singles ≥ i and the unspent c coefficient is
8(μ−2)−4t ≥ 0. Choose t=min(max(0,a₀−λ),2μ−4).
[Curve](SquareFold/Curve.lean) proves that the marked credit
satisfies 8G ≥ 4(q²−q)−8I+DA+VB+H₀.

**Free products with f fixed.** For the first comparison use
P(D) from the unmarked-X proof and V max(0,2μ−q). Add eight
times the spare product at max(0,x−q+f) and max(0,μ−k).
For the second comparison suppose 0 ≤ k < μ ≤ y−q.
Put h=x−q+f+λ−2, j₀=min(k,B), s=8(μ−j₀−1) and
w=min(D,8(y−q−μ)). There are at least μ−j₀ long Y doubles.
Use slope s+w for long X against free Y, and s for free X
against long Y. These are allowed since s+w ≤ 8(y−q−1).
Write U for the free X count and T for the long X double count.
We have T+U ≥ h+2 and T ≥ n. Therefore

    DA+VB+8(both bonuses) ≥ w(λ−1)+VB+sh−16.

The last two variable terms VB+sh pay at least
min(Vk+8(μ−k−1)h,8(μ−1)h). For B ≥ k the first value works.
For B ≤ k the expression is affine in B and its minimum occurs
at an endpoint. [CurveProducts](SquareFold/CurveProducts.lean)
and [CurvePrice](SquareFold/CurvePrice.lean) justify the larger
of the two comparisons.

**Finite check.** If E exceeds its X cap and F exceeds its Y cap,
both lists have at least two parts even if E does not exceed the
common cap. Thus 2Z−PQ ≥ 2 min(E,F) by stripping one from each
part. [CurveAccept](SquareFold/CurveAccept.lean) uses this with
the previous two comparisons. Only on surviving pairs with μ ≥ 2
do we scan 0 ≤ f ≤ ⌊q/2⌋. [BandScan](SquareFold/BandScan.lean)
proves that independent intervals of q suffice. The scan explicitly
checks q ≤ 64 via the earlier surplus cap on every nontrivial
row. [CurveBatches](SquareFold/CurveBatches.lean) checks one
population order directly and the larger calculation in 22
contiguous intervals. The proofs use kernel reduction.

**Validation.** The full build and 1,570 declaration audits passed.
The q=22 pilot took 5.11 seconds with 2.04 GB peak RSS. The full
batch file built in 43 seconds. `python3 audit_paired.py` tested
1,148,234 isolation trials across sixteen requests. The independent
calculation enumerates c and i, uses the square of the positive
part of i−c−λ directly, and assigns marks to singles or doubles
instead of applying the tangent and endpoint choices.

## Exact run minima and clipping

**Independent caps.** In [RunMinimum](SquareFold/RunMinimum.lean)
let Z be the sum of min(i,j) over pairs of parts of two lists.
Given totals at least E,F and caps H,M respectively, its minimum is
attained by as many full parts as possible and the remainder on each
side. Assume nonnegative totals and positive caps for attainment. For
the lower bound alone, empty lists and zero caps are allowed.

Fix a row i. If the column total is at least nM+r, the row sum is at
least n min(i,M)+min(i,r). For n=0 use subadditivity of truncation.
Otherwise if any column is at least i, remove it, losing exactly i
in the row and at most M in total, and apply induction. If there is
no such column the row equals its entire column total. Take n,r to
be the quotient and remainder. Sum over rows, transpose and repeat.
Zero remainders may be removed. Attainment concerns the abstract
lists only. No physical realization of minimizing lists is assumed.

**Cut pairs.** In [ClipSingles](SquareFold/ClipSingles.lean), let T
be a subset of sites S of one parity, with membership changing along
old doubles only across two given cuts. Each cut crosses at most
one old double by parity. Every old double fully in T injects into
the new greedy doubles, by using the same start if available and
the next site otherwise. The latter is forced by the greedy rule.
These choices cannot collide since the old pairs were disjoint.
If D old doubles are not fully in T, their 2D distinct sites include
at most two sites in T. Indeed the representatives of those retained
sites inject into the crossing pairs. Thus 2D ≤ |S|−|T|+2. Twice
the unit count minus the site count, i.e. the number of singles,
increases by at most two.

**Bound from two blocks.** We use a variant of the whole-unit lemma
in [BLOCKS](../BLOCKS.md#2-two-blocks-of-x-units). Let W be the
desired score, x the total X doubles, k the Y singles, L the Y site
count. Use blocks of at least h=⌈(W+k+2)/2⌉ units and assume 3x ≤ W.
Given a block with b units and d doubles and a separated outside
arc with s sites in u units, with no backbone bonds between the two,
[BlockWitness](SquareFold/BlockWitness.lean) realizes at least

    n + min(n,d) + min(n,s−u),    n = min(b,u).

Select the most doubles available among n units on each side.
The arc order descends to their representatives, so the earlier
split drawing applies. For n=0 the bound is trivial. Suppose the
score is below W and 2u−s ≤ k+2. If u ≥ b, then s−u ≥ b−k−2
and the expression is already at least W. Otherwise it is
s+min(u,d). If s+d ≥ W then s ≥ 2d, so u ≥ d, a contradiction.
This proves s+d ≤ W−1. If the two blocks partition the x doubles
and their outside arcs have total size at least L+r−3 for a Y bin
of size r, adding gives r ≤ 2(W−1)−L−x+3.
[BlockBudget](SquareFold/BlockBudget.lean) proves the arithmetic.

**Conditional scan.** Write B for the budget on the ordinary and
posted bills and C for a lower bound on 8G. Their weighted sum gives
C+24Z ≤ 12B. [BlockScreen](SquareFold/BlockScreen.lean) uses the exact
minimum with the X cap and the better of the Y bounds when there is
room for two blocks. It requires the Y cap explicitly. The tests for
24, 31, 32 and 39 in [BlockCases](SquareFold/BlockCases.lean) passed
by kernel reduction in 458 seconds. They cannot be used on words
until the actual cuts and the common winning plan are proved.

**Validation and cost.** The full build and 1,598 declaration audits
passed with only the standard axioms. `python3 audit_paired.py`
checked 10,816 minima by direct partition enumeration, 1,148,234
isolation trials on the sixteen earlier requests and another 387,736
on the four conditional requests. It counts the intersections in the
new partitions one column at a time. [BandScan](SquareFold/BandScan.lean)
now factors the 17 intervals for both expensive older tables.
Single-process tests with the interval split used 2.04 GB peak RSS
each for PairedTable and TrimTable, down from observations of about
7 GB and 10 GB. Their Lake rebuilds took 172 and 30 seconds.

## Whole units at the largest Y bin

[BlockBridge](SquareFold/BlockBridge.lean) applies all four checks
from L86 to physical walks. The comparison now holds at **263 of
292** requests, including all with target at least 53. In particular
`blocks_parities` decodes one legal walk meeting the rounded target
whenever the smaller parity count is at most 14 or at least 75.
`blocks_words` also handles the other covered requests. These are
existence results for common plans. The proof of polynomial running
time still has to implement the choices.

**Construction.** Work in one reading. Choose a largest nonempty
Y bin R, with owner u among the X heads. If there are no such bins,
there are no Y parts to bound. Write a for the number of X units.
Order the heads cyclically beginning just after u. Take v at
zero-based rank ⌊a/2⌋, then order all sites starting at v.
[BlockOrder](SquareFold/BlockOrder.lean) proves existence of
this head by strict monotonicity of ranks and equality of finite
cardinalities. [BlockSplit](SquareFold/BlockSplit.lean) proves
that the X heads from v through u precede every member of R,
and the other heads follow every member. This is precisely the
predecessor property. A double starting at x cannot cross v
because v is a head of the same parity. Nor can it cross any member
of R, which would have to be the adjacent site x+1. Therefore
the two X blocks preserve every unit, have sizes in units ⌈a/2⌉
and ⌊a/2⌋, and partition the doubles as well as all sites.

**Outside arcs.** Let p and q be the first and last sites of R
in that order. Match the early X block to the Y suffix starting at
p, omitting v−1, and the late X block to the Y prefix ending at q.
They are separated in circular order. At p and q a bond to the
opposite block is forbidden by isolation. At the cut the sole
possible bond to the early block uses v−1, which was omitted.
A bond to the late block across the cut would require a Y at v,
itself an X site. This uses only bonds of the original linear word.

Both arcs contain the entire bin, and their union omits at most
v−1, hence s₁+s₂ ≥ L+|R|−1. The two cuts in the prefix are after
v−1 and q. In the suffix they are after v−2 and p−1, using that v
does not belong to Y. [BlockOutside](SquareFold/BlockOutside.lean)
applies the clipping lemma. In [BlockTrial](SquareFold/BlockTrial.lean)
both arcs are pulled back to actual word indices. Take the better
of their two legal drawings. For any W satisfying the size conditions
of L86, if this walk scores below W then adding the block bounds gives

    |R| ≤ 2(W−1)−L−x+1.

This saves two sites over what the four tests require. By maximality
it works for every positive bin length. Neither the choice of bin nor
the split uses W. [BlockPrice](SquareFold/BlockPrice.lean) combines
the two readings. [PairedSupply](SquareFold/PairedSupply.lean) derives
the numerical cap on the actual parts in the reading with more marks.
The two physical arguments of the cap reduce to E+q+r−x=a and
F+q+l=L. In these identities r and l denote the two mark counts.
Adding the best of these trials to the earlier candidates preserves
all earlier guarantees by monotonicity.

**Validation.** Full build and 1,641 dependency checks passed.
`python3 audit_whole_units.py` uses literal rotated lists and an
independent maximum matching recurrence. It examined every word
through length 14, both orientations and both parity assignments,
including 81,064 live bins, 6,416 bins spanning the ends and 163,352
cuts. The one-site loss was tight 72,574 times. Regrouping yielded
two extra singles 3,254 times. No assertion failed. As a diagnostic
only, replacing +3 with +1 alone in the scan passed none of the 29
remaining requests.

## Marks outside X doubles

[Mono-directional marks](SquareFold/SoloPrice.lean) give a further
constraint on the same matrix. Each of the x doubles has two sites.
Any mark not on one of them is a marked singleton. The greedy rule
forces the previous same-parity site at distance two to be absent
for such a singleton, so the mark is in the long first-only class A.
Thus q ≤ 2x+A ≤ 2x+λ. Substituting A ≥ max(0,q−2x) in the residual
matrix bound of L83 and dropping the other nonnegative terms gives

    8G ≥ 4(q²−q)−8(q−max(λ,μ)) + D max(0,q−2x),

where D=4q−12−λ plus 4 when λ ≤ μ. This uses q ≥ 7 and the same
reading for the matrix, the marked bill and the two run lists.
[SoloTest](SquareFold/SoloTest.lean) tries the older rejection
before computing the exact list minimum. The cap still uses +3.
[SoloCase](SquareFold/SoloCase.lean) checked request 25 (134,47)
in 52 seconds by kernel reduction. [SoloBridge](SquareFold/SoloBridge.lean)
proves the comparison for the same plans and all 264 covered requests.
The uniform parity range is unchanged.

**Validation.** Full build and 1,655 dependency audits passed.
`python3 audit_paired.py` checked another 56,425 isolation trials
at 25 by enumerating the assignments to single sites and doubles.
[ProbeSolo](ProbeSolo.lean) is a diagnostic outside the library.
Run `lake env lean ProbeSolo.lean` to see examples of rows the scan
does not exclude. A surviving row in this relaxation need not come
from a physical word. At 29 and 30 there are 103 and 310 rows
respectively, including two and four with q=6 where the charge
test currently requires q ≥ 7.

## Weighted cuts and bin separation

[MassBridge](SquareFold/MassBridge.lean) covers 29 (145,51) and
30 (148,52). Every target at least 46 now has a verified comparison.
For the same plans, [mass_parities](SquareFold/MassBridge.lean)
gives a legal decoded walk attaining the rounded ratio if lo ≤ 14
or lo ≥ 65. This is a comparison against all competitors, with
**266 of 292** middle requests covered. A machine implementing the
plans remains to be certified.

**Retaining doubles.** Fix the reading with q marks, at least as
many as in the other direction. Write λ,μ for the long first counts
on X,Y. The q−λ remaining X marks each have an X site two places
earlier. The intervening Y site is adjacent on the backbone to
both, so neither X endpoint is isolated. At least one endpoint of
each such pair is a start of an old X double, by the greedy rule.
Each start is used by at most two such pairs. Meanwhile a double
formed within one bin of isolated X sites injects into the old
starts in that bin, using its first site if possible and its second
otherwise. The two sets of starts are disjoint. Thus a bin can form
at most d=x−⌈(q−λ)/2⌉ doubles.

[Retained](SquareFold/Retained.lean) tries the bin giving the
largest guaranteed score against Y after regrouping, in each
reading. For a bin with e sites it guarantees at least
min(L,e+min(y,e−d)). Indeed this follows by applying the previous
priority drawing with that bin as the entire X selection. Its
membership is unchanged since its owner depends only on Y. Hence
under failure with W ≤ L we can lower the X cap to

    H = min(previous cap, max(W−1−y, ⌊(W−1+d)/2⌋)).

**Weighted cuts.** Give each X unit weight one plus its number
of sites. The sum is S=2a+x. In order from the chosen gap take
the first prefix of weight at least ⌊(S−1)/2⌋. It overshoots by at
most two. For S ≥ 4 this gives a proper cut, and each block has
weight at least ⌊(S−1)/2⌋. [WeightCut](SquareFold/WeightCut.lean)
proves the bound by ranking the heads. For S < 4 the new size
condition cannot hold for a positive target.

For a block of b units with d doubles, the required threshold is
2b+d ≥ W+k+2, with k the original Y singles. When u ≥ b outside
units are available, the b X units contribute b+d and the outside
doubles contribute at least b−k−2, by clipping. This reaches W.
When u < b the earlier proof of s+d ≤ W−1 still applies under
3x ≤ W. [WeightTrial](SquareFold/WeightTrial.lean) and
[WeightPrice](SquareFold/WeightPrice.lean) therefore prove the
same Y cap c ≤ 2(W−1)−L−x+1 if 2(W+k+3) ≤ S. Keep the old
unweighted cut as well. Only a largest Y bin in each reading is
needed. Both cut rules are independent of the target.

**Number of bins.** Let P,Q be the numbers of nonempty X,Y bins.
For each isolated Y site find the actual X site immediately
preceding it in cyclic X order. Call the set of these predecessors
T. The original X head owning the Y site is uniquely determined
by that predecessor. Indeed there is no intervening X, so the
last head can be found by querying just after the predecessor.
Thus Q ≤ |T|. No x₀ in T has x₀+2 in X, since the only intervening
coordinate would be adjacent to x₀.

The isolated members of T inject into occupied X bins. Between
any two distinct such members, in each direction there is a Y
site by definition of T. Its representative in the Y grouping
is there too, since a Y double cannot cross an isolated X. The
two X sites consequently have distinct next Y heads.
[BinOrder](SquareFold/BinOrder.lean) proves the circular order
identities, and [BinCount](SquareFold/BinCount.lean) handles
the two projections, including the cut at the ends of the word.

If the number of selected backbone bonds is u, the number of
nonisolated X sites is u−q+μ by the degree-one identity. Among
them are q−λ distinct sites just before a Y with two X neighbors.
None of those is in T because each has an X two steps later.
Since u ≤ 2q, [BinDifference](SquareFold/BinDifference.lean) gives

    Q ≤ P + (u−q+μ) − (q−λ) ≤ P+λ+μ.

**A stronger posted bill.** Let E,F lower bound the isolated totals
and let Z be the insertion sum. Assume H ≥ c ≥ 1, E ≥ H+c and
F > c. For a Y part of size j, if any X part reaches j then remove
that X part. The remaining row contributes at least
min(E−H,j+P−2), by peeling one site from each remaining part.
If no part reaches j the row pays the whole X total. Thus summing
over Y gives

    Z ≥ 2F + Q min(P−2, E−H−c).

Both P,Q are at least two. If P−2 is smaller, then
2Z−PQ ≥ 4F+(P−4)Q ≥ 4F−2(λ+μ+2). The last step uses
(P−2)(Q−2) ≥ 0 and the bin count. Otherwise
Z ≥ 2F+2(E−H−c). [WideRows](SquareFold/WideRows.lean) tests
the first possibility against the posted bill and the second
against the combination of both bills.

**Validation.** [MassScan](SquareFold/MassScan.lean) and
[MassAccept](SquareFold/MassAccept.lean) allow the ordinary bill
alone to exclude rows with q < 7. No larger-q estimate is used
on that branch. The kernels checked 29 and 30 sequentially in
232 and 172 seconds, with peak resident sizes 4.55 and 4.63 GB.
The full build and 1,715 dependency checks passed.

`python3 audit_mass.py` checked 127,564 nonempty readings on
all words through length 14. The positive bin difference was
tight 6,072 times. Among 276,504 weighted starting positions the
best imbalance was three in 30,200 cases. The independent numerical
check enumerated 266,235 isolation trials, 447,582 mark tuples and
30,752,828 part-count pairs. It fixes both counts and fills the
parts from singletons up, bypassing the new row inequality. No
assertion failed. `lake env lean ProbeMass.lean` reports examples
among the remaining requests for exploration only.

## Peeled run areas

[SparseBridge](SquareFold/SparseBridge.lean) uses the L89 plans
unchanged. It proves four more requests (111,39), (114,40), (125,44)
and (128,45), indices 17, 18, 22 and 23. The remaining 22 are
0–16, 19–21, 290 and 291. Their largest requested score is 43.
A budget of at least 125 requires a score of at least 44. This
covers every word with at least 62 H sites of each parity, since
the only special budgets are 61 and 67. Together with the small
cases, `sparse_parities` constructs a decoded legal fold meeting
the rounded guarantee for lo ≤ 14 or lo ≥ 62. `sparse_words` also
covers the other paid requests. Plan selection uses choice and
[from_sparse](SquareFold.lean) is still conditional.

**Proof.** Keep the notation of L89. Write X,Y for the actual
isolated totals, E,F for lower bounds, h,c for part caps, P,Q
for part counts, and Z for the sum of minima over all pairs
of parts. Let G be the credit. The posted bill is G+2Z−PQ ≤ B.
Always Z ≥ PQ and Z ≥ min(E,F), so G+min(E,F) ≤ B. If h,c ≥ 0,
E > h and F > c, both counts are at least two. Peeling a site
from every part leaves Z−PQ ≥ min(X−P,Y−Q), giving
2Z−PQ ≥ 2 min(E,F).

For a stronger test assume d = max(h,c)−1 ≥ 1 and F > 2c, so
Q ≥ 3. For any pair of peeled sizes i,j, multiplication gives
ij ≤ d min(i,j). Summing and factoring gives the key bound in
[PeeledArea](SquareFold/PeeledArea.lean)

    (X−P)(Y−Q) ≤ d(Z−PQ).

Thus d(2Z−PQ) ≥ dPQ ≥ 3Ed if P > E. Otherwise the left side
is at least T(P,Q) = dPQ + 2(E−P)(F−Q). To see this first
replace X by E, using Y ≥ Q, then Y by F, using E ≥ P.
Set u = λ+μ+3. When Q > u the bin difference forces P ≥ 4.
Under 2E ≤ 4(d+2), the slope (d+2)P−2E in Q is nonnegative,
so the value at Q=3 is a lower bound. It remains to minimize
on [2,E] × [3,u]. The function is affine in each variable
separately, so a minimum occurs at a corner. At P=E it is
smallest when Q=3. [BoxBill](SquareFold/BoxBill.lean) therefore
gives, for any C ≤ 8G,

    (8B−C)d ≥ 8 min(3Ed, T(2,3), T(2,u)).

[BoxAccept](SquareFold/BoxAccept.lean) applies the bounds only
under their stated hypotheses. For q ≥ 7 the individual mark
bound holds even when y < q+2. The split and curvature tests
remain guarded by y ≥ q+2. For q < 7 only the ordinary bill
and the exact minimum of the insertion sum are used.
[PairedSupply](SquareFold/PairedSupply.lean) applies each test
to the same physical parts, using the reading with most marks.

**Validation.** The four kernel reductions ran separately in
39, 39, 154 and 118 seconds. The maximum measured resident size
for the last three was 3.85 GB. The full build and all 1,747
dependency checks passed, using only the standard axioms.
The independent `audit_mass.py` enumeration on the four new
requests tested 199,880 isolation trials, 396,318 mark tuples
and 20,637,689 pairs of part counts. It included 2,918 tuples
with y < q+2 and 49 with q < 7. This audit uses the actual bond
count and fixes both part counts, bypassing the area estimate.
No assertion failed. [ProbeSparse](ProbeSparse.lean) provides
diagnostics only.

## Exact concentration after peeling

[CountBridge](SquareFold/CountBridge.lean) adds (105,37) and
(108,38), indices 15 and 16. The open requests are 0–14, 19–21,
290 and 291. Their targets are at most 36 or in [41,43]. Hence
every budget in [105,115] or at least 125 is covered.
`counted_parities` proves the rounded guarantee for legal decoded
walks for lo ≤ 14, 52 ≤ lo ≤ 56, or lo ≥ 62. This uses the same
plans with choice. The hypotheses of [from_counts](SquareFold.lean)
still include short and middle coverage and the polynomial machine.

**Fixing the two counts.** Let m(E,F,h,c) be the insertion sum
of the two concentrated populations, each filled to its cap with
one possible remainder. The L86 minimum theorem bounds Z below
by this value. If E,F ≥ 1 and h,c ≥ 2, let p = ⌈E/h⌉,
u = ⌈F/c⌉ and t = ⌊B/2⌋−m(E,F,h,c). The ordinary bill gives
PQ ≤ t. Together with bin separation this leaves just

    p ≤ P ≤ ⌊t/u⌋,    u ≤ Q ≤ min(P+λ+μ, ⌊t/P⌋).

For fixed P,Q, peeling a site from each part leaves caps h−1,c−1
and totals at least E−P,F−Q. The minimum theorem applies even
to zero parts. Thus putting a = m(E−P,F−Q,h−1,c−1), with negative
totals clamped to zero, gives Z ≥ PQ+a. [CountBill](SquareFold/CountBill.lean)
uses both necessary conditions

    4PQ+2a ≤ B,     C + 8(PQ+2a) ≤ 8B

for every C ≤ 8G. The first comes from the ordinary bill, the
second from the posted bill. This is the fixed-count concentration
step in the manuscript. At index 15 it suffices with the previous
split price. At 16 five tuples survive that comparison.

**The remaining five.** Write A,B₀ for the two long first-only
counts, λ = A+n and μ = B₀+m, and f for the fully marked X
double count. Use d,e for the two matrix coefficients in
[Curve](SquareFold/Curve.lean). Assume μ ≥ 2, 0 ≤ k < μ, d,e ≥ 0
and d+8μ ≤ 8(y−q−1). The matrix alone pays at least

    4(q²−q) − 8(q−max(λ,μ)) + dA + eB₀

in eighths of credit, since the curvature term is nonnegative.
Let D,U count the long and free X doubles and D′,U′ those on Y.
The physical sets satisfy n ≤ D, n ≤ f, D+U ≥ x−q+f+λ,
U′ ≥ y−q and D′ ≥ μ−min(k,B₀). Set

    z = 8(μ−min(k,B₀)−1),     o = max(0,d−8(μ−k−1)).

Then d ≤ z+o, so dn ≤ zf+oD. For spare(i,j) = max(0,ij−i−j),
the integer observation is that if s ≥ 0 and s+8 ≤ 8(j−1) then
s(i−1) ≤ 8 spare(i,j). For i ≤ 1 this is immediate. For i ≥ 2,
the extra 8(i−1) covers the unit lost in writing ij−i−j as
(i−1)(j−1)−1. Apply this with s = o+z to D,U′. For U,D′ apply
the ordinary estimate z(U−1) ≤ 8 spare(U,D′)+8. Adding gives

    dA + 8(spare(D,U′)+spare(U,D′))
      ≥ dλ−o + z(x−q+λ−2) − 8.

With H = x−q+λ−2, minimize eB₀+zH on [0,k] and [k,∞).
Its minimum is min(8(μ−1)H, ek+8(μ−k−1)H), since the first
piece is affine and the second is nondecreasing. This proves
[FlatPrice](SquareFold/FlatPrice.lean). [CountAccept](SquareFold/CountAccept.lean)
ties both price tests to the original physical sets and bills.

**Validation.** Lean kernel reduction took 105 and 86 seconds
sequentially, with peak resident sizes 3.13 and 3.82 GB. The
full build and all 1,772 dependency checks passed under the
standard axiom policy. The independent `audit_mass.py` check of
indices 15 and 16 passed 89,747 isolation trials, 240,661 mark
tuples and 10,495,679 part-count pairs. It uses direct assignment
of marks to doubles and singles, retaining the imbalance cost.
The numerical diagnostics in [ProbeCounts](ProbeCounts.lean)
are outside the proof.

## Two isolated runs and rounding

[SwingBridge](SquareFold/SwingBridge.lean) adds (119,42), index 20,
covering budgets 119–121. The rounded walk theorem `swing_parities`
now includes lo = 59. The open requests are 0–14, 19, 21, 290 and
291. The proof uses two additional families of six ordered trials,
one family per reading. As before, the witnesses use choice. See
[from_swing](SquareFold.lean) for the outstanding hypotheses.

**Rounding ordinary cuts.** Follow [FIVE §1](../FIVE.md).
For a base pair with masses m,n subtract (2−m)(2−n) from its
ordinary net charge. This subtracts one precisely on pairs of
singletons. The result is even because

    2 + mn − 2 touches − (2−m)(2−n) = 2(m+n−1−touches).

Every insertion also has even ordinary charge. Under failure the
reduced bill of each cut is at most 2v+1, hence at most 2v. Summing
the subtractions over all cuts costs exactly (2a−N)(2b−L) by the
grid factorization. Combining with the original upper bound gives

    2Z + 2PQ + δ ≤ B,    δ = max(0,a+b−(2a−N)(2b−L)).

[EvenBill](SquareFold/EvenBill.lean) proves the result from the
existing ordinary witness. The posted bill keeps its old allowance.

**Physical matchings.** Use [SLOTS §2](../SLOTS.md). Keep the
isolated fixed X centers and the midpoints of the Y doubles, grouped
from the other end of the reading. These positions all have the
same parity. Two distinct centers are at distance at least four,
as are two distinct midpoints. A center at distance zero or two
from a midpoint has a neighboring Y and cannot be isolated. Padding
ensures spacing at least four across the ends as well.

Cut the circle and lift the initial portion by one period. Match
one center with one midpoint at lifted coordinates x < y. Put the
center on its physical arm and use the other arm for the double
at the midpoint plus and minus one. In either orientation the
head span is y−x+1. The closing distance is y−x−1 and the outer
distance is period−(y−x)−1. Both are at least three, so neither
cap loses anything. For nested pairs ordered by increasing left
and decreasing right coordinate, unchanged orientation gives a
center advance at least four and a partner advance at least two,
both even. At a change both advances are odd and at least three.
[SwingMatch](SquareFold/SwingMatch.lean) checks both switches and
the site memberships. [SwingList](SquareFold/SwingList.lean)
uses the directed drawing proof. The charge is four half contacts
per pair, so even with one half contact unpaid the fold scores at
least twice the number of pairs.

**Four groups.** Suppose two X groups of sizes r,s alternate
with Y groups of sizes u,v. In cyclic order match the first
group against the fourth from opposite ends and then the
second against the third, skipping excess on each side.
[SwingCircle](SquareFold/SwingCircle.lean) proves this also
after rotation. The two mixed totals are min(r,u)+min(s,v)
and min(r,v)+min(s,u). Each single group can also be matched
to the combined opposite groups. Select the best of these six
folds by actual score. Write h = ⌊(W−1)/2⌋ and y = u+v > h.

Suppose all six fail. Order sizes so r ≥ s and u ≥ v. We have
r ≤ h. If r+s > h then u ≤ h as well. If r ≥ u then s < v
and u+s ≤ h, so r+s ≤ 2h−⌈y/2⌉. Otherwise s ≥ v, since s < v
would match all r+s. Now r+v ≤ h and v ≥ y−h. Consequently

    r+s ≤ max(h, 2h−⌈y/2⌉, 2(2h−y)).

[SwingBound](SquareFold/SwingBound.lean) proves the inequality.

**Why the groups occur.** A bin of isolated X sites is labeled
by the next Y representative. Shift each representative one
position back, placing a double at its midpoint. This crosses
or reaches no isolated X site. If there are exactly two live
labels, cut at the first shifted label and split again at the
second. Within each interval every midpoint precedes every
retained X center, since an intervening midpoint would have
provided an earlier label. Thus the four ordered groups above
contain every midpoint and every isolated center. Empty groups
are allowed. [SwingCut](SquareFold/SwingCut.lean),
[SwingSites](SquareFold/SwingSites.lean) and
[SwingOwners](SquareFold/SwingOwners.lean) establish these
facts including wraparound. At most x X sites are omitted from
the fixed centers, so E ≤ x+r+s. [SwingWitness](SquareFold/SwingWitness.lean)
transfers the folded chain back to the original reading and
combines both readings. [SwingAccept](SquareFold/SwingAccept.lean)
uses this bound only at P=2 and W ≤ 2y. The rounded ordinary
bill tightens the product cutoff to ⌊(B−δ)/2⌋−m(E,F,hₓ,c).

**Validation.** The kernel checked request 20 in 269 seconds,
peaking at 6.84 GB resident. The full build and 1,839 dependency
checks passed with only standard axioms. Run
`python3 audit_swing_runs.py` for the separate audit. It tested
131,071 HP words through length 16, including 39,040 readings
with two live bins. A nested matching computed by endpoint
deletion met all six bounds. In 1,488 readings it improved on
all single-group attempts. Direct optimization over block sizes
checked 611 threshold and double-count pairs. The independent
numerical comparison used these direct optima and tested 81,729
isolation trials, 261,251 mark tuples and 15,145,661 part-count
pairs at 119. No assertion failed.

## Opposite marks on full doubles

[TwinBridge](SquareFold/TwinBridge.lean) adds (122,43), index 21,
and hence all budgets 122–124. Thus all words with lo ≥ 59 join
lo ≤ 14 and 52 ≤ lo ≤ 56 in the rounded walk theorem
`twin_parities`. There are 274 paid requests and the outstanding
indices are 0–14, 19, 290 and 291. The construction is unchanged.
The following refinement of the manuscript's marked comparison only
changes the proof of the guarantee.

Fix the reading with the larger directed edge count q. As before
write f,c,i,A and g,d,j,B for the four types of marked units on the
two arms. Let n,m count the long fully marked doubles and let
l = A+n, r = B+m. Use the arm coordinates in which marks occur at
opposite positions. If x and x+2 form a fully marked X double,
the opposite site −x has a predecessor −x−2 on Y. Thus the mark at
−x is not long. These sites are distinct over full doubles. Exchange
the arms to get both bounds

    f ≤ q−r,     g ≤ q−l.

[The formal proof](SquareFold/TwinPrice.lean) identifies exactly
these marks with members of the intersection of the two directed
mark sets, then applies the degree-one identity. Also n ≤ f and
2f+A ≤ q, so n ≤ q−l. Likewise m ≤ q−r. Thus each of n and m
is at most q−max(l,r). This couples the two arms even when one
arm has few long entries.

**Recovering the single marks.** Assume q ≥ 7 and l,r ≥ 2.
Put D = 4q−l−12+4[l ≤ r] and H = 4q−r−12+4[l > r]. In the
[curved product inequality](SquareFold/Curve.lean) retain the
terms 8(rc+ld). Adding the opening and overlap estimate
`Matrix.charge_full`, using the X bound on the subtracted minimum
when l > r and the Y bound otherwise, gives

    8 credit ≥ 4q(q−1)−8(q−max(l,r)) + DA + HB
                 + 8((r−1)c+(l−1)d+z+singles).

Here singles = max(0,i−z)+max(0,j−z). In particular z+singles
pays either i or j. The last parenthesis is at least each of
c+i = q−2f−A and d+j = q−2g−B ≥ 2l−q−B. Use their maximum
with zero, since the second-only terms can share a credit. This is
[`twinCore`](SquareFold/TwinCore.lean). Decreasing either A or B by
one raises that maximum by at most one. Both D and H are at least
eight, so the entire bound is nondecreasing in each population.

**One assignment for both products.** Let x,y count doubles and
k count Y singletons. Let u count long marked X doubles, including
those marked only on the first site. Then n ≤ min(u,f). Substitute

    A₀ = max(0,l−min(u,f),l+max(l,r)−q),
    B₀ = max(0,r+max(l,r)−q).

Of the q−f marked X units, l−u are marked singletons. The free
X doubles therefore number at least X₀ = max(0,x−q+f+l−u).
There are at least Y₀ = max(0,y−q) free Y doubles and at least
max(0,r−k) long marked Y doubles. The disjoint supplementary
products add eight times

    spare(u,Y₀) + spare(X₀,max(0,r−k)),
    spare(i,j) = max(0,ij−i−j).

Minimize the combined bound over 0 ≤ f ≤ ⌊q/2⌋ and 0 ≤ u ≤ x,
using the same f,u in all terms. The actual pair is in this range.
Outside the stated hypotheses use 4q(q−3) from `Matrix.half`.
[TwinScan](SquareFold/TwinScan.lean) applies this bound after the
previous tests, using the same ordinary and posted bills, actual
bin counts and two-run cap. [Twin21](SquareFold/Twin21.lean)
checks both population orders by kernel reduction.

**Independent audit.** Run `python3 audit_twins.py` here. The
physical test evaluates both products directly on all 65,536 pairs
of subsets of eight aligned slots and 20,000 seeded larger examples.
The count test recomputes the underlying edge and flag constraints,
tries both part counts and uses separate assignments of long full
doubles and singletons. It keeps the exact imbalance loss and the
forced m long Y doubles. This last term matters in the independent
comparison, which omits several earlier Lean tests. The run checked
156,162 isolation trials, 494,974 mark tuples, 31,447,474 part-count
pairs and 4,907 final assignments. Both tests passed. No Python output
is used by Lean.

## Exact loss on marked pairs

[ExactMarkBridge](SquareFold/ExactMarkBridge.lean) adds (85,30),
index 8. The rounded comparison `exact_mark_parities` covers
lo ≤ 14, lo = 42, 52 ≤ lo ≤ 56 and lo ≥ 59. The 17 outstanding
middle requests are 0–7, 9–14, 19, 290 and 291.

Use the preceding notation. The product identity and the two
imbalance inequalities in [TwinCore](SquareFold/TwinCore.lean)
first give the loss (A−B)². The previous comparison replaced it
by lA+rB. Retain the entire difference

    lA + rB − (A−B)² = (l−A)A + (r−B)B + 2AB ≥ 0.

In detail, set i′ = i−c, j′ = j−d. The mixed-edge argument gives
|i′−j′| ≤ A+B. Expanding the two matrix products before the opening
charges gives

    8(product+second)
      = 4q² + 4q(A+B) + 4AB + 8(rc+ld) + 4i′j′
      ≥ 4q² + 4q(A+B) − (A−B)² + 8(rc+ld) + (i′+j′)².

The rest of the proof through the single marks is unchanged.
For q ≥ 10 the stronger expression still increases weakly when
A or B increases. For example, increasing a to A at fixed b loses
at most 8(A−a) in the maximum term. After this deduction the
increase is at least

    (A−a)(D+l−8−A−a+2b) ≥ (A−a)(2q−20) ≥ 0.

Use 0 ≤ a ≤ A ≤ l ≤ q. The other coordinate is symmetric.
Thus the same replacements A₀,B₀ work and the two-dimensional
minimum in [ExactMarkScan](SquareFold/ExactMarkScan.lean) is valid.

The single surviving tuple at 85 after the previous scan has
N=L=42, a=39, b=25, q=12, l=7 and r=5. With E=25, F=23
and caps 14 and 26, the earlier price of 673 allows P=25, Q=1,
Z=25. The posted bill permits at most 8(110−2·25+25)=680.
The stronger minimum over 0 ≤ f ≤ 6 and 0 ≤ u ≤ 3 is 683.
[ExactMark8](SquareFold/ExactMark8.lean) checks the full request
in the kernel. The two population orders coincide here.

The independent [calculation](audit_twins.py) at 85 checked
22,807 isolation trials, 80,748 mark tuples and 2,477,328 part-count
pairs. Of the direct physical tests, 9,195 exercised the exact loss
with q ≥ 10. The independent check at 122 was rerun as well.

## Four corners for the short counts

[CornerBridge](SquareFold/CornerBridge.lean) covers three more
requests, (99,35), (102,36) and (68,24). The last one is index 291.
Budget 67 still uses the endpoint case at index 2. The remaining
indices are 0–7, 9–12, 19 and 290. This gives 278 of 292 requests.
The rounded comparison `corner_parities` includes lo ≤ 14, lo = 42,
49 ≤ lo ≤ 56 and lo ≥ 59. In addition, `corner_words` applies at
budgets 68 and 69.

**Opposite matching.** Every Y double starting at w with both
sites marked gives X sites −w and −w−2. Send it to the X double
starting at −w if available and to the one at −w−2 otherwise.
The pairing criterion guarantees the latter exists in the second
case. Collisions between different Y doubles would require two
starts two apart, impossible for the disjoint pairs. This proves
g ≤ x in [CornerPrice](SquareFold/CornerPrice.lean). The earlier
bound g ≤ q−l holds simultaneously.

**Retaining the short counts.** Use the same notation as in
[the two-population argument](#opposite-marks-on-full-doubles).
Fix n,m,f,g and put A = l−n, B = r−m. Then

    I = q−2f−A = c+i,       J = q−2g−B = d+j.
    0 ≤ c ≤ C = min(r,I),    0 ≤ d ≤ D = min(l,J).

The bounds use the forced opposite long marks for short entries.
Expand `Matrix.charge_full` with i = I−c and j = J−d. Write

    T = (q−f)(q−g)+fg+A(q−g−J)+fB−3q+2f+2g+I+J−min(f−n,g−m).

Using z+singles ≥ i and then z+singles ≥ j gives the two bounds

    credit ≥ T + I + (r−J−2)c + (l−I−1)d + 2cd,
    credit ≥ T + J + (r−J−1)c + (l−I−2)d + 2cd.

For fixed c each right side is affine in d, so reducing to the
two endpoints can only lower its minimum. Now reduce c to its
two endpoints in each of those expressions. Thus for coefficients
a,b the part ac+bd+2cd is at least

    min(0,aC,bD,aC+bD+2CD).

Take the larger of the two separate lower bounds. They need not
have the same minimizing corner. [CornerBill](SquareFold/CornerBill.lean)
allows degenerate rectangles as well.

**Computational proof.** Let t = min(x,q−max(l,r)).
[CornerScan](SquareFold/CornerScan.lean) uses the following inclusive
ranges, with integer division rounded down.

    0 ≤ n ≤ min(t,l),    n ≤ f ≤ min(x,q−r,(q−l+n)/2),
    0 ≤ m ≤ min(t,r),    m ≤ g ≤ min(x,q−l,(q−r+m)/2),
    n ≤ u ≤ x.

These contain the physical tuple. In particular the new matching
bound limits both m and g. Keeping g gives at least max(0,y−q+g)
free Y doubles, since q marks hit just q−g units. At least
max(m,r−k) Y doubles have long marks. As before u is the number
of long marked X doubles. Add the two disjoint spare products with
these populations and minimize the sum, multiplying by eight once at
the end. [CornerAccept](SquareFold/CornerAccept.lean) combines this
with all earlier scores. The arithmetic is checked in the kernel
for [99](SquareFold/Corner13.lean), [102](SquareFold/Corner14.lean)
and [68](SquareFold/Corner291.lean).

**Independent check.** Run `python3 audit_corners.py`. For the
surviving numerical assignments it evaluates the short counts
throughout the rectangle, taking the larger credit at each point.
The assignment of marked singletons is also explicit. This check
uses the actual number of edges in both orientations together, so
negative isolation counts are impossible and zero isolation on one
arm gives an empty run product. The physical test covered 85,536
pairs of sets. The numerical totals were

| Request | Isolation trials | Mark tuples | Part-count pairs | Short assignments |
|---|---:|---:|---:|---:|
| 99 | 49,990 | 190,904 | 8,305,251 | 2,033 |
| 102 | 97,709 | 368,542 | 17,261,971 | 3,861 |
| 68 | 26,376 | 109,287 | 1,806,746 | 961 |

All passed. The audit supplies no premises to the Lean proof.

## Four fixed intervals for request 116

This is a **proposed argument**, outside the certified results.
[ProbeCorner](ProbeCorner.lean) has 399 survivors at index 19.
[Probe19](Probe19.lean) prints `(0, [])` and `true` when run with
`lake env lean Probe19.lean`. This tests arithmetic in the evaluator.
The hypotheses below need proofs, and the table needs kernel reduction.
Neither diagnostic is imported by the library.

Keep the same f,g,n,m,u as in the four-corner proof. Condition on
g, rather than minimizing over it before estimating the runs.

* Each of the g disjoint opposite pairs at distance two contains
  an X site outside the fixed centers. Both sites have a neighbor,
  so these g omissions are nonisolated. Also q−l Y sites have two
  X neighbors. At least one of each such pair is outside the centers
  and each omitted site can occur at most twice. Thus the number
  of **isolated** omissions is at most d = x−max(g,⌈(q−l)/2⌉).
  In the two-run bound even x−g in place of x suffices for the probe.
* With q−f marked X units, l−u of them are singletons. Every marked
  singleton is long, and every long mark outside a double is a singleton.
  Hence q−f−(l−u) ≤ x, giving u ≤ x−q+f+l.
* Represented X runs satisfy P ≤ Q+b−⌈F/2⌉ by the gap argument in
  [RETAIN §2](../RETAIN.md). Cut at one isolated X from each such
  run. No Y double crosses a cut. The units meeting isolated Y sites
  occupy at most Q gaps and number at least ⌈F/2⌉. Each remaining
  gap requires a different unit. Prove this for the actual bin labels.

For a chosen X run with R isolated centers, take 27 or 28 Y
midpoints in circular order after the run. No midpoint separates
the chosen centers. Assign all other isolated centers to slots
according to the number of preceding midpoints. For a slot interval
[i,j] containing S centers, keep the first i and last y′−j of the
chosen y′ midpoints. This gives four groups in cyclic order with
sizes R, i, S and y′−j. Use the two mixed orders and the single
group comparisons of [SLOTS §2](../SLOTS.md). Failure at W=41
allows at most 20 matches, so R ≤ 20 whenever y ≥ 21.

| y′ | Condition | Slot intervals | Respective upper bounds on S |
|---:|---|---|---|
| 27 | R ≥ 14 | 0–6, 7–13, 14–20, 21–27 | 20−R, 6, 6, 20−R |
| 28 | R ≥ 16 | 0–4, 5–12, 13–20, 21–28 | 20−R, 4, 7, 20−R |

At either end there are at least 21 midpoints on one side, so
R+S ≤ 20. In the two inner intervals match R to the larger
outside group and S to the smaller. For instance at 28 in slots
5–12 the groups have 5 and 16 midpoints. The main run can take
16, leaving room for only four more. Summing the four intervals
and adding R gives E−d ≤ 52−R or E−d ≤ 51−R respectively.
Therefore a single run has at most d+20 isolated sites, with
the following additional bounds.

* If y=27, use d+max(13,52−E+d).
* If y≥28, use d+max(15,51−E+d).

The new trials use the existing drawing on four ordered groups
after discarding unused sites. They must be included in the plan
and covered by the final time proof. Conditioning the price on g
is important. For an efficient proof, test the run counts and
bins before the expensive minimization, split by q and by unit
counts where necessary, and use one kernel worker at a time.

## Proved interval and gap bounds

[SlotCases](SquareFold/SlotCases.lean) proves the implication from a
successful `SlotScan.test` to payment by a legal candidate for any
fitting word. It uses the four intervals above and the following
details. All inequalities concern the **same** reading and its
actual marked units. There is a separate trial for each reading.

1. For the reverse gap bound, mark each of the b Y units that is
   the next label of some isolated X site. This marks exactly P
   units. Independently mark the units containing isolated Y sites.
   This second set has at least ⌈F/2⌉ elements. For each doubly
   marked unit pick one isolated Y site in it. In cyclic order
   between any two distinct picks there is an X head. Indeed take
   an isolated X site assigned to the later label. The earlier
   label precedes this X site, which precedes its own label.
   Moving a Y label back to its picked site or moving the X site
   back to its head changes a position by at most two. Isolation
   separates the opposite sites by at least three, preserving the
   order. Apply this on both arcs. The picked sites have different
   preceding X heads and so use distinct nonempty Y bins. Inclusion
   and exclusion gives P+⌈F/2⌉ ≤ b+Q. See [SlotGap](SquareFold/SlotGap.lean)
   and [SlotBins](SquareFold/SlotBins.lean).
2. [SlotSites](SquareFold/SlotSites.lean) counts isolated omissions
   using both bounds above. Choose the X bin with most isolated
   sites. Cut just before its Y label u, at u−1. When u ends a double
   the midpoint u−1 is first. Every Y midpoint precedes every isolated
   X site of this bin on the lifted line, by the next-label rule and
   isolation. Take **all** free X centers beyond the last midpoint as
   the terminal group R. It contains the free centers of the chosen
   bin, even when other bins contribute extra centers. Its size plus
   the total number of isolated omissions bounds that bin from above.
3. Use the full midpoint list V. A center with i preceding midpoints
   has rank i. A nonempty band of ranks [i,j) has at least i
   midpoints before its first center and at least |V|+1−j after its
   last. There are no ties. Discard all other midpoints for this
   trial. [SlotDraw](SquareFold/SlotDraw.lean) compares actual folds
   on the four ordered groups, including both mixed orders. Empty
   bands contribute zero. [SlotFour](SquareFold/SlotFour.lean)
   and [SlotTail](SquareFold/SlotTail.lean) sum the bands. The final
   interval extends through rank |V| even for more than 28 midpoints.
   Extra midpoints can only improve the lower bounds used for the
   outside groups. [SlotWitness](SquareFold/SlotWitness.lean) also
   compares the two-run fold using the actual number of free centers.
4. [SlotPrice](SquareFold/SlotPrice.lean) bounds the number of long
   marked doubles and [SlotAccept](SquareFold/SlotAccept.lean) checks
   both the preliminary test and the test at the actual g. The
   latter uses g simultaneously in the counted omissions, two-run
   comparison and posted charge. The run counts used in the ordinary
   and posted comparisons are identical. [SlotPlans](SquareFold/SlotPlans.lean)
   takes the highest score with all prior candidates. This supplies
   an existence proof. Realizing the family on a polynomial-time
   machine remains a separate obligation.

[The independent audit](audit_slots.py) fixes actual edge counts,
enumerates interior short assignments, and packs columns directly
for the two prescribed part counts. It tests 898,510 mark tuples,
57,165,129 initial part-count pairs and 304,635 short assignments.
7,397 assignments require the strengthened checks, with 570,236
repacked count pairs. It also checks the two directed readings,
cuts and ranks on all words of length at most 13 and on random and
structured longer examples, including 27, 28 and 29 midpoints.
Of 71,608 nonempty readings, 14,026 attain equality with a positive
X bin count in the reverse gap bound. There are 87,198 cuts and
43,892 direct capacity checks. An initial audit assertion of equality
in the first interior bound was too strong at 29 midpoints. For
example R=19 permits only three centers there. The proved inequality
allows up to four. The corrected audit checks upper bounds.

## Bisection by individual sites

[SiteCases](SquareFold/SiteCases.lean) reduces a further payment to
a finite test. The change to the two-block drawing is useful at the
boundary where the whole-unit cut might leave one block too small.

Let X have a units including x doubles. Let Y have L sites and k
singleton units. If all candidates score below W, then under
3x ≤ W and 2a+x ≥ 2(W+k)+5 each Y bin contains at most
**2W−L−x** isolated sites. In particular W=28, a=36, x=3,
L=39, k=7 gives a cap of 14 at equality in the weight condition.

* Start in a nonempty Y bin of size r. Read the X sites cyclically
  from any one of its isolated sites. All sites of the bin induce
  the same order. The known comparison holds at unit heads. Moving
  the start to the second site of a double passes no isolated Y
  and the only X passed is the head. This proves the same comparison
  for a split at any site, including one inside a unit.
* A set has weight equal to its site count plus its unit count,
  after regrouping. Take the first prefix of weight at least
  ⌊(2a+x)/2⌋. The weight increment is at most two since the number
  of disjoint pairs cannot decrease. The remainder and prefix
  have combined weight at least 2a+x. Indeed their pairings give
  disjoint pairs of the whole set. Hence both weights are at least
  W+k+2. [SiteBisect](SquareFold/SiteBisect.lean) proves this with
  explicit injections into the greedy pairs.
* The original cut at an isolated site breaks no X double. The new
  cut breaks at most one. Every surviving pair can still be matched
  after regrouping, so the two blocks retain at least x−1 doubles
  together. [SitePartition](SquareFold/SitePartition.lean) verifies
  the two outside arcs. The r sites occur twice and at most one
  Y site occurs neither time. In each arc there are at most k+2
  singletons by the clipping lemma.
* Let d be the double count in a block of b units and let s outside
  sites form u units. The block drawing pays at least
  n+min(n,d)+min(n,s−u), with n=min(b,u). For u ≥ b this is at
  least 2b+d−(k+2) ≥ W. Otherwise s+d ≥ W would give u ≥ d
  since 2u ≥ s ≥ W−d ≥ 2d, and the drawing would pay s+d.
  Thus s+d ≤ W−1 on each block. Summing gives
  L+r−1+x−1 ≤ 2(W−1), proving the claimed cap.
  [SiteTrial](SquareFold/SiteTrial.lean) and
  [SitePrice](SquareFold/SitePrice.lean) use the largest bin in
  each reading. The earlier stronger cap stays available whenever
  its higher weight requirement holds.

[Independent audit](audit_site_cut.py) recomputes pairings by a
maximum matching recurrence. It checks every binary word through
length 13, longer random words and balanced 39/39 examples at the
weight threshold. It inspected 185,104 cuts. Of 34,584 chosen cuts,
9,440 broke a double. Of 114 trials exercising the bound with
the populations above, six broke a double. The numerical pass
checked 148,429 mark tuples, 3,705,478 pairs of part counts and
1,163 interior assignments. Leaving out the reverse gap produced
a tie at q=9, x=4, y=16, l=7, r=1. Applying the proved inequality
2(P−Q) ≤ 2b−F excluded 154,241 count pairs and the replay passed.
No proof term uses this audit.

## Four intervals close request 116

At (116,41) the two orders of the arms have populations 57,58
and 58,57. Apply the preceding interval, gap and price bounds at
the actual matrix and part counts. A failure to reach 41 would
therefore give a surviving tuple of the test in
[SlotScan](SquareFold/SlotScan.lean). There is none.

[Slot19](SquareFold/Slot19.lean) proves the last assertion by kernel
reduction of both searches. Segment endpoints cover q from 0 through
64, with each join starting one above the last endpoint. In the
larger orientation we further divide expensive rows by Y unit count
b = 29, b = 30 and b ≥ 31. At each of 29 and 30, split r into
0–4, 5–6, 7–8 and ≥9. The guard on a piece accepts everything
outside that piece. [SlotSplit](SquareFold/SlotSplit.lean) picks the
piece containing the actual r before removing its guard. This
justifies the partition even when the earlier tests have already
eliminated some rows. The revised q=14 reduction used 9.66 GB
peak resident memory locally. Earlier unsplit attempts combining
q=14 with q=15 exceeded 24 GB. The files import one another to
serialize these calculations during an ordinary build.

[SlotBridge](SquareFold/SlotBridge.lean) now calls the payment
theorem without any table hypothesis at index 19. The 279 proved
entries include every middle target at least 35. In particular,
the population cases 57 and 58 join the previously proved coverage
through 56 and from 59 onwards. The same choice of plans outputs
a decodable legal walk with the rounded bound for every word with
smaller H parity count at most 14, exactly 42 or at least 49.
The general deterministic time bound remains open. All 1,977
axiom reports passed the audit with only standard Lean axioms.

## Site bisection closes request 79

Both populations are 39. In the absence of score 28 apply
[site_accept](SquareFold/SiteAccept.lean) to the disjoint arms,
using the bisection lemma for the Y cap and the ordinary
comparison together with the marked one. The actual tuple must
survive the test. [Site6](SquareFold/Site6.lean) checks the
opposite by kernel reduction over q = 0 through 64. The two
population orders coincide so a single proof suffices.
[SiteBridge](SquareFold/SiteBridge.lean) obtains the payment
at index 6, adding budgets 79 through 81. With both possible
end allowances this covers every word of smaller H parity count
39. Full build and all 1,985 dependency checks passed.

**Audit correction.** Reviewing the independent programs exposed
a one-unit discrepancy. In the absence of the other block test,
the whole-unit cut requires 2a+x ≥ 2(W+k)+6. At equality with
2(W+k)+5, the site cut gives a cap one unit larger, because it
can break a pair. Earlier versions of [audit_mass](audit_mass.py)
and the secondary check in [audit_slots](audit_slots.py) applied
the smaller cap at this borderline. Lean used the correct
conditions throughout. The corrected checks at 79 and 116 pass,
examining 7,192 and 478,791 additional pairs of counts
respectively. All affected mass, swing, twins, corners, slots and
site audits passed the revised count tests. The reported counts
above have been updated. No Python result is an input to the proof.

## Two product bounds close request 82

The populations at target 29 are 40 and 41. The two-arm
calculation benefits from retaining both products in the credit
formula and from exploiting the large number of Y doubles in
the remaining cases. Here is a proof of the refinements.

**The second product.** Write c,d for the two short first-only
counts, n,m for the long full counts, l=A+n and r=B+m. The
opening loss S is at most min(f−n,g−m)+c+d. Use the alternative
first product in the maximum defining the marked credit. Retain
the signed second product even when negative. Drop the
nonnegative remainder of the first product and the singleton
term. Both products subtract the first-first count, so its two
copies of z cancel the positive 2z. Substituting
q−f−i=f+c+A and q−g−j=g+d+B now gives the lower bound

    (f+A)(g+B)+fg+A(g+B)+fB−2(f+g+A+B−q)−2 min(f−n,g−m)
      + c(g+B+r−3) + d(f+A+l−3) + cd.

If g+r and f+l are both at least three, the second line is
nonnegative. Take the maximum of the first line and the earlier
corner bound. Otherwise retain the corner bound alone.
[DualCutPrice](SquareFold/DualCutPrice.lean) proves both this
comparison and validity of every search interval at the actual
values of n,m,f,g and the number of long X doubles.

**Four intervals at score 29.** Suppose there are y ≥ 19 Y
midpoints. Roll the circle at the chosen Y label. Write R for
the number of free X centers after the last midpoint, U for
the remaining free centers. If no offered drawing reaches 29,
R ≤ 14. Group U by the number of preceding midpoints into
[0,5), [5,10), [10,15) and [15,y+1). The outside groups each
have size at most 14−R since at least 15 midpoints lie on one
side. For R ≥ 10 the two interior groups each have at most
four sites. The first has at least 5 midpoints to its left
and 10 to its right. Five sites in that group would allow five
matches on the left and ten terminal matches on the right,
paying 30. Interchange sides for the other group. Thus U+2R ≤ 36.
When y ≥ 20 and R ≥ 11 the first interior group has at most
three sites, by using eleven terminal matches, so U+2R ≤ 35.
[DualCutFour](SquareFold/DualCutFour.lean) takes the best of
the five drawings before applying these implications.

If E isolated X sites are guaranteed and at most D of them were
omitted from the centers, U+R ≥ E−D. The bin size is at most
R+D. It follows that the cap is D plus the minimum of 14,
max(9,36−E+D) and, when y ≥ 20, max(10,35−E+D).
[DualCutTail](SquareFold/DualCutTail.lean) proves this after
rotation. Use D=x−⌈(q−l)/2⌉ first, then also D ≤ x−g inside
the trial at fixed g. The cap is monotone in D and decreases
weakly with E. The Y bound from site bisection applies to the
same partition in both comparisons.

**Exclusion.** [DualCutAccept](SquareFold/DualCutAccept.lean)
shows that the actual counts survive the numerical test under
failure, first at the fast price and then at the actual g.
[DualCut7](SquareFold/DualCut7.lean) checks that nothing survives
in either order. Kernel reductions in four files took about
411 seconds combined on this machine. [DualCutBridge](SquareFold/DualCutBridge.lean)
incorporates index 7. Every budget from 79 to 86 is now covered.
The new rounded theorem is unconditional on the stated parity
ranges. It uses choice for the plans. The full deterministic
implementation is a separate obligation. The complete build and
2,019 axiom reports passed with only standard Lean axioms.

**Independent audit.** Run `python3 audit_dual_cut.py`. The
[program](audit_dual_cut.py) enumerates group sizes at 345 pairs
of midpoint and terminal counts. On the two populations it checks
295,893 mark tuples, 8,379,794 pairs of part counts and 3,719
interior short assignments. It evaluates both products at the
actual short counts. The second product removes 32 assignments
that passed the first. The remaining 48 require a fresh packing
comparison, with 8,384 further pairs of counts examined. No
assignment survives. The check is separate from the kernel proof.

## Marked returns from inserted blocks

[ReturnPrice](SquareFold/ReturnPrice.lean) proves a useful part
of [FIVE §1](../FIVE.md) equation (3). In each direction let P,Q
be the numbers of nonempty X,Y lists. With q directed marks and
g fully marked Y doubles the new necessary inequality is

    G + 2 Z − Q min(P,q−g) ≤ K.

Here G includes the additional credits on the free product.
The original schedule and the entire finite closure table are
unchanged.

1. The first reversed match of a marked block is charged three
   half contacts in the schedule. The old block price counts one
   of them and reserves two for the return. Subsequent reversed
   matches pay two each. A return to an ordinary pair with an
   unmarked Y unit needs at most one unit of reserve. Its Y label
   is 0, 1 or 2, so the regular bonus is at most one, and an
   opening has zero extra credit. [ReturnPair](SquareFold/ReturnPair.lean)
   proves that this permits increasing the price of the incoming
   block by one.
2. A final overlap after a reversed block feeds an ordinary pair
   of singletons, costing three in the closing rule. Its posted price
   before the same cap loss is at most four, so one unit of reserve
   suffices again. If no pair follows there is no return charge.
   [ReturnEnd](SquareFold/ReturnEnd.lean) proves both claims from
   the sum of feed prices, the closed replay and the actual layout.
3. A block is indexed by its outgoing X and Y heads. Viewed in
   common coordinates the next Y head is immediately before the
   block's Y head in circular Y order. For a retained block this
   follows by consecutiveness of the Y projections. When the
   block moves to an opening, its original Y head has position
   zero. The first pair uses the greatest Y position in that cut.
   [ReturnOrder](SquareFold/ReturnOrder.lean) treats these two cases
   by measuring positions from the proposed next head. The first
   strictly positive position among Y heads is unique.
4. Only heads immediately following a marked Y head in this
   circular order need to retain the second unit of reserve.
   There are at most q−g of them. A single Y head cannot have
   a distinct successor. [ReturnCharge](SquareFold/ReturnCharge.lean)
   makes the choice before the block is drawn. [ReturnBill](SquareFold/ReturnBill.lean)
   proves coverage for each complete cut by peeling the last pair
   of a prefix, including the cases of an opening transfer, terminal
   overlap and a cut consisting solely of inserted matches.
5. An active block of length h now contributes at least 2h
   except for a deduction of one against those q−g heads.
   Even charging every such head against every nonempty Y list
   costs only Q(q−g). Summing over cuts and combining with the
   old PQ deduction proves the formula. The maximum of one best
   cut per direction suffices for the new price in both directions.

The [independent audit](audit_return.py) rotates the actual grouped
sites and compares each cut against the archived marked insertion
planner. On every binary word through length 12 plus 600 seeded
longer words it checked 17,922 nonempty readings, 146,636 plans
and 66,142 positive blocks. These included 8,685 transfers and
7,210 blocks with no return. The additional unit was recovered
31,050 times. The aggregate deduction improved strictly in 1,990
readings. Full build and 2,049 axiom reports passed.

## Returning blocks and staggered cuts

[ReturnFour](SquareFold/ReturnFour.lean) and
[ReturnTail](SquareFold/ReturnTail.lean) bound the biggest X bin at
targets 33 and 34. Remove the lost X centers. Write t for the number
of free centers in the last bin and U for all the others. Rotate the
largest bin to the end. If the chosen score is below 34, the single
drawing gives t ≤ 16. Split U by how many of the y Y midpoints precede
a center. For y ≥ 22 the four intervals of ranks have endpoints
0, 6, j, 17, y+1 with j = 11 for y = 22 and j = 12 otherwise.

For a band of size s and endpoint guarantees L,H on the two sides,
the two single drawings and the two mixed drawings each pay twice
their number of matched sites. A side of size at least 17 forces
s+t ≤ 16. Thus the two outer bands each have size at most 16−t.
For t ≥ 11 each inner band has size at most 5, since one can
match 11 sites of the last bin and up to six sites of the band.
This gives |U|+2t ≤ 42. For t ≥ 12 the first inner band has size
at most 4 and the second at most 16−j, giving |U|+2t ≤ 41 or 40.
When the isolation lower bound is E, at most
d = min(x−g, x−⌈(q−l)/2⌉) centers were lost. Thus E−d ≤ |U|+t
and the actual bin size is at most d+t. For exactly two bins the same
d can be added directly to the bound on the free centers.
[ReturnAccept](SquareFold/ReturnAccept.lean) applies these inequalities
and the preceding return deduction to the same actual partition and g.

### Skipping one head

Fix the largest isolated Y bin R and read the a X heads cyclically
starting just after its owner. Put k = 2b−L, the number of Y singles,
and n = ⌊(W+k+3)/2⌋. Suppose 3x ≤ W and
2n+2x−q+l < a. Among the a−2n central positions, at most x−f
hold a double without two marks. The long-mark capacity inequality
gives x−f ≤ 2x−q+l. Choose an eligible head v and write w for
its successor. Retain the X prefix before v in one drawing and the
suffix from w in the other. Each block has at least n units, so
its weight is at least 2n ≥ W+k+2. The sum of the two retained
double counts is at least x minus one if v was a double, and at
least x otherwise. [ShiftCut](SquareFold/ShiftCut.lean) proves the
rank argument and the site count with actual head fibers.

From v take the Y prefix through the last site of R. From w take the
Y suffix starting at the first site of R, removing w−1. The circular
order from v places w before every site in R. These two pieces cover
all L sites since w−1, if present, belongs to the prefix. Every site
of R occurs twice. If the omitted head starts a double, its second
mark guarantees v+1 in Y. Since w is a different head of the same
parity, w cannot be v+1 or v+2. Hence v+1 belongs to both pieces
and lies outside R by isolation. This additional overlap pays for
the omitted double. [ShiftOutside](SquareFold/ShiftOutside.lean)
proves coverage and overlap including cuts crossing the origin.

Each retained X block has no consecutive bonds to its Y piece.
Clipping increases the singleton count by at most two. The block
drawing therefore gives, for a score below W, an upper bound of
W−1 on the piece size plus the retained X doubles. Adding gives
L+|R|+x ≤ 2(W−1). [ShiftTrial](SquareFold/ShiftTrial.lean) and
[ShiftPrice](SquareFold/ShiftPrice.lean) use W = 34 in both readings.
The proof uses no estimate on the lengths of unmarked singleton runs.

The [geometric audit](audit_offset.py) uses explicit cyclic lists and
a maximum matching recurrence on all words of lengths 0 through 13
with longer seeded and constructed samples. It checked 7,641 eligible
cuts, 1,013 involving full doubles, and 3,694 nonvacuous rank tests.
The cap applied 1,113 times including 87 full doubles. The separate
[numerical audit](audit_shift.py) assigns short counts directly. It
tested 68,868 assignments for request 93 and 217,859 for request 96
and all 459 rank-capacity pairs in the relevant range. These programs
provide regression tests only. The Lean theorems do not read their outputs.

### Request 93

[Return11](SquareFold/Return11.lean) checks (93,33) by kernel
reduction. Both arm populations are 46. Each checked q band covers
all admissible values of the two unit counts and the one-sided
populations. The joined bands cover 0 through 64.
[ReturnPlans](SquareFold/ReturnPlans.lean) adds four families by
taking the highest actual score, so every previous comparison
continues to hold. [ReturnBridge](SquareFold/ReturnBridge.lean)
gives a legal decoded walk meeting the required ratio on the earlier
ranges and budgets 93–95. This includes smaller H parity population
46. The build and 2,095 axiom reports passed. The analogous
implication for request 96 still requires its kernel table.

## Keeping the singleton half contact

[HalfBlock](SquareFold/HalfBlock.lean) proves the block test of
[RETAIN §4](../RETAIN.md#4-a-stronger-two-block-bound) directly from
the complete cut. Match n units on each side in reverse, giving
priority to doubles. In half contacts the price for a pair with
masses i,j is 2+ij. This is at least i+j+1, so with d,e doubles
selected the total is at least 3n+d+e. Keep also the previous
bound 2(n+d+e). Both hold on the same cut.

Let the X block contain B units including d doubles. The outside
Y piece has s sites in u units with 2u−s ≤ k+2. Assume 3d ≤ W
and 6B+d ≥ 3W+k+1. If s+d ≥ W then s ≥ 2d, so u ≥ d. For u < B
we select all the Y units and all the X doubles. The previous
bound gives 2(s+d) ≥ 2W. Otherwise choose all B X units. If at
least B Y doubles are available, 4B+d ≥ 2W suffices. If fewer
are available the new half-contact bound is at least
3B+d+(W−d−k−2)/2 ≥ 2W−1/2. Integrality gives 2W, contradicting
the upper limit 2W−1 in every case. Thus s+d ≤ W−1.

[SixTrial](SquareFold/SixTrial.lean) applies this argument on both
sides of a split with n = ⌈(3W+k+1)/6⌉. The middle cut gives
L+|R|+x ≤ 2(W−1)+1 whenever a ≥ 2n and 3x ≤ W. If also
2n+2x−q+l < a the skipped-head argument removes the extra one.
The chosen folds work simultaneously for all W. For the skipped
head, take the largest guaranteed central margin
⌊(a−2x+q−l−1)/2⌋, with a line walk when the margin is below one.
[SixPrice](SquareFold/SixPrice.lean) takes the best of the drawings
for the fullest bin and the two readings.

[Direct pairing checks](audit_six.py) used every two mass sequences
of lengths zero through eight and 20,000 longer seeded trials.
Of 281,121 comparisons, 86,017 met the block test and 37,056
attained equality in its upper bound. In 10,270 cases the earlier
weight threshold did not apply. The build and 2,103 axiom reports passed.

## Distinct bins of equal size

[BinPair](SquareFold/BinPair.lean) restricts the free X centers to
any two prescribed bins. Order their Y labels u+1 < v+1 and cut at u.
Every kept center has one of these two owners. In each half of the
resulting order split at v, all retained Y midpoints precede the
retained X centers. Indeed, an intervening midpoint would give an
earlier available Y label. Moving labels back one position cannot
pass an isolated center. The two-block drawing now applies without
using centers from any other bin.

Write h = ⌊(W−1)/2⌋ and assume W ≤ 2y. The six comparisons for two
groups imply at most max(h, 2h−⌈y/2⌉, 4h−2y) kept centers if all
scores are below W. Add the **total** loss d once to obtain a bound
T on the sum of any two bin lengths. [BinWitness](SquareFold/BinWitness.lean)
selects a pair maximizing that sum before drawing, so its bound
applies simultaneously to the sorted list of labels. The projected
list of lengths retains multiplicities. No assumption that the two
lengths differ is used.

[BinMinimum](SquareFold/BinMinimum.lean) moves a largest X part t to
the front and removes just this occurrence. All remaining parts
are bounded by H = min(t,T−t). For P,Q positive part counts and
lower totals E,F we have E ≤ t+(P−1)H. Subtract one from every
part, contributing PQ to the sum of pairwise minima. Pack the
remaining F−Q sites under cap c−1 on Y, where c was the original
Y cap. Against this list keep the row of length t−1 and pack
E−P+1−t sites under H−1 on X. Each packing is a lower bound
by the row concentration lemma, with negative lower totals
replaced by zero. A singleton list has no tail to constrain.

The [independent checks](audit_bin_pair.py) tested 5,368 physical
bin pairs, including 3,166 equal lengths, and 37,636 pairs of
integer partitions through total 11 on each side. Using the pair
constraint improved the bound strictly 2,957 times. Full build
and 2,112 axiom reports passed.

## Both orders at request 96

[Shift12](SquareFold/Shift12.lean) proves the two population orders
(47,48) and (48,47) at target 34. For each order, split the range
of the mark count q into consecutive intervals covering 0 through
64. For large individual reductions [ShiftSplit](SquareFold/ShiftSplit.lean)
also splits the range of Y unit counts. The cases are joined in
Lean, using kernel reduction throughout.

[ShiftBridge](SquareFold/ShiftBridge.lean) uses the already proved
skipped-head drawing and the test for index 12. For every budget
at least 93, either the large theorem applies or the requested
target is at least 33 and its index is covered. Together with the
earlier cases this gives the decoded-walk guarantee at budgets
≤31, 68–69, 79–86 and ≥93. In particular the smaller parity count
may be any value ≥46. The earlier [independent scan](audit_shift.py)
includes both orders of request 96. All 2,122 axiom reports passed.

## Whole contacts and opposite readings

[EvenMarked](SquareFold/EvenMarked.lean) keeps only the protected
second credits. Each such pair pays at least two half contacts.
At an opening its heads avoid both forbidden distances by definition.
At a terminal it earns at least two after the cap loss. At an ordinary
pair use the second-credit entry of the bonus table.

There are at least (q−x)r−q protected pairs. Indeed the count before
deductions is at least (f+A)(g+B), since the remaining terms are
nonnegative. At most x marked X units are doubles, so f+A ≥ q−x.
Also g+B ≥ m+B = r. In the deduction for the two narrow distances,
the first-first count q−f−i−g−j+z plus the second deduction is at
most q, since z ≤ g+j and the second deduction is at most f.

On each marked cut, pay two half contacts per protected pair.
Deduct one per singleton-singleton pair to make the base even,
and pay 2 min(e,f)−2 for an insertion with both bins occupied.
Everything on this cut is even and bounded by 2v+1, hence by 2v.
Summing the cuts proves, with Z the sum of pairwise minima,

    2((q−x)r−q) + a+b−(a−x)k + 2Z−2PQ ≤ K.

[PairedEnds](SquareFold/PairedEnds.lean) counts X adjacencies of
spacing two. There are at most 2x−u, since a right endpoint either
ends a double or starts one, and the u long marked double heads
cannot be such starts. A full Y double uses one of these adjacencies.
When k = 0 the two readings use disjoint adjacencies. Otherwise take
the last physical site starting a Y double in both readings. The
next site two steps on cannot be a reverse start, so perfect pairing
gives a reverse start four steps on. This must also be a forward
start, a contradiction. [ReadingChoice](SquareFold/ReadingChoice.lean)
maximizes the mark count, breaking ties by smaller g. Thus if
k = 0 and 2g+u > 2x the total edge count is at most 2q−1, saving
two in K. [LinkPrice](SquareFold/LinkPrice.lean) uses that saving
for the same u as the supplementary product. For a second lower bound
on the credit it adds twice f+c−g−B−d, which is nonpositive by
the two size identities and the mixed-edge constraints, before
minimizing at the four corners.

The [physical checks](audit_both_readings.py) passed 21,408
perfectly paired readings. Dropping the perfect-pairing guard
gave 2,207 failures. The [independent request scan](audit_request73.py)
uses exact edge counts, enumerates the short marks, and builds
explicit partitions at each feasible peak. At request 73 it
examined 319,063 mark tuples, 115,468 short assignments and 12,800
explicit partition pairs. The new even bound excluded 672 of these
pairs. No tuple survived. The scan also uses two geometric bounds
for score 26, still to be linked to the drawings in Lean at this
checkpoint. All 2,139 axiom reports passed.

## Three occupied labels at score 26

[LinkFour](SquareFold/LinkFour.lean) and [LinkRanks](SquareFold/LinkRanks.lean)
use the terminal group of t free X centers after rotating one bin to
the end. Suppose there are y ≥ 17 Y midpoints and the chosen score
is below 26. We have t ≤ 12. Divide the remaining centers at ranks
5, 9 and 13. The two outer bands each have at most 12−t centers.
When t ≥ 9, both inner bands have at most three centers, by the
mixed comparisons with nine midpoints on one side and at least
five on the other. This gives U+2t ≤ 30 for the remaining population
U. If t ≥ 10 and y ≥ 18 one inner band has at most two centers, so
U+2t ≤ 29. This uses the actual number of available midpoints on
each side. In particular the bound is not extrapolated linearly
past nine. Substituting U+t ≥ E−d and adding the global loss d gives
the cap on every original X part used by the scan.

[Thin](SquareFold/Thin.lean) applies six drawings to a pair of bins.
Each free count is at most 12. If one contains eight or more, the
other has at most four. Indeed if it has at least five, the larger
intervening arc has either at least 13 midpoints, enough to take
13 matches on its own, or 9 through 12, leaving at least five on
the other arc. Mixing then gives eight plus five. [ThinFold](SquareFold/ThinFold.lean)
proves that the centers of each prescribed bin are all in its own
half after rotating. [Triple](SquareFold/Triple.lean) applies this
to the three unordered pairs of distinct labels. Either each has at
most seven centers or the total is at most 12+4+4. Thus three bins
give E ≤ 21+d. We charge the omitted centers once in total.

[LinkAccept](SquareFold/LinkAccept.lean) tests the bounds with the
actual peak and part counts. [LinkPlans](SquareFold/LinkPlans.lean)
takes the better fold among the new drawings and the earlier ones.
[LinkCases](SquareFold/LinkCases.lean) proves the implication from
a successful test to the required score on every eligible word.
The full build and all 2,167 dependency reports passed. This step
is independent of kernel replay of the numerical table.

## Request 73 and the 36 site parity class

[Link4](SquareFold/Link4.lean) joins consecutive mark ranges to
prove the test for the two arms of 36 sites, with score target 26.
For the expensive rows [LinkSplit](SquareFold/LinkSplit.lean)
separates the possible Y counts from 18 through 25. The serial
replay took 1,082 seconds including Lake overhead. Each numerical
leaf uses kernel reduction. [LinkBridge](SquareFold/LinkBridge.lean)
then discharges index 4 and applies the result to budgets 73–75.
The capacity of a word with smaller parity 36 is either 73 or 74,
so both possibilities are covered.

The [shared comparison](SquareFold/PairedSupply.lean) also exposes
an extension premise for subsequent tests. It supplies the chosen
reading, both actual partitions, the current bill and the earlier
bounds. Each new test must prove its own rejection impossible with
those data. The full build and 2,175 axiom reports passed. The
decoded-answer statement here is for the search using choice.
The polynomial-time realization remains to be proved.

## Singleton credits at score 22

[SingleBonus](SquareFold/SingleBonus.lean) uses the singleton
observation of SLOTS §4. Let σ count marked X singletons and
let j count Y units marked only at the second site. On their
product the ordinary bonus is two. Omit openings, at most σ+j,
and all potential shallow turns, at most j since the Y head
determines the X coordinate at that distance. No deep turn can
involve an X singleton. Of the remaining pairs each was charged
at most once, since the second-credit set requires a first Y
mark. They are disjoint from both products involving free doubles.
Thus at least σj−σ−2j more half contacts are available. With
e = max(0,q−f−x) ≤ σ, the expression (e−2)j−e is also valid,
using nonnegativity when j = 0.

[SavedBill](SquareFold/SavedBill.lean) keeps that credit in both
marked insertion bills. [SinglePrice](SquareFold/SinglePrice.lean)
uses the actual j = J−d, so the correction is linear in the short
counts and the four-corner minimization still works. Independently,
[SingleFour](SquareFold/SingleFour.lean) cuts the remaining center
ranks at 4, 8 and 11. With y ≥ 14 the terminal count t is at most 10.
For t ≥ 7 the inner bands have at most three each. For t ≥ 8
the second has at most two and the first has at most two if
y ≥ 15. Both outer bands are bounded by 10−t. Consequently U+2t
is at most 26 in the first regime and at most 25 or 24 in the
second, where U is the population outside the terminal group.

[SingleAccept](SquareFold/SingleAccept.lean) also tests the marked
price alone. The insertion count Z is at least PQ by positivity
of the parts, so the insertion term after the debit is nonnegative,
including when a list is empty. [SingleExtension](SquareFold/SingleExtension.lean)
proves the test sound for actual folds and [SingleCases](SquareFold/SingleCases.lean)
applies it to the expanded choice of drawings.

The [independent check](audit_request62.py) counts actual marked
singletons for the two population orders. It passed 252,309 mark
tuples and 51,512 short-count assignments. The singleton correction
was positive in 30,529 assignments. The full build and 2,200
axiom reports passed. Kernel reduction for the numerical case is
a separate obligation.

## Request 62 in both orders

For request 62 the two selected populations are 30 and 31 and
the threshold is 22 contacts. [SingleSplit](SquareFold/SingleSplit.lean)
splits the finite test by the larger unit count while preserving
the original inclusive bounds. In each order the proofs cover
directed counts through 8, each of 9 through 15, then the tail
through 64. [Single290](SquareFold/Single290.lean) combines the
orders by conjunction. All numerical leaves use kernel reduction.
The serial Lake runs took 693 seconds in total with a peak reported
resident size of 9.78 GB for the largest run.

[SingleBridge](SquareFold/SingleBridge.lean) applies the geometric
implication from SingleCases to the new row, retaining the earlier
plan guarantees by score monotonicity. Budgets 62 and 63 both
use that same request. Taking the optimum walk as competitor and
rounding up proves the decoded score guarantee in `single_budgets`.
The full build and all 2,210 axiom reports passed. The remaining
obligations in [from_single](SquareFold.lean) include the seven
middle indices 0, 1, 2, 3, 5, 9, 10, the ten short sizes beyond 14
and the polynomial-time implementation. The current existence
proof uses choice.

## Two blocks of centers at score 27

This checkpoint proves three arithmetic implications. Their intended
geometric application at request 76 still requires Lean proofs.

Index the n double midpoints cyclically. Let x(i) count all X centers
in the first i slots, where a slot runs from one midpoint inclusive
to the next exclusive. A block of m slots has m−1 strictly internal
midpoints. Keeping the outside midpoints may cost one center at each
end of the block. Fourteen retained matches would give 28 contacts.
Thus for n = 18 a five-slot block should contain at most 15 centers.
Two disjoint blocks of widths m and 6−m leave fourteen midpoints in
two intervening arcs. If the first block starts at i and the second
at i+m+l−1 the arc lengths are l and 14−l. Either orientation
would suffice. Failure requires that for each t in {l,14−l} the first
block has at most t+1 centers or the second has at most 15−t.

[ArcCounts](SquareFold/ArcCounts.lean) proves that these inequalities
are inconsistent with 34 centers and two separate groups of five and
five or six and four midpoints with empty internal slots. Begin at
the first midpoint of the larger group. With equal group sizes start
on the side giving a smaller intervening arc. The second start index
is then 5 through 9 or 6 through 14. Each of the 14 cases uses a
short list of the displayed inequalities and integer arithmetic.
An SMT solver helped select inequalities. Lean checks each deduction
without calling the solver or taking its output as a hypothesis.

The intended use is for two Y bins containing at least 20 isolated
sites together, each of size at most 11. At most one site is a
singleton. At least ten doubles would be represented, with at least
four per bin. The remaining geometric argument must justify the
circular placement of these groups, including the partition at the
wrap, and both comparisons for the actual drawings.

[ArcPeak](SquareFold/ArcPeak.lean) handles a group of t isolated
centers in the first slot. For n = 17 and t ≥ 12, the two four-slot
blocks through that slot contain at most 30−t centers in their union.
Test the intervals [2,6), [6,10), [10,14) against the first slot with
12, 8 and 10 partners for the isolated group. They can contain at
most 3, 7 and 5 centers respectively. These bounds give at most 33
centers in total. For n = 18 and t ≥ 10 the two five-slot blocks
through the first slot again give 30−t. Intervals [4,9) and [9,14)
with 10 and 9 partners for the isolated group give 5 and 6. This
excludes 33 centers. Both proofs assume the block inequalities.

[ArcColumns](SquareFold/ArcColumns.lean) proves a new concentration
bound given that single Y counts are at most 11 and any two sum to
at most 19. Remove one from each positive part. For a residual row
of length t, truncate every residual Y part to t. If none, one or
two are shortened, the resulting total is at least the old total
minus 0, 10−t or 17−2t respectively. With at least three shortened
parts it is at least 3t. Thus when the residual total is at least
17+v, truncating [10,7,v] gives a lower bound. Apply this row by
row, then concentrate the X side by the existing packing lemma.

The [independent audit](audit_arc_counts.py) uses difference
constraints and branches on both assignments, without reading the
Lean proofs. It checked all 18 ordered placements, including both
orders of equal groups, both peak contradictions and 112,541 direct
truncation comparisons. The full build and 2,216 axiom reports
passed. [ArcScan](SquareFold/ArcScan.lean) combines these bounds
with the earlier marked prices. Its Lean evaluator returned true
at index 5. Neither the full numerical kernel proof nor the
transfer to physical walks is claimed here.

## Drawing the two blocks

[ArcDrawing](SquareFold/ArcDrawing.lean) gives a fold with the
following implication. If its score on the selected sites is below
27, then every four-group drawing has at most 13 matched pairs for
either assignment. Indeed, a violation produces a fold with at least
28 contacts by the earlier mixed drawing theorem. When there is no
violation, a straight line suffices for this implication.

Use **all** X centers, including those that coincide with Y double
midpoints. Sort the midpoints in one period as v₀,…,vₙ₋₁ and append
vₙ = v₀ + period. Count centers in half-open intervals. In [a,c)
discard centers at distance less than four from either endpoint.
Spacing four within X means losing at most two centers. The remaining
centers have room on both sides even across the period boundary.
See [ArcTrimEnds](SquareFold/ArcTrimEnds.lean).

For one interval [vᵢ,vⱼ) use midpoints outside its open interior.
There are n+i+1−j of these. For two intervals with indices i<j≤k<l
use the k−j+1 midpoints from j through k and the n+i+1−l from l
around to i. Roll just past vᵢ, so that vᵢ is the last of the
outside midpoints. This also works for j=k and l=n. The four groups
are in order and jointly spaced, so either assignment is legitimate.
[ArcBlocks](SquareFold/ArcBlocks.lean), [ArcIndices](SquareFold/ArcIndices.lean)
and [ArcTransfer](SquareFold/ArcTransfer.lean) give the resulting
prefix inequalities, including the slot straddling the cut.

[ArcTerminal](SquareFold/ArcTerminal.lean) rolls at the last
midpoint. Free terminal centers already have clearance and hence
count at full value in the first slot. Applying the peak inequalities
and charging the lost centers gives [physical_peak](SquareFold/ArcSites.lean)
in both readings. [ArcAccept](SquareFold/ArcAccept.lean) proves the
numerical implication conditional on the input bounds, including
the remaining Y pair bound.

An [independent enumeration](audit_arc_endpoints.py) checked 31,075
cuts on periods 12 through 18 by twos, including overlapping center
and midpoint sets. It checks losses, ordering, wrap spacing and both
inclusive counts. The full build and 2,240 axiom reports passed.

## Two large Y groups

[ArcRepresent](SquareFold/ArcRepresent.lean) counts the midpoints of
doubles represented in a set S of Y sites. Every unrepresented double
uses two distinct sites outside S. With 18 doubles and 37 sites this
gives |S| ≤ 2r(S)+1, where r counts represented doubles. Two bins
of size at most 11 summing to at least 20 would each have size at
least 9. They represent at least four doubles each. Apply the same
estimate to their union to obtain at least ten in total.

[ArcBinOrder](SquareFold/ArcBinOrder.lean) starts the circular
reading at the X head owning the first bin. Isolated sites of a bin
have the same relative order against every X center. Moving to the
midpoint of their double changes the position by one and cannot cross
or land on any X site, including the cut. All represented midpoints
of the first bin thus precede the second X head, followed by all
represented midpoints of the second bin. Within each group there are
no intervening X centers. The argument allows additional unrepresented
midpoints between those of a group.

[ArcRuns](SquareFold/ArcRuns.lean) passes from those groups to flat
prefix counts over the required number of consecutive ranks.
[ArcForbid](SquareFold/ArcForbid.lean) rotates to each group's first
midpoint. If one group has six or more, the other begins at a rank
between 6 and 14 in the corresponding rotation. This contradicts the
six-plus-four calculation. Otherwise both have five. The two forward
distances partition the 18 midpoints, so the shorter is between 5 and
9, contradicting the five-plus-five calculation. This proves
[physical_pair](SquareFold/ArcPhysicalPair.lean).

[ArcExtension](SquareFold/ArcExtension.lean) takes the better fold
from the two readings. [ArcPlans](SquareFold/ArcPlans.lean) adds it
to the plan and [arc_paid](SquareFold/ArcCases.lean) proves the score
implication for any passing numerical test. The new candidate still
uses choice. The full build and 2,266 axiom reports passed.

An [independent replay](audit_request76.py) varied the largest parts
on **both** sides and concentrated the remaining lists under their
respective pair limits. It checked 507,500 mark tuples, 293,143 short
assignments and 70,961 explicit partition pairs. No survivor was
found. The request 62 regression passed as well. Kernel replay of
the numerical test is a separate requirement.

## Request 76 in both orders

[Arc5](SquareFold/Arc5.lean) proves the score 27 test at index 5.
Both orders of sizes 37 and 38 cover the full directed range 0–64
by joining adjacent intervals. Large counts are separate theorems
and wide rows are split again at an intermediate X count. Every
numerical leaf uses kernel reduction. The serial replay of the
numerical modules took about 26 minutes in this checkout. The peak
reported resident set for a single invocation was 15.01 GB.

[ArcFinish](SquareFold/ArcFinish.lean) combines the checked test
with the geometric implication, inheriting the preceding cases. For
budgets 76, 77 and 78 the canonical request is 76 and its target is
27. Thus `arc_budgets` supplies a plan whose answer decodes to a
legal walk with at least ⌈69 OPT/200⌉ contacts throughout the enlarged
range. There are now 286 certified middle requests. The full build
and all 2,276 axiom reports passed. The only dependencies reported
were propext, Classical.choice and Quot.sound or subsets thereof.

The root theorem `from_arc` still requires a plan with the stated
properties and a time bound, the ten short cases and six remaining
middle requests. The existential plan in this milestone uses choice.

## Sixteen matches and the 23 site bound

[ArcDrawing](SquareFold/ArcDrawing.lean) through
[ArcTransfer](SquareFold/ArcTransfer.lean) now work with any
threshold h on the number of matches. A violation of the bound h
gives at least 2(h+1) contacts. In a cycle of n midpoints one block
uses n−h slots and two blocks use n−h+1 slots together. The earlier
score 27 proof specializes this to h=13. For score 31 use h=15.

[WideArcPeak](SquareFold/WideArcPeak.lean) gives the following bounds
on the number of free terminal centers, before the lost-center
allowance. The first and last comparisons bound intervals through
the terminal slot. All other intervals use the complementary
midpoint counts in both orders.

| Midpoints | Minimum centers | Maximum free terminal centers |
| --- | --- | --- |
| 19 | 39 | 14 |
| 20 | 38 | 13 |
| 20 | 39 | 11 |
| 21 | 37 | 10 |

For the third line, suppose the first slot has at least 12. Write
xᵢ for the center prefix, with x₀=0. The first five slots give
x₅ ≤ 17. The two-block test on [0,4) and [5,7) gives x₄ ≤ 15 or
x₇ ≤ x₅+3. In the first case use the free group against 12 partners
to get x₉ ≤ x₄+5. Either way x₆ ≤ 20. The tests at 6 and 11
give x₁₁ ≤ x₆+7 and x₁₆ ≤ x₁₁+6. Finally x₂₀+x₁ ≤ x₁₆+17
implies x₂₀ ≤ 38. An exploratory script initially included one
extra slot in the first comparison. The corrected proof uses
exactly five and includes the additional two-block comparison.

Now suppose two positive Y parts total at least 24. With 20 doubles,
three singletons and individual cap 14 each represents at least four
doubles and together they represent at least eleven. With 21 doubles,
one singleton and cap 13 each represents at least five and together
they represent at least twelve. Start at the larger group. The
possibilities contain [six and five](SquareFold/WideGap20_6.lean)
or [seven and four](SquareFold/WideGap20_7.lean) when n=20, and
[six and five](SquareFold/WideGap21_6.lean) when n=21. The arithmetic
files list sufficient comparisons for every separation. Lean checks
each implication by integer arithmetic. An SMT solver selected the
lists. [WideGap](SquareFold/WideGap.lean) proves they cover all
orders. [WideArcPhysical](SquareFold/WideArcPhysical.lean) gives
the physical X and Y bounds.

The [independent numerical check](audit_request76.py) passed both
requests. For 87 it checked 591,694 mark tuples, 1,030,166 short
assignments and 450,695 partition pairs. The full build and 2,294
axiom reports passed. The corrected [test](SquareFold/WideArcScan.lean)
returned true at index 9 in the evaluator. Its implication for the
plan and its kernel replay are separate steps.

## Plan implication for request 87

[ArcColumns](SquareFold/ArcColumns.lean) now allows an arbitrary
bound K on the sum of two residual column heights. If the individual
bound is c, use the three columns c, K−c and the rest. For a row of
height t, there are four cases. If no column exceeds t there is no
loss. With one such column the loss is at most c−t. With two the
loss is at most K−2t. With more the truncated row receives at least
3t. In each case the three-column expression is a lower bound.
For request 87 peel one site from each part. Now K=21. Use the
actual individual bound less one for c, so tighter physical caps
continue to help.

[WideArcPair](SquareFold/WideArcPair.lean) uses this calculation
and the pair bound for lists of length at most two.
[WideArcAccept](SquareFold/WideArcAccept.lean) combines these tests
with the charges at the actual number of marked doubles.
[WideArcExtension](SquareFold/WideArcExtension.lean) takes the better
of the two drawings obtained by the 16-match criterion, with the same
reading as the other charges. [WideArcPlans](SquareFold/WideArcPlans.lean)
adds this candidate to the plan. [wide_arc_paid](SquareFold/WideArcCases.lean)
proves the score implication, assuming a passing numerical test.

The [independent gap search](audit_wide_gaps.py) starts from the
full drawing comparisons and the total center count. Try the largest
allowed prefix at each index under the current difference bounds.
If a comparison fails, branch on its two alternatives and tighten
the bounds. This exhausted 1,367,975 nodes over 31 placements and
four peak claims. Full build and 2,306 axiom reports passed.
The root does not import unfinished numerical proofs.

## Three gaps from one circular reading

[ArcSix](SquareFold/ArcSix.lean) and
[ArcDistances](SquareFold/ArcDistances.lean) retain the number of
midpoints on each side of a pair of occupied X bins. The count
between two cut coordinates is the difference of the two midpoint
prefix counts. Thus for three ordered labels the distances are u,
v and w with u+v+w equal to the number of midpoints, even if a
distance vanishes. Each pair with group sizes x,y and distances
u,v+w satisfies the four single and two mixed drawing comparisons
with threshold 15.

[ArcTriangle](SquareFold/ArcTriangle.lean) proves a common bound
for m=20 and m=21 when u+v+w ≥ m. Suppose x+y+z+m > 45. No group
x can exceed 30−m. Otherwise both mixed assignments force each
other group to be at most 5 and x+y+m ≤ 40. Adding the third
group gives a contradiction. Consequently each pair sums to
at least 16. The single comparisons give u+v, v+w, w+u ≤ 15.
Each of u,v,w is at least m−15 and at most 30−m. Hence the larger
complementary arc v+w can hold all of x. The mixed comparison
gives x+u ≤ 15, since otherwise both x+y and x+u exceed 15.
Summing this and its two cyclic analogues contradicts the hypothesis.

[three_free](SquareFold/ArcThree.lean) covers all free centers by
the three actual groups and gives at most 25 free centers with
20 midpoints, or 24 with 21 or more. The
[independent enumeration](audit_arc_triangle.py) checked 4,440,417
admissible assignments, including 934,665 with an empty arc, and
attained both bounds for the abstract inequalities. The full build
and 2,321 axiom reports passed. [TriangleScan](SquareFold/TriangleScan.lean)
returned true for request 90 in the evaluator. The remaining
implications and kernel replay are needed to certify that request.

## Plan implication for request 90

Suppose neither of the two drawings gives 16 matches. With 22
midpoints and at least 39 X centers, a cluster of seven consecutive
midpoints gives six intervening slots with no center. Rotate at
the first midpoint. The prefix counts at slots 0 and 6 agree,
contradicting [the window inequalities](SquareFold/TrianglePeak.lean).
If all 22 Y units are doubles, any bin with 13 sites would have
at least seven representatives. Thus [each bin has at most
12 sites](SquareFold/TriangleSingle.lean).

Two bins with at least 21 sites between them now each have at
least nine. They require at least five representatives each and
at least eleven together. Rotating at the larger group gives a
six-plus-five placement, [excluded for every possible
separation](SquareFold/WideGap22_6.lean). For 21 midpoints with
two singleton units, or 20 with four, the individual limit is 14.
A combined size of 25 would require at least 11 sites each,
at least five or four representatives each respectively, and
at least eleven together. The earlier gap exclusions again apply.
[TrianglePhysical](SquareFold/TrianglePhysical.lean) passes these
pair limits and the one-slot bounds to the [column
test](SquareFold/TrianglePair.lean). Use the three-group bound
on the same reading. [triangle_paid](SquareFold/TriangleCases.lean)
then gives payment for a passing scan, using the existing plan.

The independent [window check](audit_wide_gaps.py) passed 43
placements, eight peak claims and the single-group claim in
1,936,290 search nodes. The [numerical check](audit_request76.py)
for request 90 visited 1,167,109 mark tuples, 2,846,166 short
assignments and 719,090 explicit partitions, with 2,434 triple
exclusions. Full build and 2,342 axiom reports passed. The
numerical check still needs its own Lean proof.

[SparsePieces](SquareFold/SparsePieces.lean) splits the right
mark count by residue modulo four. For an arbitrary admissible
count r apply the test for r modulo four. Its skip guard is false,
recovering the original row. Outer guards are identical in all
four proofs. This lets Lean release memory between kernel checks.

## A common loss for all marked counts

[triangleFirst](SquareFold/TriangleScan.lean) tests an entire
range of counts g of fully marked Y doubles at once. For a real
reading, d = min(x−g, x−⌈(q−l)/2⌉) is at most v = x−⌈(q−l)/2⌉.
Replacing d by v in the X cap, pair and triple bounds enlarges
the feasible set. The term subtracted from the bill is
min(P,q−g)Q. Replacing it by min(P,q)Q can only lower the bill,
since g and Q are nonnegative. Thus any real witness survives
these changes. Use either of the earlier lower bounds on the
bill or the faster of the marked estimates, subject to its
hypotheses. If the relaxed test cannot settle the cell, continue
with the original scan. [triangle_accept](SquareFold/TriangleAccept.lean)
now proves soundness of both branches.

For request 90 the [independent partition search](audit_request76.py)
compared the actual and relaxed ceilings 229,272 times. All
comparisons passed, 39,981 strictly. The full evaluator also
passed in both orders. [Triangle10Cells](SquareFold/Triangle10Cells.lean)
enumerates the unit counts for the kernel proofs. In the larger
cases a separate auxiliary lemma checks each residue. This
keeps temporary memory local to each check. The root build and
2,349 axiom reports passed through the first order's count 9.

## Equal arms at request 87

[WideArc9](SquareFold/WideArc9.lean) joins the checked intervals
from 0 through 64. They cover every directed count admitted by
the surplus bound. Both arms have 43 sites, so the two ordered
tests are identical. The kernel proof of the single test supplies
both conjuncts. The earlier independent replay at score 31 also
passed. [WideArcFinish](SquareFold/WideArcFinish.lean) combines
the score implication at index 9 with the previous cases. For any
budget from 87 through 89, the requested score is 31. Apply the
finite coverage and payment lemmas to every competing legal fold.
Taking a maximizer, rounding up and using the binary round trip
gives the claimed guarantee for the decoded walk.

The project build and 2,362 axiom reports passed. The new
[reduction](SquareFold.lean) to five requests still assumes the
remaining short cases, an efficient realization of the plan, and
the corresponding plan properties. Existence of a plan using
choice does not establish the machine bound.

[DozenScan](SquareFold/DozenScan.lean) is a prospective test at
index 2. It passes in the evaluator. Its suggested geometric
improvement uses the fact that a midpoint with two isolated
endpoints has no center at distance less than four. A neighboring
block can then keep a center normally discarded in the trimming
bound. Proving that assertion in the circular coordinates, deriving
the resulting bin bounds and replaying the test remain separate.

## Protected boundaries at twelve matches

The interval comparisons usually discard at most two centers, one
per end. If one boundary midpoint has both endpoints isolated
from X, no X center can be at distance 0 or 2 from it. The
coordinates have the same parity and the padding also protects
the join. Therefore at most one center is discarded.
[ProtectedTrim](SquareFold/ProtectedTrim.lean) bounds the two
trimmed intervals directly. [Guarded](SquareFold/Guarded.lean)
then strengthens either comparison incident to the protected
midpoint, including the copy of the first midpoint lifted by
a period. All other comparisons keep their original losses.

For a set S of isolated Y sites, let P count doubles with either
endpoint in S and K count doubles with both. If there are n
doubles among L sites, then |S| + 2n ≤ L + P + K. Indeed, at
most L−2n sites in S can be singletons. Every other site contributes
once to P+K. [GuardCount](SquareFold/GuardCount.lean) proves this
by injecting missing endpoints into the complement of S.

Suppose there are 16 doubles and one singleton, at least 30
centers, and no drawing yielding 12 matches. Rotate at the first
represented midpoint of a bin with at least ten isolated sites.
The represented midpoints form a cluster whose internal slots
contain no center. The window exclusions in [DozenPeak](SquareFold/DozenPeak.lean)
give P ≤ 5. The endpoint count gives P+K ≥ 9. Thus P = 5 and
at least four of the five midpoints are protected. The two
extreme midpoints have ranks 0 and 4. At least one is protected,
contradicting the strengthened inequalities in either case.
[DozenFive](SquareFold/DozenFive.lean) and
[dozen_single](SquareFold/DozenSingle.lean) prove the cap of nine.

The independent [window search](audit_wide_gaps.py) passed 34
two-group placements, three peak bounds and three single-group
claims in 171,452 nodes. The [independent numerical check](audit_request76.py)
for 67 passed with 430,410 mark tuples, 709,617 short assignments
and 356,562 explicit partitions. The full build and 2,388 reports
passed. The numerical check and window tests still need the rest
of the transfer to actual words and the complete kernel scan.

## Two protected groups and the score 24 plan

[DozenPhysical](SquareFold/DozenPhysical.lean) proves the two
limits on Y bins under the hypothesis of no twelve matches.

* With 16 doubles, one singleton and at least 29 X centers,
  suppose two bins, each of size at most 11, total at least 16.
  They require eight representatives together. Neither has six
  representatives, so each has at least three. Starting with the
  larger group gives either five plus three or four plus four.
  Both placements violate the window comparisons.
* With 15 doubles, three singletons and at least 30 centers,
  suppose two bins, each of size at most ten, total at least 19.
  Each contains at least nine sites, so each requires at least
  three representatives and they need at least eight together.
  Five plus three is again excluded. If both have exactly four,
  all eight doubles have both endpoints in the union of the
  bins. Indeed 19 sites require at least 16 endpoints. The
  first midpoint is therefore protected. [DozenGap](SquareFold/DozenGap.lean)
  applies the strengthened inequalities for four plus four.

The [three-group lemma](SquareFold/ArcTriangle.lean) now uses
a general match bound H and a number m of midpoints satisfying
H < m, 4H ≤ 3m and 2m ≤ 3H. For any three groups of sizes x,y,z
the claim is x+y+z+m ≤ 3H. If x+m > 2H, the pair comparisons
give either x+y ≤ H or both 2y+m ≤ 2H and 2(x+y)+m ≤ 4H.
To see this, take the larger of the two arcs. If x+y > H,
the larger arc is at most H, so the smaller has at least m−H
sites. As x > 2H−m, assigning x to the larger arc forces y
plus the size of that arc to be at most H. Also x ≤ H. These
give both displayed inequalities. Use the same alternatives
with z. In all four combinations the claimed total follows.
Thus in a violation each group is at most 2H−m and each pair
exceeds H. The sum of any two consecutive arcs is at most H,
so each arc has size at least m−H and at most 2H−m. Its
complement has size at least 2(m−H) ≥ 2H−m. Assigning x to
this complement forces x plus the remaining arc to be at most
H. Sum over the three cyclic choices for a contradiction.
At H=11 the caps are 18 and 17 for m=15 and 16. The independent
[enumeration](audit_arc_triangle.py) checked 798,799 assignments
here and repeated the 4,440,417 assignments at H=15.

[dozen_paid](SquareFold/DozenCases.lean) transfers the test to
the score of the expanded plan. This uses the original padded
word throughout, so this particular comparison does not need
the special two-end hypothesis. The root build and 2,405 axiom
reports passed. The numerical kernel proof is still in progress.

## One tight turn and boundary counts

For an odd target 2H+1 one may spend one contact in a drawing of
H+1 pairs. [CloseTurn](SquareFold/CloseTurn.lean) keeps the outer
end at separation at least four. At the inner end allow a center and
a double midpoint to approach within two. This leaves at least one
step after the end of the double. The opening cost is zero and the
closing cost is at most two half contacts. At an orientation change
only the side going from a double to a center may use spacing two.
Its actual advance is then at least one. On the other side spacing
four gives an advance of at least three. The directed table pays four
half contacts in this case. Thus a nested list of r pairs still gives
a legal fold with at least 2r−1 paid contacts.

Take alternating nonempty rows A, B, C, D around the period, with A
and C centers. Suppose A has separation four from its neighboring
rows and C has separation two. Draw A against D and B against C.
The outer end is at the A,D boundary and the inner end at B,C.
For the other pairing rotate the list to B,C,D,A, lifting A by a
period. Again the outside gap is at least four. Rotating twice
exchanges the roles of the two rows of centers. [CloseRows](SquareFold/CloseRows.lean)
and [CloseRing](SquareFold/CloseRing.lean) prove both comparisons.

Let xᵢ and yᵢ count centers strictly before and at or before the
ith midpoint, respectively. Then xᵢ ≤ yᵢ ≤ xᵢ+1 where the last
expression adds one to the count, and yᵢ ≤ x at index i+1.
The last boundary uses the lifted midpoint, with centers counted
only in the chosen period. Suppose no fold pays 2H+1. For one
interval [a,c] leaving H+1 midpoints outside its open interior,
either half-open count is at most H+1. Indeed trimming to separation
four at the included end loses at most one center, and the other
end already has separation two. Draw in the appropriate direction.

For the two intervals with indices i < j ≤ k < l, let the intervening
arcs have t and H+1−t midpoints in either order, both positive.
The fully separated row from the first closed interval has size at
least yⱼ−xᵢ−2. The second strictly open interval gives xₗ−yₖ centers
without trimming. If these reach t and H+1−t, the preceding drawing
succeeds. Interchanging which row is trimmed gives the second test.

    yⱼ ≤ xᵢ+t+1   or   xₗ+t ≤ yₖ+H
    xⱼ < yᵢ+t     or   yₗ+t ≤ xₖ+H+2

[CloseBlocks](SquareFold/CloseBlocks.lean), [CloseCounts](SquareFold/CloseCounts.lean)
and [ClosePrefix](SquareFold/ClosePrefix.lean) prove the transfer
including rows that cross the cut. The independent
[coordinate checks](audit_close_turn.py) covered 204,624 transitions
with 14,616 switches at advance one and 27,720 tight inner ends,
plus 98,963 trimming tests with 5,518 double endpoint coincidences.
The build and 2,430 axiom reports passed, including the kernel
segments through Dozen2L15 and Triangle10L21. These odd-target
bounds are available for further work on request 70.

## Odd target search and eight group limits

The hypothesis used for the tight-turn bounds is now failure to find
a chain of H+1 directed matches. This is a test on matches. Longer
chains can be shortened to the required prefix. [CloseSearch](SquareFold/CloseSearch.lean)
subtracts the same multiple of the period n from all coordinates so
that the first left coordinate lies in [0,n). Every other coordinate
then lies in [0,2n) by nesting and outer clearance. Residues and
advances are preserved. The finite list of possible matches has 8n²
entries including both orientations, before filtering.

[CloseTable](SquareFold/CloseTable.lean) computes a list of witnesses
at each length. Start with the empty list as the only chain of length
zero. For each new match keep the first continuation in the previous
layer that fits it. Each of two successive transitions advances at
least two steps on both sides. Together they advance at least four
and preserve parity, so the compatibility relation is transitive.
Hence only the first match of a nonempty continuation matters. By
induction, every realizable first match still has a witness, and each
positive layer has at most 8n² entries. The resulting deterministic
search for r matches takes at most r(8n²)² compatibility comparisons.
The proof checks the layer size and correctness. The full machine
bound including word access and reconstructing the walk remains open.

[CloseFirst](SquareFold/CloseFirst.lean) keeps the whole free first
group. If it supplies k matches and the other row starts at midpoint
l, the latter row may use every center strictly between midpoint l
and midpoint l+n−H, with n now denoting the number of midpoints.
Consequently x at l+n−H plus k is at most y at l plus H.
The wraparound interval uses the half-open comparison after rolling.
[ClosePeaks](SquareFold/ClosePeaks.lean) and [CloseSites](SquareFold/CloseSites.lean)
give the following upper bounds on the free group for H = 12.

| Double midpoints | Minimum centers | Free group cap |
|---:|---:|---:|
| 17 | 32 | 6 |
| 17 | 29 | 7 |
| 16 | 30 | 8 |
| 15 | 31 | 9 |

For a group on the other arm, rotate to its first represented midpoint.
If there are j+1 representatives the first j slots contain no center.
[CloseGaps](SquareFold/CloseGaps.lean) proves four exclusions under
this equality of prefix counts. [CloseSingle](SquareFold/CloseSingle.lean)
converts the upper bound j into 2j plus the number of singletons by
counting both ends of each unrepresented double in the complement.

| Double midpoints | Minimum centers | Representative cap |
|---:|---:|---:|
| 17 | 31 | 4 |
| 16 | 32 | 5 |
| 16 | 30 | 6 |
| 15 | 31 | 7 |

An SMT search suggested short subsets of inequalities. Lean proves
the exclusions by integer reasoning from those inequalities. The
[independent difference-constraint search](audit_close_prefix.py)
replayed all eight from the complete comparisons in 187 nodes,
propagating 3,161 forced choices. The [direct layout check](audit_close_table.py)
agreed with the executable Lean table on 50 layer decisions. The
full build and 2,468 dependency reports passed, including Dozen2L16,
the complete first order of Triangle10 and the second through R11.

## Request 67 joins the rounded guarantee

[Dozen2](SquareFold/Dozen2.lean) proves the finite comparison at
index 2. The arms both have 33 sites, so the same calculation covers
both orders. [Dozen2L](SquareFold/Dozen2L.lean) joins the consecutive
segments from q = 0 to 64. The bracketing and the final implication
use ordinary Lean proofs, and the segment decisions are reduced by
the kernel. The twelve sequential build commands including the
preparatory cells took about 55 minutes in total. The independent
[numerical replay](audit_request76.py) repeated the 430,410 mark
tuples, 7,816,032 part counts, 709,617 short assignments and 356,562
explicit partition comparisons with no counterexample.

[DozenFinish](SquareFold/DozenFinish.lean) applies the comparison
to the actual price of a legal plan, retaining all previous choices.
In particular a word with budget 67 has request 67 and target 24.
Since 69 times its optimum is at most 69 times the budget, its
decoded walk satisfies the ceiling guarantee. The proof for this
request does not need the additional hypothesis on the ends.
Budgets 68 and 69 use the previously established request 68.

The root build and 2,478 axiom reports passed. The closed theorem
[dozen_budgets](SquareFold/DozenFinish.lean) concerns the enlarged
range. The final reduction [from_dozen](SquareFold.lean) still needs
the short coverage after 14, payment for the four remaining middle
requests, and a polynomial-time machine for the same plans.

## Two bins at the odd target

Write y for the number of double midpoints, a for the number of
centers and k for the number of singletons on the midpoint arm.
Suppose the table fails at length 13. The representative caps on
one bin and the resulting caps on two bins are as follows.

| y | Minimum a | One bin | Two bins J | Forbidden splits |
|---:|---:|---:|---:|---|
| 17 | 31 | 4 | 7 | 4+4 |
| 17 | 30 | 5 | 8 | 5+4 |
| 16 | 31 | 6 | 7 | 4+4, 5+3, 6+2 |
| 15 | 32 | 7 | 8 | 5+4, 6+3, 7+2 |

[CloseExtra](SquareFold/CloseExtra.lean) adds the missing individual
cap in row two. For any putative violation, name the larger group
first. Each group has enough midpoints for one of the listed splits
r+s = J+1. Rotate to the first midpoint of the larger cluster.
If the second cluster starts at rank i then r ≤ i ≤ y−s. The
center counts in slots 0 through r−2 and i through i+s−2 vanish.
The open and closed prefix bounds contradict these two equalities.
[CloseSum](SquareFold/CloseSum.lean) combines the eight families of
arithmetic proofs covering 67 placements.

If every bin contains at most 2J sites, two bins exceeding 2J+k
together must each contain more than k, hence both have representatives.
The represented doubles of these bins are disjoint. Their union
contributes at most 2J sites, and the singleton contribution is at most
k in total. This proves the bound in [CloseYPair](SquareFold/CloseYPair.lean).
The independent [prefix replay](audit_close_prefix.py) checked all
placements and the individual bounds in 5,265 nodes with 62,350
forced choices. The build and 2,494 reports passed.

### Remaining work for request 70

The evaluator returns true for [TightTurnScan.test](SquareFold/TightTurnScan.lean)
at index 3. Kernel replay and the implication to a legal paid plan
are separate obligations. Use the two actual maxima t,i for the
peeled lists, capping the remaining entries by min(t,T−t) and
min(i,U−i) respectively for pair limits T,U. This simultaneous
concentration is needed even when either separate estimate fails.

The following additional *unproved* geometric statements are used
by the test. Sizes in this list are for free centers, before adding
lost centers. For y = 16, two groups total at most 13 when a ≥ 32
and at most 15 when a ≥ 31. Three total at most 17 when a ≥ 31.
For y = 15 and a ≥ 32 the corresponding bounds are 17 and 20.
For y = 16 and a ≥ 32 either all free groups have size at most four
or every Y bin has at most four representatives. The proof strategy
is to use both prefix counts cyclically, keeping a whole group
whenever it has clearance. In the case of two nines with y = 15,
the earlier pair comparisons force arcs of three and twelve.
A full center in any slot splitting the twelve into pieces between
three and nine would suffice. Pair each piece with a group of nine
and the arc of three with that center. This needs two switches.

## Two actual maxima

[TwoPeaks](SquareFold/TwoPeaks.lean) proves the simultaneous estimate
used at target 25. Let P and Q be the positive bin counts. Write
R(X,Y) for the sum of min(x,y) over pairs of entries. Subtract one
from each entry, accounting for PQ in R. For X of mass at least E
with pair sum at most T, choose an actual maximum t. The other
entries are at most h = min(t,T−t), so E ≤ t+(P−1)h. Retain t−1
and concentrate the remaining peeled mass of at least E−P+1−t
into full parts h−1 and a remainder. Take zero mass when the lower
bound is negative. If the cap is nonpositive there is no positive
tail to pack. The packed-minimum lemma shows this substitution
can only lower R against **every** second list. We can therefore
use the same t in both of the following tests.

* Pack the second peeled list using its individual cap.
* Choose its actual maximum i and apply the same argument there
  with its own pair bound, keeping i−1 as a separate part.

The [independent replay](audit_two_peaks.py) used direct minima for
the original score and layer counts for the packed bounds. Across
372 nonempty partitions through mass 13 it checked 708,964 joint
comparisons. Using the second peak improved 114,075 of these.

[TightTurnPair](SquareFold/TightTurnPair.lean) applies the estimates to
each pair of bin counts. [TightTurnAccept](SquareFold/TightTurnAccept.lean)
uses the same marked-site ledger throughout. Outside the range of
the old pair test twice the individual cap is sufficient.
[TightExtension](SquareFold/TightExtension.lean) proves that failure
to earn 25 furnishes the low-table premise in each reading, and
transfers the estimates to the word conditional on `TightGeometry`.
Its six fields list the three pair caps, two triple caps and one
joint alternative still to prove. The root build and 2,506 dependency
reports passed. The scan has kernel proofs through L12 on the first
side. The separate scan for 90 has reached R14.

## Rotating the odd bounds and excluding two fives

Assume a failed 13-match table. Let n midpoints have ranks 0 to
n−1, with a centers in all. Write X and Y for the numbers of
centers strictly before and up to a midpoint, respectively.
Extend each count by adding a on advancing n ranks. When the
reading begins at midpoint h, its new counts at i are the extended
counts at h+i minus X(h). Indeed before the cut wraps, the sites
in question are precisely the interval between the cut and the
query. After the wrap they are the disjoint union of the sites
from the cut to the end and those before the query in the old
reading. Include the query for the closed count. At i=n the
identity is required only for the open count. The lifted copy of
the first midpoint need not carry another center.
[CloseRotate](SquareFold/CloseRotate.lean) also proves the transformed
midpoint ranks, using the open-count identity on the midpoints.

[CloseWheel](SquareFold/CloseWheel.lean) now applies the earlier
one- and two-interval estimates at every h. For two intervals we
use lengths l strictly below the previous maximum 12, keeping the
closed count inside the period. A whole cleared group in slot h
also gives the stronger mixed estimates there.

To see why a bin gives one slot, use the cut just before its label.
Every midpoint then precedes every center from that bin.
[CloseBunch](SquareFold/CloseBunch.lean) shows this condition persists
under any change of origin, by lifting the cut itself. When reading
from a midpoint, the bin lies in the last slot before its cut.
If the cut is the origin it lies in the final slot. Otherwise the
origin precedes every bin center in the reading from the cut, so
each center lies before the cut in the reading from the origin.
All midpoints strictly before the cut precede all those centers.

Now let n = 16, a ≥ 32. Suppose a bin has at least five free
centers and an opposite bin has five or more representatives.
Read from the first such representative. The cluster forces
X(4) = X(0), so the free group lies in a slot h from 4 to 15.
[CloseJoint](SquareFold/CloseJoint.lean) gives a contradiction for
each placement by integer linear arithmetic on the cyclic bounds.
The solver used to select inequalities is outside the proof. Lean
checks the contradictions with a variable a ≥ 32.
[CloseAlternative](SquareFold/CloseAlternative.lean) converts the
result to a bound of four plus the omissions on the first side
or eight plus the singletons on the other side.
[Independent checking](audit_close_wheel.py) ran 381,024 rotation
comparisons and exhausted all twelve placements at the minimum
population in 104 search nodes. The root build and 2,524 axiom
reports passed.

## All six geometric claims for request 70

[CloseNested](SquareFold/CloseNested.lean) includes every fully spaced
nested matching in the odd table. For three nonempty groups of
cleared centers, rotate so the largest is in slot zero. For groups
of sizes x,y,z in slots 0,i,j, put l=i, m=j−i and r=n−j. Lifting
midpoint zero to the end leaves exactly l,m,r midpoints in the
intervening arcs. [CloseArcs](SquareFold/CloseArcs.lean) and
[CloseThreeRows](SquareFold/CloseThreeRows.lean) prove these counts
and all spacings, including the boundary of the period.

In the cyclic list x,l,y,m,z,r match the outermost rows inward,
then the next two, then the last two, reversing the second row
in each match. A block contributes the smaller row size. The
three blocks can be concatenated since all earlier left endpoints
precede the later ones and the right endpoints are in reverse
order. The odd table therefore bounds the sum of the three minima
by 12. Apply this argument also at each of the next two cuts.
Dropping a center group and merging its neighboring midpoint arcs
recovers the pair bounds. In dealing with arbitrary labels,
[CloseOrigin](SquareFold/CloseOrigin.lean) makes a common change of
coordinates preserving cardinalities and unions. Two groups sharing
one slot merge into a single cleared group. Empty groups may be
discarded.

**Pairs.** For n = 16 and a ≥ 31 each group has size at most eight.
If the largest has eight, the other has at most three, by the
cyclic inequalities at the 15 possible separations. Otherwise the
total is at most 14. When a ≥ 32 a violation of 13 would require two
sevens. The pair test permits only distances 4,5,11,12, each excluded
by [ClosePairWheel](SquareFold/ClosePairWheel.lean).

For n = 15 and a ≥ 32 the only violation of 17 is two nines. The
pair test forces separation 3 or 12. At separation 3 the cyclic
inequalities force at least three centers in a closed slot at
rank 6 or 12. At separation 12 use ranks 3 and 9 instead. In each
case trimming the two boundaries leaves a fully spaced center.
The six rows can now match both pieces of the long arc with the
two nines and one midpoint of the short arc with that center.
This gives 13 matches, a contradiction. [CloseDouble](SquareFold/CloseDouble.lean)
proves the exclusions. [ClosePairBins](SquareFold/ClosePairBins.lean)
charges omissions once on the union.

**Triples.** For n = 15 the three sums of minima, all pair tests,
the individual cap nine and the new pair cap 17 imply x+y+z ≤ 20
by linear arithmetic. For n = 16 a largest group of eight leaves
at most three in each other group. A violation of 17 with largest
group seven contains the lower bounds (7,4,6) or (7,6,4) in order.
If all groups are smaller they must each have six.
[CloseRanks](SquareFold/CloseRanks.lean) checks the necessary pair
and triple tests on all rank pairs. The surviving placements number
[10](SquareFold/CloseRank746.lean), [10](SquareFold/CloseRank764.lean)
and [45](SquareFold/CloseRank666.lean), respectively. Each contradicts
the cyclic inequalities. The covers use kernel reduction and the
contradictions use Lean arithmetic proofs. No solver assertion enters
the proof. [CloseTriple](SquareFold/CloseTriple.lean) transfers this
to arbitrary labels. If just three bins are live, every free center
has one of those three owners.

[TightGeometry](SquareFold/TightGeometry.lean) proves all six fields
of the interface from L127. The [independent replay](audit_close_wheel.py)
checked 3,521 violating triple configurations before applying the
matching tests. It used the actual sizes, yielding 101 cyclic
checks, as well as 15, four and two exclusions for the three pair
families. The root build and 2,571 axiom reports passed. Request 70
still requires the numerical replay and the plan-level connection.

## Plan transfer for the two pending replays

[TightPlans](SquareFold/TightPlans.lean) adds a candidate to the
existing maximum over walks, taking the better reading of the
13-match construction. If the maximum fails to score 25, both
readings have low tables. This is precisely the premise used by
the six bounds. The earlier plans retain their guarantees because
the new maximum still includes each one.

[NinetyCases](SquareFold/NinetyCases.lean) and
[TightCases](SquareFold/TightCases.lean) transfer the numerical
comparisons into payment by the same plan. The two pending test
results are explicit hypotheses of `tight_earned`. The list of
requests outside this implication is checked to be exactly indices
0 and 1, representing 61 and 64. Request 70 covers budgets 70–72,
and 90 covers 90–92. The root now contains the complete first arm
order for 70. The build and 2,586 reports passed. Existence of the
plan still uses choice. Computing one efficiently remains open.

## Arbitrarily many nested intervals

The two-interval inequalities leave many possible count vectors at
request 64. Here is a sufficient condition for any number of alternating
blocks of matches. It is a lemma for the same geometric construction.

**Trimming.** Let v₀,…,vₙ be the midpoints in order with the first one
repeated a period later. Let Xᵢ and Yᵢ count centers strictly before and
up to vᵢ, respectively. Extend both counts by adding the total number
of centers after one lap. In an interval from i to j keep only centers
strictly inside. At a full end also require distance at least four.
A strict end already gives distance at least two by parity. For the
left count use Xᵢ+1 at a full end and Yᵢ otherwise. For the right count
use Yⱼ−1 at a full end and Xⱼ otherwise. The right count minus the left
count is a lower bound on the number available. Indeed, a length-four
half-open interval contains at most one center. At j = n the periodic
Yₙ can include a lifted copy of a center at v₀. In this case every
center strictly beyond v₀ is at least four short of vₙ by cyclic
spacing, so subtracting one from the extended count is valid.
[NestedSpace](SquareFold/NestedSpace.lean) proves this including
overlapping trims. A known group of cleared centers in the interval
also gives its own lower bound.

**Recursion.** In a left step on [i,j], choose i < l ≤ r ≤ j.
Match k = j−r+1 centers between i and l to all the midpoints
from r through j, in opposite order. Recurse on [l,r] with the
roles of left and right exchanged. A right step instead uses the
midpoints i through l and the centers between r and j, with
i ≤ l ≤ r < j. Trim the outside of the center interval fully in
the initial step and its inside fully whenever the recursion is
nonempty. Every remaining end is strict. The resulting chain has
length k plus the length of the inner chain. To check a join,
it suffices to check the first inner pair against each new pair,
by transitivity. The outermost full trim guarantees the period
margin. Later steps use a strictly shorter arc, which already
has the margin between its endpoint midpoints. See
[NestedGlue](SquareFold/NestedGlue.lean),
[NestedWalls](SquareFold/NestedWalls.lean) and
[NestedRoute](SquareFold/NestedRoute.lean).

**All cuts.** Moving the origin to rank h subtracts Xₕ from
each prefix in the lifted interval [h,h+n]. The differences above
are invariant. A cleared group in slot a can be used throughout
any interval containing that slot or its translate a+n. Rotating
the group preserves its cardinality and clearance and puts it
between the two corresponding rotated ranks.
[NestedLap](SquareFold/NestedLap.lean) and
[NestedGrant](SquareFold/NestedGrant.lean) therefore exclude
every route of length top+1 under the low-table assumption.

The [independent check](audit_nested_slots.py) compared this rule
against direct legal chains in 24,034 cyclic orders, including 13,190
with coincidences. The lower bound was valid throughout and exact
in 17,392 cases. The full build and 2,610 axiom reports passed.
The numerical consequences at request 64 remain open.

## Difference proofs for request 64

Suppose the close-turn table has no chain of twelve matches. Such a
chain would give 23 contacts. Then each cleared X group in a single
bin obeys all applicable rows of this table.

| Minimum midpoints | Minimum centers | Group at most | Proof | Splits | Routes |
|---:|---:|---:|---|---:|---:|
| 15 | 27 | 6 | [15 and 27](SquareFold/Nested15A27.lean) | 15 | 54 |
| 14 | 28 | 6 | [14 and 28](SquareFold/Nested14A28.lean) | 105 | 434 |
| 14 | 29 | 5 | [14 and 29](SquareFold/Nested14A29.lean) | 477 | 1,722 |

**Reduction.** Given a violating group retain just one more center
than its asserted bound. Extend this subset to the required number
of centers, then choose any required number of midpoints. Both
clearance and the existence of a circular cut placing the group
after all the midpoints persist under deletion. Rotate the resulting
group into slot zero. Write n and a for the reduced sizes. If h is
the retained group size, Y₀+h ≤ X₁. Every interval containing slot
zero has at least h available centers even with two full trims.
[NestedBins](SquareFold/NestedBins.lean) proves this reduction and
adds the isolated omissions back to obtain the bound on an actual bin.

**Checking an exclusion.** Use variables for the first n open and
n closed prefixes. An edge (i,j,b) states that variable j exceeds
variable i by at most b−64. For each prefix use the interleaving
and one-interval inequalities from Wheel. Translate lifted indices
by adding a to a prefix on the second lap. The bound on slot zero
is another edge. Edges compose by adding the signed costs. A
negative loop is impossible. The complement of cost b−64 in the
opposite direction has cost 63−b, so two complementary branches
exhaust the integral cases.

A route instruction lists the cut and orientation followed by
triples giving the number taken, the width of the center interval
in midpoint ranks and a reference proving supply. Reference zero
uses the cleared group. Positive references from two onward use
earlier edges. Reference one supposes the complement of the edge
being proved. Construct the route inside out with the proved
recursion. Its twelve matches contradict the low table, discharging
the supposition if present. Both branches of every split must also
give contradictions. Thus these finite proofs cover every prefix
vector satisfying the hypotheses.

[NestedEdges](SquareFold/NestedEdges.lean) contains the inference
lemmas. [NestedReplay](SquareFold/NestedReplay.lean) builds proof
terms applying them. The kernel checks every term, including the
arithmetic side conditions. [The generator](make_nested_edges.py)
uses shortest paths and propagates available and forbidden routes
before splitting. Its search and pruning require no trust. Running
it in Lean/ reproduced all three files byte for byte.

[The separate audit](audit_nested_edges.py) replayed the 13,710
instructions using signed costs, checking all 7,563 blocks and
all assumption discharges. It rejected nine deliberately altered
traces. Lean also rejected a one-unit cost change in a test copy of
the first proof. The root build and 2,627 axiom reports passed,
including the next three segments of the replays for 70 and 90.
These bounds alone leave request 64 open.

## Closed counts at the opposite bins

Let S be the isolated Y sites in one bin. A double is represented
if either of its endpoints belongs to S. Its midpoint y cannot be a
center, since it would then be adjacent on the backbone to that
isolated site. Relative to any center, y is on the same side as
the endpoint in S. Thus the represented midpoints all have the
same open prefix after cutting at the owner of the bin, and they
are disjoint from the centers. Both properties survive rotation
to the first represented midpoint.

If more than j midpoints are represented, retain j+1 of them and
extend to the required number of midpoints. Thin the centers to
the required total independently. The largest retained representative
has rank at least j and the same open count as the first. It does
not coincide with a center. Therefore the **closed** count at rank
j is at most the open count at zero, even if the rank-j midpoint
is itself unrepresented. [NestedFlat](SquareFold/NestedFlat.lean)
proves this implication. In particular there is no premise that the
chosen representatives occupy consecutive ranks.

The four contradictions below use the interval proof rules with
no marked group. They bound the number of represented doubles
per bin under failure to make twelve matches.

| Minimum midpoints | Minimum centers | At most | Proof |
|---:|---:|---:|---|
| 13 | 29 | 5 | [13 and 29](SquareFold/NestedGap13A29.lean) |
| 13 | 30 | 4 | [13 and 30](SquareFold/NestedGap13A30.lean) |
| 14 | 28 | 4 | [14 and 28](SquareFold/NestedGap14A28.lean) |
| 16 | 27 | 3 | [16 and 27](SquareFold/NestedGap16A27.lean) |

Consequently |S| ≤ 2j+k where k counts all singleton Y units.
[NestedGaps](SquareFold/NestedGaps.lean) transfers all four rows.
The [audit](audit_nested_edges.py) checked an additional 34,751
instructions with 5,761 routes and 1,388 splits, rejecting twelve
more mutations. The full build and 2,636 reports passed. These are
necessary bounds under failure, still to be combined with the
other inventory tests.

## Sharing the budget across all bins

A local limit H on cleared centers per X bin gives a **single**
upper bound on the total number of isolated X sites above H in
their respective bins. Choose all labels with load greater than H.
The isolated sites they own consist of at most H centers per
label plus sites omitted from the centers. Count those omissions
only once. On Y, if at most j represented doubles occur in each
bin, take all bins above 2j. The doubles meeting their union are
contained in the union of their sets of represented doubles.
Hence their total population is at most 2j per label plus the
number of singleton units, again paid only once.
[SharedBins](SquareFold/SharedBins.lean) proves both inequalities
for arbitrary exclusions and empty-interval tests.

**Concentration with a shared budget.** Subtract one from each
positive part and from its limits. The sum of the excesses stays
unchanged. For the residual list write E for a lower bound on its
sum, C for the absolute cap, H for its normal limit and u for the
total excess allowed. To lower-bound the sum of pairwise minima,
it suffices to replace one list by a list whose sum of minima
against any fixed threshold t is no larger.

For 0 < H < C write u = v(C−H)+z with 0 ≤ z < C−H. If
B = (v+1)H+u ≤ E, take v copies of C, one copy of H+z, then
pack E−B under cap H. Otherwise use ordinary packing under C.

* For t ≤ H, truncate the original entries at H. At least E−u
  remains. The proposed list truncated at H is an ordinary packing
  of that amount under cap H. Apply the proved row inequality.
* For t ≥ H split every entry at H. Write D ≤ u for the actual
  total above H. The first layers contribute at least E−D.
  Pad the excess list with u−D ones. Ordinary packing of u under
  C−H has sum of minima at threshold t−H no larger than that of the
  padded list. Padding added at most u−D, which is covered by the
  first layers. This is exactly the comparison with the proposed list.

Apply the comparison to each list in turn, then restore one per
pair of parts. [SharedPack](SquareFold/SharedPack.lean) and
[SharedParts](SquareFold/SharedParts.lean) prove the resulting
lower bound and both feasibility tests on the number of parts.

The [independent audit](audit_shared_pack.py) checked 1,375,552
threshold comparisons on partitions through 15, including 59,787
strict improvements on ordinary packing. All 64,516 readings with
both arms present on 14 sites passed the ownership tests, including
660 with several Y bins above the limit. Build and 2,656 reports
passed, including Triangle10R19 and TightTurn3R14.

## Ten additional bounds for target 23

The following table gives lower thresholds on the number y of
opposite double midpoints and the number a of centers. An X bound
limits the free centers in one bin. A Y bound limits represented
doubles in one bin. Blank entries make no claim.

| y | a | X | Y |
|---|---|---|---|
|15|26|7| |
|15|27|4|3|
|15|28| |2|
|14|25| |5|
|14|26|9| |
|14|27|6|3|
|14|28| |3|
|14|29| |2|

For each occupied entry, assume one more than the indicated
quantity. Thin to the stated population sizes while retaining the
bin witnesses. In the X case these force the indicated number
plus one in the open slot. In the Y case the interval through
the final represented midpoint has no center, including at the
endpoint. The difference proof for this entry gives a nested route
of size twelve, contrary to the low-score hypothesis in the
reading. [SharedGeometry](SquareFold/SharedGeometry.lean) applies
these facts and the earlier bounds in decreasing order of strength.
The total X excess over the resulting X limit is at most the loss,
and the total Y excess over twice the Y limit is at most the
singleton count. In the fallback cases the previous absolute cap
already gives zero excess.

The ten new [generated proofs](make_nested_edges.py) include
666,016 instructions with 24,835 splits. A different weighting of
candidate splits changes only the proof search. Lean checked every
result. The [independent replay](audit_nested_edges.py) also passed
and detected 30 further corruptions. Root build and 2,673 axiom
reports passed, now including TightTurn3R15.

## Testing the shared bounds on one reading

[SharedPair](SquareFold/SharedPair.lean) chooses the actual numbers P
and Q of positive bins. Their product is bounded by half the
ordinary budget after the adjustment, less the minimum sum of
pairwise minima. The two bounds on their difference give the
remaining endpoints for Q. Test three estimates for the sum after
peeling. Use the absolute caps alone, both common excess budgets,
and finally the actual largest X bin together with the limit for
a pair of X bins. Each estimate applies to the same lists. Adding
back PQ gives a lower bound for the sum. Check it separately in
the ordinary, rounded and marked inequalities. None can fail.

[SharedAccept](SquareFold/SharedAccept.lean) applies this argument
first with a fast estimate, then with the charge at the actual
number g of fully marked Y doubles. The loss used on X is at most
the smaller of x−g and x−⌈(q−l)/2⌉. When W exceeds twice the number
of doubles, twice the absolute cap is a valid pair bound.
[SharedExtension](SquareFold/SharedExtension.lean) selects the
better reading for the twelve-match drawing. A score below W ≤ 23
forces the two excess constraints for the reading used by the
marked comparison. This proves the soundness of
[sharedCut](SquareFold/SharedScan.lean), without asserting that it
eliminates all cases.

An [independent test](audit_shared_scan.py) generated 14,216
partition pairs, calculating the three charges to be tight at the
actual sum. The Lean test never rejected a feasible example. Reducing
the common budget by one triggered 2,780 rejections. Root build and
2,677 axiom reports passed.

## Direct coverage at the two final boundaries

The interior scan for the larger requests used the sufficient
condition T²+88 < 2NL+4m, where T = 2W−1. This fails at both
61 and 64. In particular, an exploratory enumeration using just the
old endpoints need not include all unit counts. The flag calculation
also needs b < a. We now handle a = b and b ≥ W directly.

* [DirectSupply](SquareFold/DirectSupply.lean) takes the reading
  with the larger mark count q. The degree identities supply
  nonnegative long counts l,r with I = q−max(l,r). The marked
  and unmarked budgets, the length comparison and the existing
  charge estimates imply that this reading survives the returns
  test at E = N−q−r and F = L−q−l. This step uses neither flags
  nor a strict order between the two unit counts.
* At each unit pair with 12J ≤ 529, scan q through the proved
  surplus bound. Apply the earlier depth bound for an upper limit
  on each long count. For the actual I the upper bound on twice
  the credit is the smaller of 24q−3J−6I and
  48q−3J−12(m−M)−18I. If M < m−2q+I, intersect with
  16q−2J−4I. The half, linear and mixed lower estimates must all
  fit when applicable. [DirectExcludes](SquareFold/DirectExcludes.lean)
  proves that the remaining returns comparison excludes the
  actual reading whenever the direct test succeeds.
* [DirectBoundary](SquareFold/DirectBoundary.lean) checks the full
  ranges from half the population rounded up through the population,
  in both orientations. At 61 the kernel reductions are split by
  the unit pair and the number of marks. The 13 explicit cells
  have a separate exhaustive coverage proof. At 64 both population
  orders reduce directly. Only b < a and b < W can remain.
* Now T−2b is positive. The bound on J gives the original lower
  endpoint on a, and the incidence inequality gives the upper
  endpoint. [DirectInside](SquareFold/DirectInside.lean) and
  [DirectScore](SquareFold/DirectScore.lean) prove the reduction
  to this smaller interior independently of the old area condition.

The [boundary audit](audit_direct_boundary.py) enumerated integer
credits before eliminating the credit coordinate. Among 21 unit
pairs, eight were ties and 17 had nonpositive denominator, with
overlap. All 5,105 retained mark triples passed the underlying
Lean returns test without using the new scan's early exits.
Build and 2,704 axiom reports passed, including Triangle10R20
and TightTurn3R16. The interior tests at both targets remain open.

## Mixed partners against separated centers

This is the center specialization of [S83](../SWING.md).
[MixedList.guarantee](SquareFold/MixedList.lean) takes any nested
list of r opposite pairs on a selected board with s singleton
partners. If 4r−s ≥ 2W it gives a legal fold with at least W paid
contacts. In particular W = 23 permits two singleton partners at
r = 12, or six at r = 13.

**Geometry.** In increasing physical order use a center's own
position, and for a partner unit use the position immediately
after its first site. The partner always has a site one before
its reference position. It has a second site one after the
reference exactly for a double. The references have common parity.
Use separation four except that a singleton partner followed by
a center can use two. The two actual sites then have separation
three. [MixedMatch](SquareFold/MixedMatch.lean) checks both end
gaps and translates successive matches to the actual advances on
each arm. Its opening uses the span directly so that three steps
outside a singleton suffice.

**Induction.** Read inward on both arms. Use a bit to remember a
singleton already read in the current partner cluster. Reset at
an orientation change or a long partner advance. At a short
advance a second singleton is forbidden. In increasing order
a singleton must be last in a cluster, since a subsequent unit
is at reference distance at least four. Thus on this arm the bit
can be set only if the current partner is a singleton. In reverse
order a singleton cannot be entered with a short advance. This
proves the bit test locally in [MixedLetters](SquareFold/MixedLetters.lean).
The bit tracks the offers independently of how a decoding path
consumes its pending sites.

Each input pays four half contacts for a double, three for a
singleton. The [finite induction](SquareFold/MixedCheck.lean)
uses the earlier Directed geometric moves, with a new input set and
prices. The [certificate](SquareFold/MixedBank.lean) contains 49
nodes, 429 records, 256 transitions and 1,516 checked witnesses.
The [layout](SquareFold/MixedLayout.lean) realizes the surviving
record. The [history](SquareFold/MixedHistory.lean) restores every
physical length. Both end gaps exceed one, so the finishing balance
of at least −1 gives 4r−s ≤ twice the paid score plus one. This is
a single rounding for the whole list.

The [independent S83 replay](audit_mixed_match.py) closed a second
family with 84 noninitial states and checked 462 edges and 64
reference comparisons. The Lean checker rejected an invalid
destination, altered bit data and zeroed path codes. Regeneration
matched. Build and 2,736 axiom reports passed. The numerical proofs
now include Triangle10R21, TightTurn3R17 and Shared64L6 through
L9. [DirectSegment](SquareFold/DirectSegment.lean) proves the
mark-interval split for the interior. These results do not yet
supply the order argument forcing a sufficiently valuable list.

## Request 70 and the mixed search

Both inequalities for the order of the two populations at 70
are now kernel proofs. In [TightTurn3](SquareFold/TightTurn3.lean)
their conjunction gives the full test. Apply the unconditional
geometry of L129, then L130's payment, to obtain 25 contacts.
[SeventyFinish](SquareFold/SeventyFinish.lean) adds budgets
70–72. The earlier 288 entries and this one use the same plans.
The complement has indices 0, 1, 10, i.e. requests 61, 64, 90.
The root theorem `from_seventy` still assumes short-word coverage,
the remaining comparison, the plan properties and running time.

For the last two interiors, normalize a nonempty nested list by
subtracting the same multiple of the padded period n from both
coordinates of every pair. Choose the multiple by division of
the first left endpoint by n. Its right endpoint is less than
2n by the closing gap, so both coordinates of every pair are
in [0,2n). Hits, gaps, order, length and singleton count survive.
There are at most 4(2n)² possible letters including both flags.

For each length from 1 through 16 and each valid first letter,
append a compatible representative of the preceding length with
fewest singletons. At length zero use the empty list. Compatibility
with the first letter of the suffix suffices. Indeed, along
either arm two successive increments are each even and at least
two, so the combined increment meets even the largest gap.
Induct on length. For any feasible list there is a representative
with its first letter and no more singletons, since the induction
replacement for the suffix is still compatible and minimization
can only help. Thus the winner over all lengths maximizes
four times the length minus the singleton count. There are at
most 1 + 16·4(2n)² representatives. The [sweep](SquareFold/MixedSweep.lean)
filters the alphabet once and evaluates each length once. Induction
on the number of remaining lengths gives equality of the lists
in order and hence of the exact winner including ties.

Apply L138 to this winner and take the best of the two readings
and the previous close-turn option. A score below W rules out
*every* feasible list of length at most 16 and load at least 2W.
[MixedCases](SquareFold/MixedCases.lean) also connects the proved
boundary cases to a sound interior extension. The construction
of plans still uses choice. The bound on the number of lists is
only one ingredient of the separate machine proof.

[Independent check](audit_mixed_search.py) enumerated circular
subsets of physical marks and all possible seams on 102 words
through length 18. The maximum loads agreed with Lean in every
case, including 11 empty winners and 32 odd loads. Build and
2,788 axiom reports passed with the standard Lean axioms.

## Mixed routes with exact clearance

[MixedSites](SquareFold/MixedSites.lean) forms the reverse grouping
of the opposite arm. Write v for one past the first physical site
of a partner, and m for 2 on a singleton and 4 on a double.
References are separated by at least four, including the wrap.
Indeed two neighboring references at distance two would require
a second head on the tail of a double, or a singleton at a site
where the pairing recurrence forces a double. The first sites
give the parity and the gap across the padding. An isolated
center x satisfies x+4 ≤ v or v+m ≤ x, by excluding the two
neighbors of each actual partner site. The reference count is
the unit count, with as many singletons as twice that count
minus the number of sites.

Sort the centers and references and repeat each sorted row,
adding the period on each repetition. Begin the references one
period later. Write X(i) for the first center rank at coordinate
at least v(i)−2 and Y(i) for the first at least v(i)+m(i).
Parity makes ranks below X(i) exactly those at most v(i)−4.
Both rank sequences advance by the center count after a circuit.
By spacing, X(i) ≤ Y(i) ≤ X(i)+2, both counts are nondecreasing,
Y(i) ≤ X(i+1)+1 and Y(i) ≤ X(i+2). This accounts for the possible
overlap of two adjacent blocked ranges.

[MixedRoute](SquareFold/MixedRoute.lean) uses these two counts.
In a window [i,j] of width at most one period, choose i < l ≤ r ≤ j.
If j+1 = r+k and Y(i)+k ≤ X(l), take the k consecutive centers at
ranks Y(i) through Y(i)+k−1 against references j down through r.
Continue in [l,r] with the opposite orientation. Conversely, take
references i through l against k centers in reverse order starting
from the block at rank Y(r), requiring i ≤ l ≤ r < j, l+1 = i+k
and Y(r)+k ≤ X(j). At each join the next exposed reference may be
a singleton. Keep the bound on its coordinate **plus its own
margin** in the induction. This quantity increases with the
reference. The period identities give the closing gap even at a
window of exactly one period. The empty route ends the induction.

All partners of inner pairs lie strictly inside the two endpoints
of an outer pair, whose separation is less than one period.
Consequently their partner residues are distinct. With s retained
singleton references the load of k pairs is at least 4k−s.
This proves that a score below W rules out every route with
k ≤ 16 and 4k ≥ 2W+s. The implication suffices whichever routes
the numerical comparison chooses to try. It allows centers that
are blocked by skipped partners.

[Independent enumeration](audit_mixed_routes.py) tried all subsets
and seams on 6,000 small random periodic instances including
collisions and both types of partner. The route and exhaustive
maxima agreed on these instances. Completeness of this recurrence
is unnecessary for the proof. Build and 2,820 axiom reports passed.
The L139 odd-load subtotal above was corrected to 32 from the
recorded histogram.

## Request 90 and the last two middle entries

Both triangle computations in [Triangle10](SquareFold/Triangle10.lean)
passed. The larger right-side cells were separated to bound the
memory required in each kernel process. The test proves 32 paid
contacts at 90. Combine it with the close-turn computation for 70
and the previous tables using the same plans for every word.
[TightFinish](SquareFold/TightFinish.lean) proves
`verified_budgets` without any numerical hypotheses. There exist
plans whose answer decodes to a legal walk and reaches the rounded
69/200 optimum guarantee whenever the capacity budget is at most 31,
is 62 or 63, or is at least 67. This is a sufficient set of budgets.
The budget is the upper bound in [Capacity](SquareFold/Capacity.lean),
including its endpoint adjustment. In particular it need not equal
the optimum. Of 292 middle requests, 290 are discharged.
The root `from_tight` leaves requests 61 and 64 in the middle
proof. The plan construction still uses choice.

The [placement theorem](SquareFold/MixedPlace.lean) connects the
actual groups to the mixed cyclic comparisons. Cut one step before
the group's owner label. In this reading every reference precedes
every center of the group. For a singleton this follows by applying
the predecessor order to its sole site and using isolation to move
the reference one step forward. Let j be the last retained reference
before the next copy of the cut. Lift the group into this circuit.
Each center is strictly between references j and j+1. Isolation
and the padding give the two exact margins proved in L140, so
its rank is in [Y(j), X(j+1)). Reduce j by one circuit if necessary,
subtracting the center count from the assigned ranks. Their residues
are the original ranks and hence are distinct.

To bound the union of two groups by L, suppose it contains L+1
centers. Retain them and enough further centers to reach a fixed
count a > L. Keep a fixed number of partners, taking doubles first.
This minimizes the singleton charge. Rotate the two count sequences
to put the first occupied gap at index zero. A ceiling on two gap
sizes now bounds the union. Even if both groups land in the same
gap, the original ranks inject the union into that gap. Add the
single budget for omitted centers to get [the bound on actual
pairs of lengths](SquareFold/MixedBounds.lean). This argument
takes the numerical ceiling as a hypothesis. MixedRules and
MixedReplay prepare its kernel verification.

The [independent test](audit_mixed_place.py) used all 12-letter
words, both assignments of parity and both readings, and every
nonempty subset of partner references with centers present.
All 62,244 trials passed, including 504 in which groups coalesced.
Build and 2,868 axiom reports passed.

## Four mixed center bounds

Assume the score is below W ≤ 23. For a retained row of n
partners with at most six singletons, 13 pairs have load at
least 46. L140 rules out every route of this size. The following
are upper bounds on the number of free centers in the union
of any two chosen groups.

| Partners | Centers | Minimum doubles | Bound |
|---:|---:|---:|---:|
| 17 | 25 | 11 | 13 |
| 17 | 27 | 11 | 10 |
| 18 | 25 | 12 | 9 |
| 18 | 30 | 12 | 7 |

For a proposed bound L, a single gap with L+1 centers gives
one inequality. For two nonempty gaps rotate to put one at zero.
If the first has h centers with 1 ≤ h ≤ L, the second needs at
least L+1−h at some index j between 1 and n−1. The zero split
instead places L+1 in gap j by itself. This convention covers
overlapping blocked regions when the first gap is empty.
[MixedGrid](SquareFold/MixedGrid.lean) proves the exhaustive
split and [MixedLimits](SquareFold/MixedLimits.lean) applies the
four grids to the actual words using L141. All old pair limits
still apply. Take the minimum after adding the omissions once.

The [generator](make_mixed_edges.py) suggests implications of
difference inequalities. The fundamental comparison for taking
k centers between i and j is Y(i)+k ≤ X(j), including period
offsets. In particular, taking all 13 at once would leave a
reference interval of width n+1−13 for them. Its failure is a
valid initial edge. Longer implications use the same argument
at a missing step of a multi-block route. Every trace constructs
a proof term in Lean. A [separate signed replay](audit_mixed_edges.py)
reconstructed 710 proofs, 13,791 instructions and 1,683 routes,
and rejected 3,280 deliberate changes. Build and 2,892 reports
passed.

At 64 the 31-by-32 interior is complete in [Shared64L](SquareFold/Shared64L.lean).
[WithMixed.at64](SquareFold/MixedInterior.lean) reduces the other
orientation to the direct interior evaluation and
[Opposite](SquareFold/MixedExtension.lean), an explicit geometric
statement for at most two groups of isolated partner sites.
The exploratory scan on the earlier sample of 610 interior profiles
found no survivors with both improvements. This is a diagnostic
only.

## Partner groups in one circuit

For request 64, fix a direction and suppose the mixed drawing has not
paid 23. Select $a$ centers and $n$ partner references, retaining
doubles first. For a group owned by a center-side head $u$, mark each
retained reference within one step of a group site. Every site has a
reference, and either neighbor of a reference may be a site. Thus a
collection of groups with $r$ marked references contains at most
$2(r+b-n)$ sites, where $b$ is the original number of references.
[MixedRepresent](SquareFold/MixedRepresent.lean) proves the two-group
case on the union. This charges the $b-n$ discarded references only once.

Cut at the first owner and lift both rows into the following circuit.
The count of marked references is unchanged, since the row's width
is strictly less than one period. [MixedRead](SquareFold/MixedRead.lean)
locates every lifted reference among the next $n$ partner ranks. For each
representative within one step of an isolated site, comparisons with
center positions agree with those for that site. Indeed every center
is separated from the isolated site by at least two steps. Within one
owner gap the comparisons are constant. Distinct owners separate the
two marked sets in circular order. Thus each nonempty set lies in its
own closed interval of ranks, with no center even at the endpoints
([MixedOrder](SquareFold/MixedOrder.lean), [MixedSpan](SquareFold/MixedSpan.lean)).

On such an interval $[i,j]$, the first allowed left and right cut
ranks obey $X_j≤Y_i$, $Y_j≤X_i+2$, $X_j≤X_i+1$ and $Y_j≤Y_i+1$.
Only one center can occupy each outer margin, by spacing. If $j≥i+2$,
the inner margins are contained in the empty interval, giving
$Y_{j-1}≤X_{i+1}$. See [MixedFlat](SquareFold/MixedFlat.lean).
If the ranks in one or two such intervals exceed $z$, rotate the
first start to zero. Either one interval contains $z+1$ ranks, or
keep the first $e+1$ ranks of the first interval and $z-e$ of the
second, separated by $m$ unused ranks, where $0≤e<z$, $0≤m<n-z$.
[MixedWindows](SquareFold/MixedWindows.lean) makes the reduction exact.

The mixed route traces prove the following limits. In each row the
number of retained singletons is at most $4k-46$. A route of size
$k$ would therefore already pay 23.

| $b$ | minimum doubles | $a$ | $n$ | $k$ | groups | $z$ | site cap |
|---:|---:|---:|---:|---:|---:|---:|---:|
|20|10|27|20|14|1|8|16|
|18|12|28|18|13|2|8|16|
|17|14|28|16|12|2|6|14|

[MixedGroups](SquareFold/MixedGroups.lean) combines the bounds and
[MixedOpposite](SquareFold/MixedOpposite.lean) eliminates the last
geometric hypothesis of the mixed comparison at 64. Independent
`python3 audit_mixed_gaps.py` derives the expected cells from interval
lengths and replays 143 proofs with 39,792 instructions, 6,188 route
uses and 1,569 splits. All 681 tested corruptions were rejected.
The Lean build and 2,914 axiom reports passed, including the numerical
segments through R9. The remaining numerical segments are separate.

## Keeping the most relevant singletons

[MixedSelect](SquareFold/MixedSelect.lean) proves a sharper thinning
bound for target 22. Choose any set $G$ of partner sites. A double
reference can cover its two neighbors. A singleton covers only the
site immediately before it. Write $d$ for the number of double
references within one step of $G$ and $s$ for the corresponding
number of singleton references. Thus $|G|≤2d+s$, even if some
references were counted on the wrong side of a site.

Let $y$ denote the total number of doubles, $b$ the number of all
references and $M=b+y$ the total number of partner sites. Keep $n$
references, where $y≤n≤b$. Retain all doubles and the first
$\min(s,n-y)$ relevant singletons, then fill the remaining places
arbitrarily with other singletons. The number $r$ of relevant
references in this sample satisfies
$$
 |G|≤2r+\max(0,M-2n).
$$
Indeed, when $s≤n-y$ none of these references is lost. Otherwise
$s≤M-2y$ and $r≥d+n-y$. This explains why the numerical table
with $n=16$ can still charge two sites per retained reference
when $M=30$. Choosing after taking the union of two groups gives
the same bound on their combined size. The earlier interval proof
now takes a specified sample in [rank_bound](SquareFold/MixedGroups.lean).

[FinalTables](SquareFold/FinalTables.lean) imports nine center
tables and seven partner tables. Regenerate with
`python3 make_final_tables.py`. Across both targets 22 and 23,
`audit_mixed_edges.py` checked 1,995 proofs with 40,189 steps and
`audit_mixed_gaps.py` checked 372 with 113,149 steps. They rejected
9,333 and 1,764 altered traces respectively. The root build and
2,937 axiom reports passed, including the segment R10 at 64.

The initial screening for 61 used an additional conditional bound
at 26 centers and 14 doubles, and a strict inequality in the
saturation case. These still require geometric proofs, and the
screen is not exhaustive. It is independent of the running full
Lean comparisons at 61 and 64.

## Geometry for the final two requests

[FinalInterior](SquareFold/FinalInterior.lean) reduces the whole
middle theorem to two equalities of closed Boolean expressions.
They are the 30-by-30 interior at 22 and the 32-by-31 interior at 23.
No auxiliary assumption about physical groups remains. In particular
this route does not require the additional unpadded cycle argument of
the paper at 61. It uses the mixed nested matching on the padded
word together with the marked comparison. The two numerical proofs
are still running.

**Equality at the bound.** Suppose 30 sites give 14 doubles and two
singletons, and at least 25 centers are available. Keep the 14 double
references and 25 centers. In a failed drawing, two partner groups
together meet at most six double references, by the ordinary empty
interval grid. If they contain 14 sites, they must contain both ends
of each of six doubles. To see this without assuming an assignment,
add a missing end of any represented double. Spacing four prevents a
new reference from being represented. The cardinal inequality would
now allow at most 14 sites in a set of at least 15. This is
[FinalEquality](SquareFold/FinalEquality.lean).

Both ends of each represented double are isolated, so every center
is at least four steps from the reference, including across the cut
by padding. Inside an interval from first to last represented rank
the ordinary order proof already excludes centers. Consequently
the interval $[i,j]$ satisfies the stronger $Y_j≤X_i$.
[FinalMargins](SquareFold/FinalMargins.lean) preserves this inequality
on trimming. [FinalFirm](SquareFold/FinalFirm.lean) now gives a
combined limit of five ranks. This contradiction proves the site
limit 13 in [FinalSat](SquareFold/FinalSat.lean).

**Joint comparison.** With 26 centers, if any partner group contains
nine sites then at least four doubles are represented in it, since
$9>2·3+2$. The interval proof gives four consecutive ranks with no
centers. Start the partner reading at the first of these ranks.
[FinalJoint](SquareFold/FinalJoint.lean) bounds the sum of any two
distinct center slots by seven, and also bounds each individual
slot. The rotation changes the indices by a translation modulo 14.
[FinalOffset](SquareFold/FinalOffset.lean) recovers the original
bounds, and [FinalAlternative](SquareFold/FinalAlternative.lean)
applies them to the actual two groups, charging the lost centers
once. Hence either each partner group has size at most eight, or the
center pair limit improves to seven plus the common loss.

**Completing the transfer.** [FinalCenter](SquareFold/FinalCenter.lean)
also proves an individual center limit straight from a one-slot
test. [FinalX](SquareFold/FinalX.lean) and
[FinalY](SquareFold/FinalY.lean) supply the tables to the actual
lists in every applicable range. [FinalPair](SquareFold/FinalPair.lean)
uses their actual maxima and the respective pair bounds to compress
both tails. Keep the actual mark count and combine the two lower
bounds on price by taking their maximum. [FinalAccept](SquareFold/FinalAccept.lean)
applies the alternative above without changing the lists and
[FinalExtension](SquareFold/FinalExtension.lean) proves soundness.
All of this is separate from evaluating [FinalScan](SquareFold/FinalScan.lean).

The independent `python3 audit_final_grids.py` checked all 835 further
traces, 105,909 instructions, 16,581 routes and 4,233 case splits,
rejecting 3,614 corruptions. Generate with `make_final_grids.py`.
The root build and 2,973 axiom reports passed. The last reduction
`from_last` requires short coverage, the two numerical checks and an
efficient realization of the plans.

## First budgets for short words

[ShortBudget](SquareFold/ShortBudget.lean) proves a smaller set of
sufficient tests for the manuscript theorem. Write B for the budget
above OPT and T for the integer ceiling of 69B/200. At B at most 31,
the previous bounds through minority 14 apply. Larger minorities
already supply eleven contacts by sampling thirteen of each color.
For 32 to 60, let c be the first budget at which T is needed. Since
B is at most twice the smaller population plus two, both populations
have size at least floor((c-1)/2). Here is the entire reduction.

| T | c | sample per color |
|---:|---:|---:|
| 12 | 32 | 15 |
| 13 | 35 | 17 |
| 14 | 38 | 18 |
| 15 | 41 | 20 |
| 16 | 44 | 21 |
| 17 | 47 | 23 |
| 18 | 50 | 24 |
| 19 | 53 | 26 |
| 20 | 56 | 27 |
| 21 | 58 | 28 |

For each row it suffices to guarantee T contacts on the sample with
its actual gaps. Keep the manuscript search and compare it also with
the same interval search on balanced samples of 27 and 28, using
the larger realized score. The latter trials are defined even on
undersized inputs. The proof only uses them when the sample fits.

[ShortRegion](SquareFold/ShortRegion.lean) allows an absolute target
on all balanced circles. Minimize the binary order under rotation
and color exchange. Discard an incomplete suffix only if its
remaining counts are impossible or a symmetry gives a smaller
order on every completion. Either split the next rank or use a
guaranteed subsequence, possibly from a proved disjunction. For
each proposed subsequence merge the real gaps over deleted ranks.
A spacing tree must supply a legal plan at the required absolute
score, or prove impossibility by certifying that every gap is one.
A plan lifts back to the original ranks since the traversed
distances are unchanged. The interval maximizer dominates it and
the drawn score dominates the prediction.

[BudgetFinish](SquareFold/BudgetFinish.lean) gives one family of
plans with this short search, all the mixed inequalities, and the
full large guarantee. The proof of existence uses choice.
`Plans.direct_certified` still needs the ten certificates, the
middle proof and a machine bound for the same plans. No efficiency
claim follows from the existence lemma. The new middle segments
L9 at 61 and R11 at 64 also passed. The build and 2,993 axiom
reports passed using only the three standard axioms or subsets.

## Local verification by rows

This begins a route to the machine theorem. It separates the search
for a walk from the paper's many ways of *proving* that a good walk
exists. The intended restriction is a constant bound on the number
of horizontal pieces per row. A single piece may have arbitrary
length. This restriction and polynomial-time optimization under it
are still to be proved. The following local characterization works
without the restriction.

[RowSweep](SquareFold/RowSweep.lean) assigns each monomer at each
height one of three states, above, here at column x, or below.
Begin with all above, end with all below. For adjacent heights the
next below set is exactly the union of the current below and here
sets. Require those sets to be disjoint. Every index must appear
somewhere since otherwise it could never enter the below set.
Appearing puts it below forever after, so it appears exactly once.

Require distinct columns for indices present in the same row. For
a backbone pair, neither end may be below with the other still
above. At the row immediately above the lower endpoint this proves
the vertical difference is at most one. At the same height require
neighboring columns. On consecutive rows require identical columns.
These tests give injectivity and unit steps for the whole walk.
[RowTruth](SquareFold/RowTruth.lean) proves the converse for any
walk placed between the two sentinel rows.

[RowPrice](SquareFold/RowPrice.lean) sums over pairs of H indices
separated by at least two along the chain. Check for horizontal
adjacency in the current row or vertical adjacency into the next,
in both orientations. For each pair, the test is equivalent to a
unit grid edge and current height equal to the minimum of its two
heights. Summing over heights gives exactly the specification score.

Run `python3 audit_sweep.py` for a separate exhaustion of 266,305
raw cell sequences and 66,430 labeled placements, including
collisions, missing sites and inconsistent transitions. It also
compares 5,075 HP scores and exhibits a false acceptance on omitting
each of eight conditions. The build and 3,005 axiom reports passed.

## Twelve contacts from fifteen per parity

[Short15W12](SquareFold/Short15W12.lean) proves the first row of
the short budget table. The 295 proof groups use 69,933 individual
path witnesses. Rotation and exchange discard 146,716,500 orders.
Direct checks and projections handle the other 8,401,020. Each
spacing split must cover both possibilities. The kernel checked
the result in 672 seconds in this run.

[ShortFirst](SquareFold/ShortFirst.lean) gives the argument on
actual words. Budgets 32 to 34 force at least fifteen H sites
on each parity. Twelve contacts suffice since 69 times 34 is
at most 200 times 12. For smaller budgets the earlier candidate
is still among the alternatives. For budgets above 60 the run
has the identical middle and large choices as before.

Reproduce from this directory with the following commands.

~~~sh
c++ -std=c++17 -O3 paths.cpp -o ../.scratch/paths
python3 projected.py 15 --score 12 --packed --budget 6
python3 replay_projected.py 15 --score 12
LEAN_NUM_THREADS=1 lake build SquareFold.ShortFirst
~~~

The independent replay decoded the printed data and made 209,799
drawings with shortest, longer and uneven gap assignments. These
are diagnostic checks. The universal assertion comes from Lean.
The budget in the generator command limits the effort on a projected
subsequence. The generator may skip any proposed shortcut, at the
cost of checking smaller classes of orders. The build and 3,010
axiom reports passed.

## Polynomial row representation

[RowBox](SquareFold/RowBox.lean) defines a cut at integer y by
separating sites strictly below y from the others. A walk is thin
with parameter K if at every cut the later indices of the crossing
backbone edges lie in a set of size at most K. Translate the first
site to (n,n), where n is the word length. An index i has moved
at most i from the start in each coordinate. The walk fits between
sentinels 0 and 2n+1, with unchanged contacts and crossing bound.
All statements also handle the empty word.

[RowInk](SquareFold/RowInk.lean) uses one instruction for each run
of constant row status in input order. In a present run the x
coordinate changes by one at each step. Reversal would place two
distinct indices at the same point. Thus store a direction and
either x+n−i or x+i, a constant at most 3n. Every status change at
row y crosses the cut at y or y+1, so there are at most 2K changes.

[RowCode](SquareFold/RowCode.lean) and
[RowRepresent](SquareFold/RowRepresent.lean) pack a starting
index, three bits and a constant into one digit of base
8(n+1)(3n+1). Induct on the final index of the prefix represented,
adding a digit for the initial instruction and each allowed change.
The latest applicable digit wins. Thus the number of codes per row
is bounded by this base to the power 2K+1, polynomial for fixed K.

[RowRange](SquareFold/RowRange.lean) proves the exact polynomial
evaluation and two inclusions. Every legal thin walk has a path of
the same score in this graph. Every accepted path gives a legal
walk of the indicated score. The latter may have more crossings.
In particular, any best path dominates every thin walk. Producing
such a path efficiently and proving that suitable drawings have a
uniform crossing bound are still obligations.

Run `python3 audit_rowcode.py` for a separate reconstruction
of 175,558 rows on 9,306 walks through eight steps, including the
empty input. The build and 3,036 axiom reports passed, now also
including middle segments Final61L10 and Mixed64R12.

## Deterministic row optimization

[RowBellman](SquareFold/RowBellman.lean) gives the maximizing
recurrence. At step zero assign value one to allowed starts, zero
elsewhere. For a new code, consider each possible previous code.
An unreachable or incompatible predecessor offers zero. Otherwise
it offers its stored value plus the edge score. Keep the first
maximum, recording its predecessor. Induction gives an upper bound
on the reward of any valid path plus one. Conversely every positive
entry traces back to a valid path with that exact value. Maximize
once more over terminal codes. The offset keeps unreachable states
distinct from valid walks without any contacts.

[RowGraph](SquareFold/RowGraph.lean) instantiates these rules using
the two-row tests. Even a straight walk has no crossings and hence
provides a feasible path for every K. [RowAnswer](SquareFold/RowAnswer.lean)
reads off each index's unique height and corresponding column, then
encodes the resulting walk. It proves unconditional legality and
dominance over **every** walk with at most K crossings per cut.

The remaining requirements for `Sweep.Code.certified` are
`Enough K`, meaning that sufficiently good such drawings exist at
one uniform K, and the single-tape polynomial bound for the same
`answer K`. The intended algorithm stores a table of values for
each successive height. The recursive equations in Lean alone may
recompute subproblems. No running-time conclusion is drawn from
the equations. The expected degree is large for this auxiliary
proof algorithm.

`python3 audit_rowgraph.py` separately collects the rows of 1,218
rooted walks through seven letters and permits arbitrary
recombination under the transition tests. It compares the optimizer
and the score of the reconstructed walk with exhaustive enumeration
for each of the 255 binary words, including empty. All agreed.
The build and 3,052 axiom reports passed.

## Polynomial machine for a pair of rows

[RowMachine](SquareFold/RowMachine.lean) through
[RowWeight](SquareFold/RowWeight.lean) work in the proved CubicHP
stack machine library. A `Fast` proof is uniform over inputs at
fixed key. We will use a constant key to obtain a polynomial bound
on the binary single-tape specification. Integers in the intermediate
programs are unary counts.

For fixed K compute the width by multiplication and fixed powers.
To read the instruction for an index, examine up to 2K+1 digits,
using division and remainder on these polynomial counts. The first
applicable digit gives the row status, direction and offset, hence
the column by truncated subtraction and addition. All of these
operations have machine witnesses.

Check a vertex by looping over the indices and ordered pairs. Read
the required bits from one or both row codes as in L147. This gives
the start and finish conditions, validity, and transition tests.
For the gain, use the input tape to check the two H bits, the
increasing nonconsecutive indices and the local adjacency test.
Sum these indicators by two tables over input indices. The identity
with the mathematical gain is proved before using this as a
machine score. The build and 3,084 axiom reports passed. The
machine for the full dynamic program is still under construction.

## Thirteen contacts and the forward pass

[Short17W13](SquareFold/Short17W13.lean) uses 515 proof groups
and 115,879 path witnesses. The independent replay made 347,637
drawings. Symmetry removes 2,208,535,480 orders and the remaining
checks cover 125,070,740. To reproduce the calculation, compile
`paths.cpp` as for L148 and run the following from the Lean directory.

~~~sh
python3 projected.py 17 --score 13 --packed --budget 6
python3 replay_projected.py 17 --score 13
LEAN_NUM_THREADS=1 lake build SquareFold.ShortSecond
~~~

[ShortSecond](SquareFold/ShortSecond.lean) combines this result
with L148. Budget 35 forces both populations to be at least 17.
Thirteen contacts suffice through budget 37. Eight direct targets
remain, starting with fourteen contacts on eighteen per parity.

[RowArg](SquareFold/RowArg.lean) through
[RowForward](SquareFold/RowForward.lean) prove the machine
bound through arbitrary polynomially counted forward depths.
When scanning for the first maximum at step j, the stored best
index is at most j. The stack loop also checks one step at the
stop count. Supply a value table of width plus one, so even that
step has a valid read. The maximization still visits precisely the
original codes. Tabulate by making a bounded scan for each new
entry from a common previous table.

For n input letters, any transition earns at most n squared.
At depth h even the extra value is at most one plus h times n
squared. Each unary entry is therefore bounded, and the encoding
of the full table is bounded by its polynomial width times a
linear function of the entry bound, plus its header. The loop
theorem for the stack machine now applies to the whole sequence.
The build and 3,100 axiom reports passed.

## Single tape optimizer for bounded crossings

**Theorem.** For every fixed natural K, one deterministic
polynomial-time single-tape machine accepts every binary HP word
and outputs a decodable legal walk whose score is at least that
of every legal walk having at most K backbone crossings of each
horizontal cut. No bound on the output's own crossings is needed.

[RowBack](SquareFold/RowBack.lean) starts with the first maximizing
terminal code. For the j-th backward step recompute the forward
table ending just before the desired transition. Its first
maximizing predecessor gives the next backward code. Induction on
j shows that the path up to the remaining height coincides with
the corresponding portion of the original maximizing path.
The state is a single index bounded by the polynomial row count.
The iteration theorem applied to this procedure gives the code
for any requested height in polynomial time.

[RowPoint](SquareFold/RowPoint.lean) sums the heights of the
rows containing a specified monomer. Exactly one row contributes.
Query that row to obtain the column. [RowOutput](SquareFold/RowOutput.lean)
compares two successive positions to choose the horizontal or
vertical direction and its sign. Concatenating these triples
computes exactly the bits of the existing binary encoder, including
when the list of steps is empty. The constant-key stack compilation
gives the actual polynomial-time single-tape witness. Combining
with the row characterization proves `Sweep.Time.thin_optimizer`.
The output steps, legal-walk and contact specifications are those
of the full goal.

Run `python3 audit_rowoutput.py` to reconstruct and compare the
25,574 walks through nine steps including the empty walk. It
checked 646,740 direction bits. The build and 3,116 axiom reports
passed. The dependencies of the polynomial theorem and the optimizer
use only propext, Classical.choice and Quot.sound.

**Remaining logical condition.** By `Sweep.Time.of_thin` it
suffices to prove `Sweep.Code.Enough K` for a single K independent
of the input. In each range we must show that the desired 69/200
guarantee has a witness obeying the crossing bound. This involves
tracking the geometry of the actual moves used by the proofs.
A proof merely producing some legal walk of the required score
does not entail that bound. The previously stated time obligation
for the choice-based plan family can now be bypassed.

## Crossing bounds for fans and vertical stacks

[CutColumns](SquareFold/CutColumns.lean) counts crossings of the cut below
row y by columns. If every crossing edge lies in one of K columns,
its later endpoint belongs to those columns in rows y−1 and y.
Injectivity puts at most 2K word indices there, giving the row
optimizer's exceptional set. Taking a better of two folds preserves
any common bound, hence so does any finite sweep.

[CutFan](SquareFold/CutFan.lean) checks the two fan formulas on
successive integer times. For the turn the only possible vertical
columns are 0, 1, v+x and x. For the triple they are 0, 1, v and −1.
Reversing a step preserves its vertical column. Thus the entire
fan search has bound eight, independently of word length or P gaps.
The earlier fan score theorem and the polynomial machine at K = 8
give `Sweep.fan_machine`. It outputs legal binary walks on all words
and satisfies the rounded guarantee whenever the smaller parity
count is at most two. [audit_cutfan.py](audit_cutfan.py) independently
constructs the walks by runs of unit directions. It checked 1,053 paths
including reversed turns and lengths 1, 20 and 127. The largest
observed cut had two crossings.

[CutSpans](SquareFold/CutSpans.lean) works with crossing columns on
closed time intervals. Restriction of a padded loop uses consecutive
loop times even at the wrap because its end equals its start.
Reflection maps columns injectively. When stacking two lanes at
height h, cuts y ≤ h see only the bottom lane, since both endpoints
of every top step have height at least h. Cuts y > h see only the
translated top lane. Consequently the bound is a maximum, independent
of the number of successive layers.

## Timed guarantee through budget 37

[CutClose](SquareFold/CutClose.lean) bounds each cut of a closed
two-arm stack. Use the K columns for the left arm and the K reflected
columns for the right arm. A reversed crossing is in the same
column as its forward counterpart by unit adjacency. The upper arch
adds only x and x+1 at the last rung. The lower arch adds only 0 and 1.
The interval formulas agree at the joints, hence the full bound is
2K+4 columns or 4K+8 exceptional indices after restriction.

[CutMoves](SquareFold/CutMoves.lean) and
[CutRules](SquareFold/CutRules.lean) establish K = 1 on every
elementary arm. The excursion of width a at height k changes its
crossing column from 0 to −a only at the cut y = k+1. A bend uses
only −a. A hook is a stack of two excursions and a partner move
stacks a preliminary pair with a slide. Reversing the two roles,
changing the ray promises and assigning a score preserve these
bounds. This covers all eleven rule constructors, on the actual
stretched lengths.

[CutPlan](SquareFold/CutPlan.lean) checks the transfer from compressed
gaps and proves the bound for the compiled schedule by induction over
the script. Changes of price or output mask affect only the dependent
indices. Stacking preserves K, so every accepted rank plan gives a
walk with bound 12, even for arbitrarily many moves.
[CutShort](SquareFold/CutShort.lean) includes missing or rejected
plans, the two extra population tests and the fan branch. For any
verified threshold B, the row machine at 12 dominates that short
search. Apply the score comparison to an optimum fold and round up.
`Sweep.machine37` proves the complete polynomial binary guarantee
on budget ≤ 37. This includes every input with smaller parity count
≤ 17, and balanced populations of 18 per parity.

[audit_cutplan.py](audit_cutplan.py) constructs unit runs directly,
including asymmetric bends, excursions, hooks, vertical translations,
zero-depth caps and cut-and-wrap restrictions. In 400 seeded examples
it checked 922,472 full loop steps plus the corresponding restricted
walks, including empty and full restrictions. The peak observed
crossing count was two. These tests are separate from the Lean proof.

## Bounded crossings for standard replay

[CutPeak](SquareFold/CutPeak.lean) uses the height profile of the path
between the two current endpoints. It rises weakly to a maximum and
then falls weakly. Each half can cross a specified cut only once.
Indeed two strictly ordered crossing times on the rising half would
put the later starting site below an earlier ending site, contradicting
monotonicity between them. The falling half has the reverse argument.
Prepending a rising arm and appending the reverse of a rising arm
preserves this property, with the time of maximum shifted by the
first advance. This permits zero advances and does not assume any
minimum vertical displacement of the tile.

[CutCaps](SquareFold/CutCaps.lean) verifies this property on all three
inner caps. The ordinary opening and vertical elbow use columns 0
and 1. The sideways elbow can change height only at columns −⌊a/2⌋
and 1. Reflection and reversing time preserve the bound. Together
the opening and completion use at most four crossing columns, so
restriction to an input word gives bound eight, hence also twelve.
[CutSummit](SquareFold/CutSummit.lean) pairs the original scored
stack with this height property. The opening digit is chosen with
its original payment. `Slim w` is the subtype of legal folds with
`Thin f.pos 12`.

[CutClimb](SquareFold/CutClimb.lean) proves monotonicity for all the
arm shapes including turns, pivots, shares and their reflections.
[CutRoute](SquareFold/CutRoute.lean) carries the new premise at each
tile of a route. [CutUnsigned](SquareFold/CutUnsigned.lean) and
[CutSigned](SquareFold/CutSigned.lean) instantiate the same move
tables, including the two possibilities for height-two excursions
and all same-arm and cross bonuses. [CutHistory](SquareFold/CutHistory.lean)
then follows the decoder and the sequence of feeds. The stock of
unprocessed advances, potential loss and score are unchanged.
`Drawing.Layout.bound_up` gives the original comparison for a slim
witness. This downstream strengthening uses the existing numerical
certificates unchanged.

The independent unit-run test [audit_cutpeak.py](audit_cutpeak.py)
checked 6,912 drawings and 833,472 steps, including up to 31 consecutive
share moves, mirrored paths and all four pivot heights. Each path
was simple, had the asserted height profile and crossed each cut
at most twice.

## Full reduction to finite score checks

**Machine guarantee.** [CutFinish](SquareFold/CutFinish.lean)
proves `Sweep.timed37` for every word of budget at most 37, budgets
62 and 63, and all budgets at least 67. The single algorithm is a
deterministic polynomial-time binary tape machine at crossing parameter
12. Its output is legal on all inputs, including the empty input.
The theorem uses the ceiling of 69 times the true optimum divided by
200. The remaining budgets are 38 through 61 and 64 through 66.

**Geometry.** [CutDirected](SquareFold/CutDirected.lean) gives the
height-preserving directed decoder, including one-step advances.
[CutLayouts](SquareFold/CutLayouts.lean) implements the priority and
mixed histories by the same directed paths. [CutChoice](SquareFold/CutChoice.lean)
shows closure of the class of comparison walks under reversal.
An exceptional later index j of the forward walk corresponds to later
index n−j in the reverse walk. Index zero is never needed for a step
and can map to zero. This proves the bound without doubling the set.
Selecting the higher paid score of two slim walks preserves it.

**Payment comparisons.** [CutPaid](SquareFold/CutPaid.lean),
[CutLists](SquareFold/CutLists.lean) and [CutPrices](SquareFold/CutPrices.lean)
give the directed, mixed, priority, insertion and grouped comparisons
with slim witnesses. [CutBlocks](SquareFold/CutBlocks.lean) and
[CutSlots](SquareFold/CutSlots.lean) retain the block, weight and
interval bounds. [CutReturn](SquareFold/CutReturn.lean) repeats the
final-overlap calculation with the slim condition in the terminal
payment. [CutSites](SquareFold/CutSites.lean),
[CutRanks](SquareFold/CutRanks.lean) and
[CutExtensions](SquareFold/CutExtensions.lean) finish the alternative
site, rank, turn and mixed constructions. These lemmas reuse the
existing arithmetic and table theorems. A new witness is required
where an earlier existential statement discarded the shape of a walk.

**One comparator.** In [CutMax](SquareFold/CutMax.lean), fix a word and
request c. Among the walks with crossing bound 12 maximize the number
of contacts paid on the selected sites. This is well defined since
the straight line is feasible and the scores are integers bounded by
the word budget. For every comparison above the maximum dominates the
specific witness's payment, and hence its payment floored at two as
well. The unfloored comparisons for the directed and priority
winners also hold. [CutAll](SquareFold/CutAll.lean) uses the individual
monotonicity lemmas to give this same maximum all the properties in
`Plans.WithMixed`. No choice of maximizer is executed by the machine.
Its role is only to produce a comparison walk. The machine maximizes
against these walks using their full contact counts, which dominate
their selected payments.

**What remains.** `Sweep.certified_of_tables` takes exactly three
hypotheses, `Middle.Last61`, `Middle.Last64` and
`Circle.Short.Through 60`. The first two are closed Boolean tests.
The third follows from the short score certificates using
`Circle.Short.extend`. Alternatively `Sweep.certified_of_comparisons`
allows any slim short witnesses meeting the ratio. There is no
remaining geometric or time-complexity assumption on the existing
table route.

Independent test [audit_comparison.py](audit_comparison.py) verified
the index reversal and contact transport on all 9,306 rooted walks
of zero through nine sites. It checked 99,451 combinations of contact
patterns, crossing bounds and selected sets. The direct Lean axiom
audit includes the combined theorems.

The first 200 of 4,751 subtrees for 18 per parity at score 14 are
checked in [Part000](SquareFold/Short18W14Part000.lean).
Reproduce the full source in an empty scratch directory with
`projected.py 18 --budget 3 --packed --score 14` using the compiled
paths.cpp helper, then run [split_short.py](split_short.py) on
the resulting Short18W14.lean file and the desired destination.
The generator and splitter supply data. Each subtree is independently
reduced by the kernel, and the final theorem must join their exact
regions. The partial import has no claim of coverage.

## All budgets from 62

[Mixed64R](SquareFold/Mixed64R.lean) assembles the 31 by 32 comparison in
the orientation with 32 sites on the first arm. Each integer mark count
from 0 to 64 lies in a verified segment. At fixed count, the applicable
unit inventories are the 71 integer pairs satisfying the two size bounds,
strict order, lower count below 23, and both preliminary inequalities
\(12J\le529\) and \(v\le124\). The kernel checks each residual inequality
and the segment joins. The opposite orientation uses the shared excess
calculation already proved. Thus the mixed construction pays 23 on
selection 64 whenever it is available.

[CutSixtyFour](SquareFold/CutSixtyFour.lean) applies this to budgets
64, 65 and 66. Their ceiling target is 23 and the smallest budget
requiring it is 64. Restoring H labels cannot decrease the score.
The construction admits at most 12 backbone crossings at every row cut,
so the same polynomial machine competes on these inputs. Together with
the old ranges this proves `Sweep.timed37_62`.

The full build and 3,465 dependency reports passed. The separate
[audit](audit_last_cover.py) enumerates both counts from zero,
applying the undivided inequalities directly. It checks the integer
domain and mark partition, and recovers the special requests for all
840 budgets from 61 to 900. It does not check the geometric proof.
The separate spacing replay for the next short certificate succeeded
on 806,091 paths and 2,418,273 drawings. This is an independent check
while the kernel verifies that certificate in parts.

## Parallel arithmetic for short paths

The short certificates contain many separate path checks. The goal of
batching them is to retain kernel verification while reducing the cost per
path. [Lane](SquareFold/Lane.lean) works in base \(B=2^{128}\), with field
\(i\) of \(x\) equal to \(\lfloor x/B^i\rfloor\bmod B\). The residue
modulo \(B^{i+1}\) consists of the residue modulo \(B^i\) plus this
field times \(B^i\). Induction proves that ordinary addition, subtraction
and multiplication by a constant act independently on these fields
when all local results are in range. For subtraction we first prove
the inequalities of all lower residues and then of the two integers.
A right shift is used only behind a mask which kills incoming high bits.

[LaneView](SquareFold/LaneView.lean) expresses this for finite families
by requiring every higher field to vanish. The integer
\((B^n-1)/(B-1)\) supplies one in every live field. With \(T=2^{120}\)
the bit at position 120 of \(x+T-y\) detects \(x\ge y\) whenever
\(x<T\) and \(y\le T\). [LaneFlag](SquareFold/LaneFlag.lean) proves this
comparison and the corresponding Boolean operations for whole families.

[LaneSelect](SquareFold/LaneSelect.lean) extracts the first occupied rank
of a nonzero mask \(x<T\). Write \(x=2^{r+1}a+2^r\). The lower 120 bits
of \(T-x\) complement those of \(x-1\), so its bitwise intersection
with \(x\) is exactly \(2^r\). Subtracting this bit leaves a multiple
of \(2^{r+1}\), hence the next occupied rank is strictly larger.

The [independent test](audit_lanes.py) unpacked 24,848 fields and
included examples where omitting the carry or borrow hypothesis changes
a neighboring answer. The full build and 3,528 dependency reports passed.
These lemmas address arithmetic. A proof connecting the batch checks to
the existing interval certificates is still needed.

## Completion of the middle range

[Final61](SquareFold/Final61.lean) discharges the remaining interior
comparison for the tied population 30 by 30 at target 22. Its interval
proof covers integer mark counts 0 through 64. Each interval checks all
70 unit-count pairs allowed by the preliminary inequalities. Joining the
intervals gives the full interior statement. Since the two population
sizes agree, the same theorem applies to both orientations. This proves
`Middle.Last61`.

[CutSixtyOne](SquareFold/CutSixtyOne.lean) combines this calculation
with the earlier one at 64. All 292 requests now hold for the same
comparison plan. In particular every word of budget at least 61 has a
legal comparison walk with at most twelve backbone crossings per
horizontal cut. The polynomial optimizer dominates this walk, so it
achieves the target for every such word. Combining with the short
thresholds gives `Sweep.timed37_61`. For full certification the remaining
obligation in `Sweep.from_short` is precisely `Circle.Short.Through 60`.

The independent checks `audit_last_cover.py` and `audit_final_grids.py`
recovered the count domain and checked 835 proof blocks with 105,909
instructions in the supporting grids. The full build and 3,547
dependency reports passed.

## From batch bits to geometric paths

[LaneBatch](SquareFold/LaneBatch.lean) proves that every set answer bit
implies an accepted plan worth at least the target for every valid spacing
consistent with its masks. The hypotheses identify the color and unit
bits, the first rank and its copy one period later. The input width tests
also cover unused high bits. These restrictions prevent a proposed witness
from changing the computation for a neighbor.

Two sets of ranks describe the arms. The checker takes the first ranks
on the left in increasing order and a specified number on the right in
reverse. A missing left entry contributes zero, so a shorter path can be
checked alongside longer ones. Active entries must obey strict nesting
and have opposite colors. [LaneStep](SquareFold/LaneStep.lean) and
[LanePath](SquareFold/LanePath.lean) establish equivalence to separate
Boolean computations, with gain bounded by three per transition.
[LaneCircle](SquareFold/LaneCircle.lean) identifies the two copies of a
circle and proves the neighbor test even across its seam. An odd advance
has a guaranteed bonus only if it skips a rank or has a known long gap.
A switch on two unit gaps preserves both free rays.

[LaneRecover](SquareFold/LaneRecover.lean) recovers a path by induction,
choosing its link, slide, low rise or switch at each step. The true
certificate price dominates the numeric gain. The opening includes
the outer credit once. Any target at least two rules out the empty path.
Applying the existing path theorem finishes the geometric implication.

The full build and 3,608 dependency reports passed. Run
`python3 audit_lane_paths.py` in Lean to re-encode 4,096 individual paths,
check all of them in the kernel, and test 3,072 corrupted paths interleaved
with 1,024 controls plus three deliberate width violations. All expected
results passed. This tests path acceptance. Universal coverage of spacing
choices and of the input orders is a separate proof obligation.

## Universal spacing choices in batches

For a projected circle, a decision can inspect one gap and optionally
one more depending on the first answer. [LaneChoices](SquareFold/LaneChoices.lean)
stores three proposed paths, the short and long hypotheses of the first,
and a second pivot. It checks that each pivot is either empty or a single
bit of the circle and that at most one first hypothesis is nonempty.
Thus an empty first test really requires unconditional success.

Suppose the first path does not apply. Its nonempty hypothesis must be
false, so interchanging the short and long masks gives the true alternative.
A second pivot then splits that alternative according to whether its gap
is one. With no second pivot a single remaining path suffices. This proves
coverage of every spacing without counting or sampling the completions.
[LaneCover](SquareFold/LaneCover.lean) lifts the resulting path through
any increasing embedding into the actual order. The gaps are merged as
actual distances and color exchange is immaterial.

[LaneShift](SquareFold/LaneShift.lean) proves a shift by a different
amount in each field, enabling [LanePeriod](SquareFold/LanePeriod.lean)
to check different circle sizes together. The six stages implement shifts
by the successive binary digits, with enough space for every intermediate
value. The full build and 3,641 dependency reports passed.
[The audit](audit_lane_choices.py) checked 4,096 cases of lengths 28–36.
It refined some unconditional certificates to exercise both branch orders.
The kernel rejected all 3,276 deliberately corrupted cases and accepted
the 820 interleaved controls.

## Key intervals and reserved rank

[LaneKey](SquareFold/LaneKey.lean) represents a fixed suffix with
integer x and k free low ranks by the half-open interval from x·2^k
to (x+1)·2^k. Joining consecutive intervals from zero through the
exclusive endpoint 2^(2m) suffices by minimization over rotations
and exchange of colors.

[LaneTurn](SquareFold/LaneTurn.lean) shows that the least order has
a one at rank zero. Otherwise rotating that zero to the high end
halves its positive key. To eliminate an interval by rotation, replace
all unknown bits by ones, after color exchange if requested. Even the
rotated upper bound must be strictly below the interval.
[LaneBlock](SquareFold/LaneBlock.lean) proves this test and computes
the weight constraint after removing the initial one.

Write a,b for residual zeros and ones. For i ≤ a and j ≤ b the
remaining word contains i zeros followed by j ones, or b−j+1 ones
followed by a−i+1 zeros. Indeed, if fewer than j ones follow the ith
zero, at least b−j+1 precede it. Empty blocks require only the first
alternative. [LaneProject](SquareFold/LaneProject.lean) reinstates the
reserved one and the known suffix, proves the packed formulas for both
orders, and lifts the corresponding spacing proofs to the whole interval.

The [independent check](audit_lane_keys.py) enumerated every least
order for 1 ≤ m ≤ 8 directly from binary strings. It checked 279,512
rotation comparisons and 230,053 choices of blocks. The second alternative
was necessary in 95,328. The build and 3,672 dependency reports passed.
[lane_orders.cpp](lane_orders.cpp) proposes intervals and paths. It has
no authority to accept an interval or to fill a gap.

## Simultaneous interval verification

[Sheet.proves](SquareFold/LanePair.lean) turns one true Boolean
into a proof for all orders and all valid spacings within a stated
range. Its hypotheses include 2m ≤ 56. A row is accepted by a strict
rotated upper bound or by the projected suborders of the preceding
lemma. Every decision bit must be true.

[LaneWindow](SquareFold/LaneWindow.lean) derives the interval bounds,
including the upper limit on each suffix. Thus [LaneWeight](SquareFold/LaneWeight.lean)
may count a common 56 bits. In the projection case the second order
starts with p ones and q zeros. Checking p ≥ 2, q ≥ 1,
p+j+weight = m+1 and p+j+q+i = k+2 recovers the required parameters
a = q+i−1 and b = p+j−2, including the bounds on i and j.
[LaneRotate](SquareFold/LaneRotate.lean) masks each rotated value to
the actual period. All operations include field width checks or
proved bounds.

For endpoints a,b and packed start and stop columns X,Y, the
[chain condition](SquareFold/LaneChain.lean) is B·Y+a = B^n·b+X
in n fields of radix B. The low field gives the first start, the high
field the final stop, and every intervening field identifies two
successive endpoints. Induction now joins the intervals.

The build and 3,710 dependency reports passed. From Lean run
`python3 audit_lane_sheets.py` for complete kernel checks at (16,11)
and (17,12) with 15,889 proposed paths. The test also rejected 17
alterations including dropped intervals, duplicated intervals and
missing paths, and accepted both controls. A separate trial passed
on 2,048 consecutive intervals at (20,15).

## Compact interval tables

[LaneData](SquareFold/LaneData.lean) expands a column of shifted
integers, references to recent values and short runs. The sole output
of its elaborator is a natural literal. Its correctness is unnecessary
for soundness. [make_sheets.py](make_sheets.py) emits explicit statements
with fixed interval endpoints. Each theorem applies `Sheet.proves`
and reduces the test with `decide +kernel`.

For (20,15), [prefix2](SquareFold/Batch20W15Part002.lean) covers
[0,63124930560). This is a partial key interval. There are 196,608
rows and 582,279 paths. Part000 through Part002 built in about 31
seconds total after their imports. The full build and 3,715 dependency
reports passed. To reproduce, compile `lane_orders.cpp` with Clang C++17
and -O3, run it with arguments 20 15 into a TSV file, then run
`python3 make_sheets.py FILE 20 15 --limit 3` from Lean.

[replay_sheets.py](replay_sheets.py) independently decodes the
written files. It checks all paths and samples literal walks with three
spacing assignments every hundredth path. Run on Part000 and Part001
together then Part002 separately for 17,472 drawings. An initial
diagnostic gave the last rung one extra point. The corrected count
starts with the opening credit, adds a point per transition and
subtracts one if the final cap is unprotected. All checks passed.
The kernel counted the cap once throughout.

## Fourteen and fifteen contacts

[ShortThird](SquareFold/ShortThird.lean) uses the new unrestricted
balanced thresholds at 18 and 20 of each parity. Budget 38 forces
at least 18 of each parity. Fourteen contacts suffice through budget
40. Budget 41 forces 20 of each and fifteen suffice through 43.
Applying the same comparison algorithm gives `Sweep.timed43_61`,
including the machine bound. No new assumption on the word is needed.

The [last-order lemma](SquareFold/LaneLast.lean) permits the old
arbitrary spacing tree when the small projection test fails. The
reserved one and the required weight force all other unknown ranks
to have the same specified bit. Thus the ticket applies to the
whole order. The overlap lemma lets one search start inside the
last interval of another. Either the key is below the first upper
bound or it is at least the second lower bound.

The untrusted [proposal accelerator](lane_gate.h) computes prices on
the inside and on the complementary outside arc. A candidate pair
of gaps has a path with both gaps unit and separate paths with either
gap long. The printer constructs the three witnesses. A failure to
find a pair just continues the interval search. A false positive
cannot bypass the checker. The new search matched the scalar trials
on 5,000 randomized tests.

| Counts per parity | Target | Rows | Path leaves | Full spacing trees |
|---:|---:|---:|---:|---:|
| 18 | 14 | 112,871 | 406,507 | 676 |
| 20 | 15 | 260,013 | 809,124 | 11 |

The 18 table built in about 111 s. The first ten parts of the
older scalar proof remain archived through Part009. They are
independent of the new theorem. The unfinished scalar replay was
retired. The 20 table reuses the verified L165 prefix and overlaps
its last interval. The full build and 3,746 dependency reports
passed. The independent replay checked the written masks and made
three drawings for every exceptional path plus every hundredth
ordinary path. There were 24,981 drawings at 18 and 24,552 at 20
when separating Part000–001, Part002 and Tail000.

Reproduce from Lean after L165, with paths below under ../.scratch.

```sh
clang++ -std=c++17 -O3 -DUSE_LANE_GATE lane_orders.cpp -o ../.scratch/gate
clang++ -std=c++17 -O3 paths.cpp -o ../.scratch/path_scalar
../.scratch/gate 18 14 > ../.scratch/gate18.tsv
../.scratch/gate 20 15 > ../.scratch/gate20.tsv
python3 gate_sheets.py ../.scratch/gate18.tsv 18 14 ../.scratch/path_scalar --size 1024 --part-size 64
python3 gate_sheets.py ../.scratch/gate20.tsv 20 15 ../.scratch/path_scalar --prior 2 63124930560 --part-size 64
python3 replay_sheets.py SquareFold/Batch18W14Tail*.lean
python3 replay_sheets.py SquareFold/Batch20W15*.lean
```

## Sixteen contacts on balanced orders

[Batch21W16.covered](SquareFold/Batch21W16Tail028.lean) proves
the 16-contact guarantee for all balanced orders with 21 sites of
each parity. Of 954,065 rows, 99,717 are eliminated by rotation,
854,108 have certified suborders, and 240 have unrestricted trees.
The latter contain 1,183 path leaves, bringing the total to 3,604,586.
Independent replay checked every path and 111,654 literal drawings.

Budget at least 44 forces 21 sites of each parity. Since
69·46 ≤ 200·16, [ShortFourth](SquareFold/ShortFourth.lean)
extends the verified machine result to budget 46. The full build
and 3,778 dependency reports passed.

Use the L166 binaries with `gate 21 16` and the following commands.

```sh
python3 gate_sheets.py ../.scratch/gate21.tsv 21 16 ../.scratch/path_scalar --size 4096 --part-size 24
python3 replay_sheets.py SquareFold/Batch21W16Tail*.lean
```

## Seventeen contacts and shared subsequences

[ShortFifth](SquareFold/ShortFifth.lean) extends the timed theorem
through budget 49. Budget at least 47 forces 23 sites of each parity,
and 69·49 ≤ 200·17. The [balanced proof](SquareFold/Batch23W17Tail012.lean)
checks 1,155,132 rows including 104,449 rotations, 1,050,670 projections
and 13 last orders. Independent replay checked 4,913,850 paths and
147,717 physical drawings. The generator also tries other choices of
i,j with unchanged sum. Every choice has the same two-block proof.

```sh
clang++ -std=c++17 -O3 -DUSE_LANE_GATE -DEXTRA_SPLITS lane_orders.cpp -o ../.scratch/more
../.scratch/more 23 17 > ../.scratch/more23.tsv
python3 gate_sheets.py ../.scratch/more23.tsv 23 17 ../.scratch/path_scalar --size 4096 --part-size 24
python3 replay_sheets.py SquareFold/Batch23W17Tail*.lean
```

The next approach extends the same projections. Write F(j,r) for
the presence of j ones then r zeros in the residual block, and
G(l,i) for l zeros then i ones. Let a,b be its counts of zeros and
ones. [LaneOverlap](SquareFold/LaneOverlap.lean) proves that F and G
together force the following suborders whenever the middle length
is positive.

* If r+l>a, take j ones, r+l−a zeros, i ones.
* If i+j>b, take l zeros, i+j−b ones, r zeros.

For the first, at least r of the a zeros follow the chosen first
group of ones, and at least l precede the last group. At least
r+l−a must lie between. Exchange colors for the second.

Start with F(0,a). Under the hypothesis of failure to win, a path
certificate for either forced suborder rules out G(l,i). For l,i
positive the old block dichotomy now forces F(b+1−i,a+1−l).
This can be repeated until the excluded G is itself automatic.
[LaneReach](SquareFold/LaneReach.lean) proves the induction for
keys in a fixed interval. [LaneTriple](SquareFold/LaneTriple.lean)
uses a single projected mask per step and reinstates the reserved
one and known suffix. The [audit](audit_lane_overlap.py) checked
309,760 shared blocks and 18,943 forced implications on all 2,047
binary strings of length at most ten. The build and 3,812 dependency
reports passed. The batch version of this implication remains to
be connected.

## Checking implication chains

[Edge.proves](SquareFold/LaneRuns.lean) checks many implications
at once. Each boundary is either a plain key or the tuple of a key,
its number of low free ranks, and the two counts in F. The ordinary
start of an interval can use either F(0,a) or F(b,0).
[LaneMarks](SquareFold/LaneMarks.lean) masks out the count fields
when a chain starts or finishes. [LaneAlign](SquareFold/LaneAlign.lean)
checks the four integer chain equations. Thus an internal step
continues the same interval with exactly the suborder just deduced.
The two exterior boundaries must be plain. Rotation steps also
require plain endpoints. [LaneShape](SquareFold/LaneShape.lean)
validates all sums and determines which color is in excess. The
checker constructs the mask of the forced three-block order,
inserts the reserved one and suffix, and verifies the proposed paths
for all spacings.

The untrusted search in [lane_links.cpp](lane_links.cpp) stores
reachable conditions F(j,r). If one holds, then it also holds with
either argument decreased. The search explores the boundary of this
set and keeps predecessors. It writes one record per actual implication
in the chosen sequence. A failed search splits the interval or
requests an unrestricted ticket. Neither its exploration order nor
a claim of exhaustion is used by Lean.

The build and 3,833 dependency reports passed.
[The test](audit_lane_links.py) proved the complete (13,10) result
in the kernel, rejected all 25 mutations and accepted the control.
For (24,18), [total7](SquareFold/Batch24W18Tail007.lean) checks the
first 221,852 intervals. [Independent replay](replay_links.py)
checked 2,913,574 paths and 87,408 literal drawings. This is a partial
key range. To reproduce the first eight modules from Lean use

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Werror lane_links.cpp -o ../.scratch/links
../.scratch/links 24 18 22 > ../.scratch/links24.bin
python3 link_sheets.py ../.scratch/links24.bin 24 18 ../.scratch/path_scalar --size 4096 --part-size 32 --limit 8
python3 replay_links.py SquareFold/Batch24W18Tail00{0..7}.lean
```

## Resuming interval certificates

[total19](SquareFold/Batch24W18Tail019.lean) reaches key
19,485,931,077,632 exclusively. The 567,835 intervals consist of
540,889 chains and 26,946 rotation exclusions. Across both replay
batches there were 7,400,177 paths and 222,009 literal drawings.
The build and 3,845 dependency reports passed.

[link_sheets.py](link_sheets.py) accepts a log of completed modules
with `--resume` and can wait for a growing input using `--wait`.
Only resume on the same candidate stream. The next proof must still
compose with the previous module's endpoint in Lean. The log is
never imported into the proof. The prefix is reproducible with the
preceding commands using `--limit 20`.

## Eighteen contacts through budget 52

[The final interval](SquareFold/Batch24W18Tail121.lean) reaches
2^48. Its theorem `covered` proves `AtScore 24 18` without a
hypothesis about any table. There are 820,049 implication chains
(3,788,710 steps), 100,415 rotations and 1,630 single orders with
longer spacing trees. This totals 922,094 intervals. The generator
tried 241,999,887 projected orders. Only the successful certificates
are needed for checking.

Independent replay in four batches (000–007, 008–019, 020–041 and
042–121, stride 100) checked all 10,931,570 projected paths, all
10,090 spacing leaves and 358,224 literal drawings. The longest
chain used 31 steps. The build and 3,950 dependency reports passed.
To reproduce the data use the commands in Checking implication
chains with no module limit.

[ShortSixth](SquareFold/ShortSixth.lean) applies the ordinary
extension lemma. When the budget is at least 50, each parity
has at least 24 hydrophobic sites since the budget is at most
twice the smaller count plus two. Eighteen contacts pay through
52 since 69 × 52 = 3,588 ≤ 3,600. The new unconditional theorem
`Sweep.timed52_61` therefore leaves only budgets 53–60.

## Compact implication certificates

[LaneDense](SquareFold/LaneDense.lean) stores four natural numbers
per batch. A header holds the key suffix, free length, rotation,
counts, and two one-based pivot indices. Each of the other three
numbers holds one path per row. After removing the low padding
from the right arm, all left ranks precede all right ranks, and
their union fits in 56 consecutive positions. Store that union,
its origin, the split position, the padding length and the move
mask. Restore the arms by splitting the union, shifting both
pieces, and restoring the low padding.

This encoding contributes no new soundness obligation. The syntax
elaborator emits only natural literals. `Edge.proves` accepts
arbitrary proposed inputs and the kernel checks `Edge.test` after
expansion. The first three compiled private modules require about
8.1 MiB each, down from 45–46 MiB for similar batches in the
preceding table.

[The first eight modules](SquareFold/Batch26W19Tail007.lean)
prove the (26,19) range from zero to 88,762,881,146,880 exclusively.
The build and 3,958 dependency reports passed. Scalar replay checked
1,049,123 rows, 2,808,377 paths and 84,252 drawings. The intact chain
passed and all 25 mutations failed as intended. To reproduce this
prefix after compiling the same C++ helpers use

```sh
../.scratch/links 26 19 23 > ../.scratch/links26.bin
python3 link_sheets.py ../.scratch/links26.bin 26 19 ../.scratch/path_scalar --size 4096 --part-size 32 --compact --limit 8
python3 replay_links.py SquareFold/Batch26W19Tail00{0..7}.lean
python3 audit_lane_links.py --compact
```

## Second compact interval range

[total16](SquareFold/Batch26W19Tail016.lean) reaches
164,706,627,092,480 exclusively. This is a cumulative count of
489,037 intervals (476,557 chains and 12,480 rotations). Replay
of 008–016 added 3,314,929 paths and 99,450 literal drawings, for
6,123,306 paths and 183,702 drawings so far at (26,19). The
build and 3,967 dependency reports passed. Use `--limit 17`
to reproduce the printed prefix.

## Vector reconstruction and validation

[total28](SquareFold/Batch26W19Tail028.lean) reaches
307,213,239,320,576 exclusively. There are now 846,346 intervals.
Independent replay of 017–022 and 023–028 brings the (26,19)
total to 10,598,729 paths and 317,967 literal drawings. The build
and 3,979 dependency reports passed.

For the next size, `lane_links.cpp --quick` caches guesses by
projected word and length and prunes the block search. If the
heuristic misses a certificate, it must split the interval or
produce an explicit spacing tree. Every positive answer still
requires actual paths. [The new printer](lane_tracer.h) computes
interval maxima for the selected pivot assignments in parallel.
It recovers one witness by shrinking the child interval while
the required value remains available. A switch across two unit
gaps restores the clear state even on entry in the spent state.
The first version missed this case. A 42-site regression test
now exercises it.

The [differential test](audit_lane_tracer.cpp) matched 50,828,854
entries against the scalar program, including the regression and
10,000 randomized color and spacing patterns. It reconstructed
9,825 paths. Eight other paths required overlapping padding in
the presence of multiple long odd gaps. The printer explicitly
rejects overlap. Its use here marks at most one long odd gap.
The full (13,10) test passed with all 25 mutations rejected.
On the first 2^44 keys at (27,20) both searches found 19,693
chains and 15 rotations. The quick version reduced 3,836,391
calls to 2,558,093. Lean checked all 68,209 rows, and independent
replay at stride five checked 160,774 paths and 96,465 drawings.

```sh
clang++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all audit_lane_tracer.cpp -o ../.scratch/checkTracer
../.scratch/checkTracer
python3 audit_lane_links.py --compact --quick
clang++ -std=c++17 -O3 -Wall -Wextra -Werror lane_links.cpp -o ../.scratch/linkq
../.scratch/linkq --quick 27 20 24 > ../.scratch/links27.bin
```

## Nineteen contacts through budget 55

[The last module](SquareFold/Batch26W19Tail041.lean) proves
`AtScore 26 19` on the entire key interval [0,2^52). There
were 410,208,605 search queries. The proof checks 1,150,963 chains
(5,260,359 steps), 124,774 rotations and 14 individual orders,
1,275,751 intervals in total. All 15,004,717 projected paths
and all 110 leaves of the remaining spacing trees passed independent
replay. The 450,480 literal drawings comprise 450,150 from the
ordinary batches and 330 from individual orders. The last replay
batches were 029–032, 033–035, 036–039 and 040–041. To regenerate
all 42 modules omit the module limit in Compact implication certificates.

[ShortSeventh](SquareFold/ShortSeventh.lean) now pays through
budget 55. At 53 the smaller count is at least 26 since its
double plus two is at least 53. A score of 19 pays through 55
by 69 × 55 = 3,795 ≤ 3,800. The build and 4,000 dependency reports
passed. Only budgets 56 through 60 remain for the machine result.

[BinaryStatement](SquareFold/BinaryStatement.lean) gives a second
interface to the theorem. Under the hypothesis `Certified`, it
uses exactly the same finite-support deterministic machine and
time polynomial with identity encodings on Boolean tapes.
Decoding true as H and false as P is inverse to the input
encoding on every word. Converting the output bits back recovers
the same walk. Its code has length three times the number of
steps, including the empty and singleton cases. The optimum is
attained by a legal walk and bounds the score of every legal
walk. Plug that maximizer into the competitive guarantee and
round up using `target_iff`. This proves the explicit ceiling
in `Bits.Guarantee` once the final two tables have been checked.

[check_links.py](check_links.py) can run one build followed by
one independent replay at a time. It checks the joins at the
start and end of each replay group and cross-checks the counts
against the generation log. The proof itself depends only on
the Lean source. For (27,20) use the preceding quick search
followed by

```sh
python3 link_sheets.py ../.scratch/links27.bin 27 20 ../.scratch/path_scalar --size 4096 --part-size 32 --compact --max-nodes 128 > ../.scratch/links27gen.log
python3 check_links.py ../.scratch/links27gen.log 27 20 --count 10
```

The 128-node option allows several short proofs to share a
module while keeping the ordinary record limit. Each log line
beginning with `checked` gives the first and exclusive last
module indices. Resume the next group with `--first` set to
the latter index.

## Twenty contacts and restart tests

At (27,20), [total9](SquareFold/Batch27W20Tail009.lean)
reaches 115,085,057,982,464 exclusively. There are 260,537 chains,
1,019 rotations and 3,560,810 checked paths. Replay drew 106,827
walks. The build and 4,010 dependency reports passed.

[The restart test](audit_link_stream.py) exercises
`link_sheets.py --quick-depth`. When the path argument is the
executable, records come directly from the producer. To resume,
the log supplies the next integer key. A new producer starts there,
and the first record must agree with the saved boundary. All
twelve modules of the (13,10) test were identical after interruption
and resumption after the third module. The joined proof passed Lean.
Use `python3 audit_link_stream.py` from Lean.

At (28,21), the simple helper alone failed on the balanced order
`11111111110101010101010101011111111110000000000000000000`.
The residual pattern, in cyclic gap order, was
`00000000011111111111111111100000000030000000000000000003`.
Here 0 is even with unspecified length. The next step is an
absolute-target version of [Refinement](SquareFold/Refinement.lean)
with separate ray states and even-gap splits. This is a limitation
of the helper, with no conclusion about the optimum. The larger
generation run is saving the raw records compressed, independently
of that helper.

## Two rays at an absolute target

[LaneRich](SquareFold/LaneRich.lean) extends the original refinement
argument to an arbitrary contact target. The reserved first color
and the known weight imply that the free segment has just one
color. Its length identifies the whole list with `lastOrder`.
Thus the branch tree can be tested directly against that coloring.

An odd split asks whether the gap is one. An even split asks
whether it is two. Simple leaves use the verified path lemma. For
a two-ray leaf, all odd gaps have been classified. At an unsplit
even gap the trial lengths are two and four. A known two stays
two and a known larger even gap uses four. Long odd gaps use
three. The band lemma transfers both independent ray guards
and prices from the two trials to the actual lengths. Induction
down the branch tree supplies an accepted plan of the stated
score for every admissible spacing. The proposed plans come from
[rich_links.cpp](rich_links.cpp), whose search is outside the proof.

The two exceptional orders with (free length, suffix) equal to
(10,134130346) and (19,89478144) both pass. Each needs three
two-ray leaves under the chosen search. [The regression
test](audit_rich_links.py) proves both intervals in Lean, draws
three physical walks per leaf (138 total) and checks rejection
of a larger score, collapsed initial rung and wrong split type
in each tree. Run `python3 audit_rich_links.py` from Lean.

At (27,20), [total19](SquareFold/Batch27W20Tail019.lean) reaches
188,451,756,441,600 exclusively. The 510,288 intervals include
3,400 rotation exclusions. Replay checked 7,218,808 paths and
216,567 drawings. The build and 4,022 dependency reports passed.
The (28,21) raw stream is compressed independently of conversion
to allow later spacing refinements without repeating the search.

## An independent binary walk statement

[PublicStatement](SquareFold/PublicStatement.lean) states the
goal without a specialized HP encoding or a decoder in its statement.
An input is a list of Booleans with true marking H. Both the input
and output tape encodings are identity maps. A walk assigns integer
pairs to the indices, injectively, with Manhattan distance one
between consecutive indices. The contact count filters pairs of
indices by their two H bits, strict separation by at least two
positions, and Manhattan distance one. It counts each contact once.
There is no condition joining the endpoints. The comparison walk
is explicitly legal and attains the maximum over all legal walks.

[PublicWalk](SquareFold/PublicWalk.lean) proves the machine output
is precisely the concatenation of the coordinate difference codes
000 east, 001 west, 010 north and 011 south. Parsing three bits at
a time leaves the two in-plane axes because all reconstructed
coordinates have third coordinate zero. The difference of consecutive
prefix sums is the parsed step. Projection preserves these differences.
The starting coordinate of a nonempty answer is the origin. There
are three output bits per step, and no steps for a word of length
zero or one. The original polynomial and deterministic machine carry
over verbatim. The public conclusion `Public.Theorem` follows from
`Certified` by `Public.statement`.

The build and 4,033 dependency reports passed. At (28,21),
[total3](SquareFold/Batch28W21Tail003.lean) reaches
105,463,727,259,648 exclusively. Of 164,615 intervals, 129
used rotation, 164,484 used implications and two were the special
orders from L177. Replay verified 2,085,480 paths and 62,703 literal
drawings. The larger table uses a compressed raw stream. With the
same helper binaries as above and a fresh scratch directory, run
from Lean

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Werror rich_links.cpp -o ../.scratch/rich
set -o pipefail
../.scratch/linkq --quick 28 21 25 | gzip -1 > ../.scratch/stream28.gz
python3 link_sheets.py ../.scratch/stream28.gz 28 21 ../.scratch/path_scalar --compact --size 4096 --part-size 48 --max-nodes 192 --rich ../.scratch/rich > ../.scratch/links28gen.log
python3 check_links.py ../.scratch/links28gen.log 28 21 --count 4
```

The binary stream and its conversion are untrusted. A compressed
file may still be growing when the converter is given `--wait`.
The generator can read a log of completed parts using `--resume`.
At a restart after an interrupted search, the generator executable
can supply the missing records directly via `--quick-depth 25`
in place of the compressed file, with the previous module log.

## Faster independent contact counting

[The drawing checker](replay_books.py) now associates each
occupied H site with its unique cyclic index. Looking one unit
north and east enumerates every undirected square edge exactly
once. Keep a pair when its absolute index difference is strictly
between one and the period minus one. This is identical to the
earlier pairwise count, including exclusion of the closing edge.
[The differential test](audit_replay_speed.py) matched all 88,400
labeled configurations, including all subsets of the ladder cycles
of lengths four through sixteen. A second test compared the faster
rank decoder on 20,096 masks. The same sample of 101,641 paths and
3,051 drawings went from four to about two seconds. The switch
in replay starts at module 030 for (27,20) and 008 for (28,21).
Lean's verifier is unchanged.

The build and 4,047 dependency reports passed. Totals after
independent replay are cumulative.

| Sample | Exclusive endpoint | Intervals | Paths | Drawings |
|---|---:|---:|---:|---:|
| [27](SquareFold/Batch27W20Tail029.lean) | 235,170,263,203,840 | 765,332 | 10,931,983 | 327,963 |
| [28](SquareFold/Batch28W21Tail007.lean) | 184,318,253,072,384 | 314,529 | 4,197,983 | 126,081 |

## Public specification tests

Run `lake env lean -DautoImplicit=false -DwarningAsError=true AuditPublic.lean`
from this directory. The [14 kernel tests](AuditPublic.lean) exercise the
Boolean formulation directly. They include all four step codes, translation
of a walk, rejection of revisits and diagonals, free endpoints in contact,
empty and singleton inputs, and the rounding change between optima 57 and 58.
The examples have no role as assumptions in the proof.

The build and 4,061 dependency reports passed. Independent replay
has checked 20,988,260 paths and 629,796 drawings across these two ranges.

| Sample | Exclusive endpoint | Intervals | Paths | Drawings |
|---|---:|---:|---:|---:|
| [27](SquareFold/Batch27W20Tail039.lean) | 327,975,077,675,008 | 1,018,759 | 14,559,459 | 436,788 |
| [28](SquareFold/Batch28W21Tail011.lean) | 206,573,968,293,888 | 460,564 | 6,428,801 | 193,008 |

## Three exact key ranges

The larger calculation can be split at two nodes of the search tree.
Let X = 26 × 2^46 and Y = 55 × 2^46. Prove the same target on
[0,X), [X,Y) and [Y,2^56) in three namespaces. [Range.join](SquareFold/LaneKey.lean)
applied twice gives the entire range. Its proof takes a key k, splits
at k < X, and in the second case splits at k < Y. All incoming keys
must be valid and least in their orbit. The three modules can be
checked independently until the final join. This changes no search
rule. No statement about how much work is left follows from the
fraction of integer keys already covered.

[The segmentation test](audit_link_stream.py) repeats the same construction
for (13,10), choosing two existing module ends as cuts. Lean accepted
the reassembled proof, then rejected moving the first join one step
in either direction. The unchanged restart test also passed. The build
and 4,083 dependency reports passed at the first [ledger](PROGRESS.md)
entry. The ledger records subsequent cumulative counts and linked proofs.

To regenerate the three segments from Lean, replace the single (28,21)
generation command above with the following. Compile the three helpers
from this revision. This script uses a fresh scratch directory. Existing
committed modules must match exactly. The first segment has no suffix.

```bash
set -eo pipefail
clang++ -std=c++17 -O3 -Wall -Wextra -Werror lane_links.cpp -o ../.scratch/linkq
clang++ -std=c++17 -O3 -Wall -Wextra -Werror paths.cpp -o ../.scratch/path_scalar
clang++ -std=c++17 -O3 -Wall -Wextra -Werror rich_links.cpp -o ../.scratch/rich
generate_segment() {
  local tag="28$1" lo=$(($2 << 46)) hi=$(($3 << 46))
  local args=(--lower "$lo" --upper "$hi" --segment "$1")
  ../.scratch/linkq --quick 28 21 25 "$lo" "$hi" | gzip -1 > "../.scratch/stream$tag.gz"
  python3 link_sheets.py "../.scratch/stream$tag.gz" 28 21 ../.scratch/path_scalar \
    --compact --size 4096 --part-size 48 --max-nodes 192 --rich ../.scratch/rich \
    "${args[@]}" > "../.scratch/links${tag}gen.log"
  python3 check_links.py "../.scratch/links${tag}gen.log" 28 21 --count 4 \
    "${args[@]}" > "../.scratch/run$tag.log" 2>&1
}
generate_segment '' 0 26
generate_segment B 26 55
generate_segment C 55 1024
```

For a restart use the same bounds and segment suffix. A converter
using `--resume` reads its own segment log. The replay accepts
`--first` within that same segment. For a full rerun of the proof
without regenerating any data, build the committed source with Lake.

## From four ranges to decoded coordinates

[LastRanges](SquareFold/LastRanges.lean) proves the public theorem
under just the four interval statements listed in [the ledger](PROGRESS.md).
At budgets 56 and 57 there are at least 27 H sites of each parity and
20 contacts suffice, since 69 × 57 = 3,933 ≤ 4,000. At budgets
58–60 there are at least 28 per parity and 69 × 60 = 4,140 ≤ 4,200.
Joining the three ranges at X and Y delivers 21 contacts there. Each
comparison extends the previous budget interval via `Short.extend`.
The polynomial-time proof then combines the short and long guarantees
and transfers to the public tape model.

[PublicDecode](SquareFold/PublicDecode.lean) makes the output usable
directly. Parse a leading zero followed by the axis and sign bits, with
a negative step for a set sign bit. Reject an incomplete triple and
any triple with first bit one. Each unit difference has one of four
possible values, and encoding followed by this parser recovers it.
Summing the first i differences recovers site i by induction from the
origin. Thus two anchored legal walks with the same code coincide.
This also works on the empty input, with no indices to reconstruct.

The theorem `Public.actual` proves parse success and the contact guarantee
for exactly those recovered coordinates against every legal competitor.
`Public.decoded_guarantee` supplies the same polynomial-time algorithm
under the public theorem. [AuditPublic](AuditPublic.lean) now contains
20 tests, including incomplete and invalid triples and the recovery
of a corner walk from literal output bits. All passed, together with
the build and 4,116 dependency reports.

### Independent tests of mixed spacings

[The extra drawing test](audit_fixed_gaps.py) traverses every individual
spacing proof in the named modules. Start with the least gap allowed
by each branch. Lengthen exactly one gap by two wherever permitted,
including gaps already known to be long. Then separately lengthen
the first, third, fifth and subsequent odd-numbered adjustable gaps,
and likewise for the even-numbered ones. Short gaps fixed by a branch
stay fixed. The drawing routine reconstructs all vertices, checks
injectivity and unit steps, and recounts physical contacts.

```bash
python3 audit_fixed_gaps.py SquareFold/Batch27W20Tail*.lean
python3 audit_fixed_gaps.py SquareFold/Batch28W21Tail00{0,1,2,3}.lean SquareFold/Batch28W21CTail01{6,7}.lean
```

The first test was run after generation of all 228 modules, while the
kernel was checking the earlier groups. Across the 398 individual orders
and their 1,942 leaves, 101,941 single changes and 3,884 alternating
changes met the target. Two drawings scored exactly 20. On the first
eleven individual orders of (28,21), 4,271 single changes and 172
alternating changes also passed, of which 2,002 scored exactly 21.
The 110,268 additional drawings are outside the ledger totals.
They test the geometric interpretation. Only the kernel proofs can
supply universal statements for the unbounded spacing variables.

## Twenty contacts through budget 57

[The final module](SquareFold/Batch27W20Tail227.lean) covers all
18,014,398,509,481,984 keys by exact range joins. Its endpoint is
2^54. The search used 1,273,705,086 queries. The proof verifies
5,974,916 chains (28,938,035 steps), 578,828 rotation exclusions
and 398 individual orders. The 6,554,142 intervals collectively use
83,668,307 projected paths and 1,942 spacing leaves. Independent
replay covered them all and drew 2,515,911 physical walks, including
5,826 from the spacing leaves. The longest chain has 40 steps.
The extra mixed spacing tests are counted separately. The final
replay batch starts at 220 and stops just before 228.

[ShortEighth](SquareFold/ShortEighth.lean) applies the 20-contact
bound with no remaining hypothesis for either 56 or 57. Together
with the previous lower and upper bounds, the polynomial-time
approximation guarantee now holds whenever the computable budget
is at most 57 or at least 61. The only gap is 58 through 60. By
`Sweep.from_three`, the three ranges at (28,21) suffice. The build
and 4,608 dependency reports passed. New counts for these three
segments are in [the ledger](PROGRESS.md).

### Upper range of the final table

[The upper segment](SquareFold/Batch28W21CTail250.lean) certifies
[55 × 2^46, 2^56) at (28,21). It covers 9,752,803 chains,
1,958,116 rotation exclusions and 2,837 individual orders.
The longest chain has 32 steps. Independent replay has checked
129,980,422 projected paths and 17,609 spacing leaves, with
3,952,338 drawings. The 251 modules end with the replay group
248 through 250 inclusive.

Running `python3 audit_fixed_gaps.py SquareFold/Batch28W21CTail*.lean`
gave 959,651 single changes and 35,218 alternating changes. All
994,869 additional drawings met the target. This sample has a
minimum score of 22. The formal result for the range is 21.

### The named algorithm on Boolean words

[Algorithm](SquareFold/Algorithm.lean) names the precise function
`SquareFold.algorithm`. Convert true to H and false to P, apply the
deterministic row optimizer at crossing bound 12 and encode its chosen
walk in the four three-bit directions. The crossing bound means that
every horizontal line between two adjacent rows is crossed by at most
12 backbone steps. This restricts the family used to find a high score.
The optimum in the approximation guarantee ranges over **all** walks.

`algorithm_poly` uses the machine from [RowOutput](SquareFold/RowOutput.lean)
with both external tape encodings equal to the identity. The time bound
is on a deterministic single-tape machine. It makes no performance claim
about reducing the defining expression inside the Lean kernel.
`algorithm_of_short` uses the last short-budget statement to produce
a comparator in this class at every length. The chosen walk dominates
the comparator. Decoding back to coordinates yields the public guarantee
for the very same function whose time bound was proved.

### First range of the final table

[The initial segment](SquareFold/Batch28W21Tail296.lean) certifies
[0, 26 × 2^46) at (28,21). The 297 modules cover 11,132,981 chains,
197,598 rotation exclusions and 10 individual orders. The longest
chain has 43 steps. Independent replay checked 166,139,562 projected
paths and 84 spacing leaves, with 4,984,569 drawings. Two orders
used the refinement proof with six two-ray leaves between them.

The initial generator ran as a stream until it crossed the first
cut. The converter consumed exactly the range up to that cut. At
the end, the full groups of four modules were followed by one
last replay of 296 alone. The segment commands above set the limit
explicitly from the start.

Running `python3 audit_fixed_gaps.py SquareFold/Batch28W21Tail*.lean`
gave 4,154 single changes and 168 alternating changes. All 4,322
additional drawings paid at least 21 and 2,004 attained exactly 21.

## The unrestricted theorem

[The middle segment](SquareFold/Batch28W21BTail323.lean) certifies
[26 × 2^46, 55 × 2^46). Its 324 modules contain 12,812,899 chains
with a maximum length of 49, 753,035 rotation exclusions and 363
individual orders. Independent replay covered 183,304,343 projected
paths and 1,570 spacing leaves, with 5,503,968 drawings.
`python3 audit_fixed_gaps.py SquareFold/Batch28W21BTail*.lean`
added 85,554 single changes and 3,140 alternating changes. All passed.

[ShortNinth](SquareFold/ShortNinth.lean) joins the three ranges at
exactly the two required endpoints. Any least key for 28 sites of
each parity lies in [0, 2^56), so the joined proof gives 21 contacts
for every allowed spacing. If the budget is between 58 and 60, its
bound by twice the smaller population plus two implies at least 28
sites per parity. Selecting that many and restoring the unselected
sites gives 21 contacts, enough since 69 × 60 ≤ 200 × 21.
[ShortEighth](SquareFold/ShortEighth.lean) covers all lower budgets.
[CutSixtyOne](SquareFold/CutSixtyOne.lean) covers every higher budget.
This proves `Circle.Short.through60` and closes the hypotheses of
`Sweep.from_short`.

The last two calculations have the following final counts. The
[ledger](PROGRESS.md) includes the precise source files. Paths include
the individual spacing leaves. Additional stress tests are separate.

| Sites per parity | Modules | Intervals | Records | Paths | Drawings |
|---|---:|---:|---:|---:|---:|
| 27 | 228 | 6,554,142 | 29,517,261 | 83,670,249 | 2,515,911 |
| 28 | 872 | 36,610,642 | 167,909,270 | 479,443,590 | 14,440,875 |
| Total | 1,100 | 43,164,784 | 197,426,531 | 563,113,839 | 16,956,786 |

**Why this is an algorithm.** The manuscript's geometric constructions
supply comparison walks with at most 12 backbone crossings of any
horizontal cut. The [row optimization](SquareFold/RowAnswer.lean)
matches or beats every such walk. [RowOutput](SquareFold/RowOutput.lean)
proves a polynomial time bound for a single machine at this fixed
crossing limit. [Algorithm](SquareFold/Algorithm.lean) uses it directly
on bits. The output lengths are 3(n−1) for nonempty words and zero
for the empty word. No step of the algorithm queries the optimal score.
The upper bounds and the comparisons use unrestricted competitors.
The proof follows the paper's geometry and arithmetic, with this row
optimization replacing a direct implementation of the portfolio and
verified interval calculations replacing the external tables.

**What was checked.** The 11,939-job Lake build passed. The 5,134
reports in [Audit](Audit.lean) used only propositional extensionality,
classical choice and quotient soundness. [AuditPublic](AuditPublic.lean)
passed 20 kernel tests. [AuditTheorem](AuditTheorem.lean) independently
identifies neighbor differences with the four unit vectors, checks the
contact count and proves a supported deterministic machine with a
polynomial clock and the guarantee against every competitor. A separate
axiom allowlist in this audit covers the final results. The Lean files
suffice to recheck all proofs. The candidate generators, their temporary
binary streams, and the independent drawing checks are outside the
logical dependencies.

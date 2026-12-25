# Three quarters for every linear HP chain on the FCC lattice

**Stage 332 theorem.**

For every finite string over H and P, the algorithm below constructs
a self-avoiding nearest-neighbor walk on the face-centered cubic
lattice with at least \(3/4\) times the maximum possible number
of nonconsecutive H–H contacts. Its running time is polynomial in
the input length. It uses a bounded-H correction with a potentially
enormous cost. There is no claim of a practical numerical threshold
for avoiding that correction.

The [Lean theorem](Lean/HP3D/ThreeQuarters.lean) proves the
all-length approximation guarantee and polynomial running time.
Its [fixed-block algorithm](Lean/FIXED_BLOCKS.md) uses the same
geometric estimates with a different search. The algorithm below
describes the Python implementation.

The lattice is the even-sum sublattice of \(\mathbb Z^3\) with
the twelve vectors obtained by permuting \((\pm1,\pm1,0)\).
The [code](three_quarters.py) uses oblique integer coordinates.
Map \((x,y,z)\) to \((x+y,y+z,x+z)\). This is a bijection onto
the even-sum sublattice, and the steps \(\pm e_i\) and
\(e_i-e_j,\ i\ne j\), in [fold.py](fold.py) give the twelve
allowed steps.

## Algorithm

Let \(h\) count H's. For \(h\le1\) any straight walk suffices.
For \(h\ge2\) we use the following encoding. Each of the
\(h-1\) internal P lengths contributes one flag, its length
capped at two. The constructions
keep the **actual** lengths and both terminal tails. The flags
are used for counting and for choosing routes. For example, the
H gaps in HHPHPPPH give 0,1,2. Reading from either end, match
a 2 to an adjacent 0 by taking alternate edges on every maximal
alternating path of 0's and 2's, starting with the first edge.
The two orders use the same number of pairs. They may reserve
different positions. Both orders enter the sheet estimate.

1. Keep the previous fast candidate [fourth_run.fast](fourth_run.py).
   A sufficient score test is allowed to end the search early.
2. Try the dyadic competition below and retain the higher score.
   For fewer than 512 H's there are no scales to try.
3. Return this walk if the sufficient score test passes.
   Otherwise return [shells.exact](shells.py).

The sufficient score test is [halo.passes](halo.py) at \(3/4\).
It accepts a walk meeting \(3/4\) of the [HALO](HALO.md)
upper bound. It can also use the [RIDGE_SLOTS](RIDGE_SLOTS.md)
upper bound or the tests in [SHELLS](SHELLS.md). The latter
compare with the score of [SEVENTY](SEVENTY.md) through 153
H's and use upper bounds thereafter. Each acceptance therefore
implies \(4\,\mathrm{score}\ge3\,\mathrm{OPT}\). Only the HALO
test is needed to bound the running time of the exact branch.
In particular, a failure of the test tells us when to
use the exact algorithm without knowing any cutoff in advance.

## The competing constructions

For every \(s=2^j\) between 512 and \(h\), partition the H's
from the beginning into blocks of \(s\), keeping the complete
ones. Use the first \(s-2\) H's of each as a core. Let
\(K=\lceil\log_2 h\rceil\) and \(a=\lceil\log_2 K\rceil\).
The parameters used by [flag_cycles.piece](flag_cycles.py) are
\[
 w=\lfloor s/2^{\max(3,\lfloor a/2\rfloor)}\rfloor,\qquad
 t=\max(1,\min(\lfloor s/2^a\rfloor,\lfloor w/4\rfloor)).
\]
Skip the scale if \(w<2t+6\). For each core independently,
[core_band.block](core_band.py) keeps the highest actual score
among the return and sheet constructions of FOURTH_RUN, the
movable layers of BORROW, and the guarded lookahead and strip
constructions of CORE_BAND. The cited lemmas give walks with
free vertical ends. [SCALES](SCALES.md) joins these by translation,
using the unused H's and intervening P's on the vertical lines,
and extending over the ignored tail. All scored core contacts
survive. Compare the resulting full walks across scales. These
are polynomially many trials of polynomial-time constructions.

## The comparison that must hold on each core

For a core of \(m=s-2\) H's append a single flag 1 to the
\(m-1\) internal flags. This closes a period for bookkeeping.
The flag breaks both greedy scans without changing the internal
matching. The actual walk is unchanged.
By [FOURTH_RUN](FOURTH_RUN.md) and
[POOLED_PRICES](POOLED_PRICES.md) the normalized profile \(z\)
of this period comes from a unit nonnegative circulation on
a graph with 784 states and 2,621 arcs.

Write \(G,R,L,v\) for the numbers per H of positive flags,
positive group starts, long flags and matched longs. Let
\(x=L-v\). Use the signed upper price
\[
 U(z)=5-G/2-3(R+L)/4-(57L-69R-12G)/5876.
\]
This \(U\) denotes the upper bound throughout this note.
The scan average called \(U\) in GROUP_PRICES is a separate
statistic. Let \(P(z)\) be the depth-four sheet polynomial of
[WINDOW_SHEET](WINDOW_SHEET.md) and \(A_i(z)\) the 37 affine
estimates of [CORE_BAND](CORE_BAND.md). Define
\[
 D(z)=\max(P(z),A_1(z),\ldots,A_{37}(z))-3U(z)/4 .
\]
The key inequality is
\[
                        D(z)\ge 1/100000.                         \tag{1}
\]

### Why the inequality holds

Suppose \(D<1/100000\), so every affine offer is below
\(3U/4+1/100000\). All calculations concern the same circulation, so
tests may be applied in this order.

1. [CORE_BAND](CORE_BAND.md) implies that strict failure
   would require \(.1649629500<G<.6110338284\).
   By [SHARED_STARTS](SHARED_STARTS.md) we can exclude
   \(v\ge1/20\). By [VERTEX_PRICES](VERTEX_PRICES.md) we
   can exclude \(v\le1/200\).
2. Use the following gap intervals for the remaining match
   rates. Overlap at an endpoint is sufficient.

|Positive gaps per H|Proof|
|---|---|
|.164 to .187|[Common group count](GROUP_PRICES.md)|
|.187 to .335|[Short shift](SHORT_SHIFT.md)|
|.325 to .350|[Isolated runs](ISOLATED_PRICES.md)|
|.350 to .400|[Mean group loss](LOSS_PRICES.md)|
|.400 to .470|[Isolated runs](ISOLATED_PRICES.md)|
|.470 to .550|[Isolated runs](ISOLATED_PRICES.md)|
|.550 to .612|[Upper interval](UPPER_PRICES.md)|

For the logic behind the finite certificates, the nontrivial
step is to keep the two directions of a greedy matching
consistent. The graph records the actual short patterns in
the chain in both directions. [SIX_PAYMENTS](SIX_PAYMENTS.md)
bounds the sheet using 342 of its 346 products. The bound
becomes cubic in a short list of rates, with some coefficients
linear in the flow. [SCAN_CONE](SCAN_CONE.md) and
[RUN_CAPACITY](RUN_CAPACITY.md) express the changes of those
rates between scans using 67 explicit patterns with shared
constraints on how many runs of each length can be consumed.
One pattern redundant in the bare cone must be retained for
the run constraints.

For example, if neither scan has an unmatched long run of
length four, there is no supply for any change across
threshold four or five. Replacing the neutral pattern 0222
by two changes of opposite signs could spend this nonexistent
supply.

The [pair estimates](PATTERN_PAIRS.md) reduce the cost of
interactions to expressions linear in the frequencies of
those patterns, at fixed common counts. In the last difficult
interval the [individual prices](VARIABLE_PRICES.md) depend
on fourteen counts. One of the counts is the mean number
of starts of positive groups lost when the matched zeros
are added to the positive flags, per H. A matched zero can
merge two groups, so this rate is between zero and \(v\).
The two [final tables](LOSS_PRICES.md) split this range at
.015. They give a strict surplus over the same target on
each side. This is the last split required in (1).

Here is the algebra unifying the eight final tables.
In the notation of [GROUP_PRICES Section 2](GROUP_PRICES.md),
for each coordinate pair the two checks have the form
\[
\begin{aligned}
 D'-a\cdot Y+c\cdot\delta+\lambda\cdot E-\gamma\cdot J&\ge0,\\
 K_r-c\cdot r+\gamma\cdot J_r&\ge0\qquad(1\le r\le67).
\end{aligned}
\]
In the second line \(r\) denotes the pattern vector. The
first line holds on all circulations by checking it on arcs
after adding differences of vertex potentials. These telescope.
The second line uses only rational numbers. Add it with
weights \(\alpha_r\) from the run decomposition. Since
\(\delta=\sum_r\alpha_r r\), the \(c\)-terms cancel.
The remaining multiplier terms are nonpositive by
\(E\le0,\ \sum_r\alpha_r J_r\le J,\ \lambda,\gamma\ge0\).
Thus \(D'+\sum_r\alpha_r K_r\ge a\cdot Y\).
Multiply by the corresponding nonnegative coordinate product
and sum. The lower bound is now a cubic in the common counts.
Subtract explicit nonnegative products of three forms or one
form times a square, then check all remaining coefficients in
nonnegative coordinates. This proves the required bounds
also for irrational flows. Optimization is used to find
the tables, and only exact arithmetic is needed to check them.
Thus under the assumption of strict failure the sheet reaches
the target, a contradiction.

## From the core comparison to every length

To turn (1) into a bound on actual walks we need one scale
at which all the construction estimates apply simultaneously
apart from cores of negligible total size. We spell out how
[POOLED_PRICES Section 2](POOLED_PRICES.md) supplies them.

Since every core passes (1), take all dyadic exponents in the
middle third of the range up to \(K\). The number of exponents
tends to infinity. For each of the fixed finite family of
whole-chain masks used in the fold estimates, zero-pad to length
\(2^K\) and let \(p_j\) be the vector of its aligned block means
at size \(2^j\). Orthogonality of the dyadic differences gives
\[
          \sum_j\|p_{j-2a}-p_j\|_2^2\le2ah .
\]
Each squared difference between successive levels is counted
at most \(2a\) times. By Cauchy–Schwarz and \(2^K<2h\), the
mean normalized one-norm of these errors tends to zero.
This holds for the sum over all the masks as well. The omitted
final block, the cuts and the discarded scale conditions have
vanishing relative cost in this range. Indeed \(s/h\to0\),
\(w/s\to0,\ t/w\to0,\ 2^{j-2a}/t\to0\), and \(t\to\infty\)
uniformly. To see why cutting the word is legitimate here, apply
[CASCADE Section 4](CASCADE.md),
[CORE_RETURNS Section 2](CORE_RETURNS.md) and
[PRISM_ROWS Section 5](PRISM_ROWS.md). In particular a cut
may flip the assignment direction along an entire alternating
path. [RELEASE Section 3](RELEASE.md) replaces the factors
independent of the direction first. The two directions can
then be added on the same interval. Only their union needs
a discrepancy estimate, and it changes at boundedly many
positions per cut. The closing single affects only boundedly
many windows on the already cut core.

Choose a scale with vanishing combined error and discard cores
whose error density exceeds the square root of the total error
density. They account for \(o(h)\) H's. On the others the
largest of the actual constructed scores per H is bounded
below by \(3U/4+D-o(1)\) uniformly. This is the common good
core estimate of POOLED_PRICES and CORE_BAND. Uniformity
follows by taking a convergent subsequence of any putative
counterexamples. All the prices are bounded. Joining at
the chosen scale preserves the core contacts. The total
difference between adding the signed upper prices of the
cores and using the whole-word upper price is \(o(h)\),
since the flags and group counts change by \(O(1)\) per
cut and \(O(s)\) on the incomplete block. Thus unless an
earlier candidate passed, the best trial has score at least
\[
                    3U_{\rm tot}/4+h/100000-o(h).                \tag{2}
\]
Here \(U_{\rm tot}\) uses the actual integer totals of the
linear word with constant \(5h\). The cyclic group count
differs by at most one at a cut.

[HALO](HALO.md) at \(k=11\) gives
\(\mathrm{OPT}\le\mathrm{halo.upper}\le U_{\rm tot}+1\).
Indeed the denominator in its allowance is \(1469\), and
the maximum over the two choices of which count is larger
dominates the signed choice \(57L-69R-12G\) on totals.
The positive reserve in (2) absorbs the error and the additive
one for all sufficiently large \(h\). Therefore the sufficient
test can fail only for a bounded number of H's, uniformly
over all choices of P lengths.

By [SHELLS](SHELLS.md) an optimal physical walk can be
computed in \(f(h)+O(n)\) word operations for a computable
function \(f\), where \(n\) counts all letters. Very long
P gaps are cut using a threshold determined by the number of
retained letters. The exact solver enumerates placements of
bounded components and checks disjoint routes to their
boundaries, then reconnects with the prescribed lengths.
Consequently its worst-case cost on the fallback branch
is a constant plus a linear term. No numerical value of
the H threshold is needed to choose the branch. Empty words
and words with fewer than two H's have score zero.
This proves both the all-length guarantee and polynomial
running time.


## Reproducing the final step

Use Python 3 with assertions enabled in HP3D. The proof above
uses earlier lemmas, whose checks are described in the linked
notes. In particular [HALO](HALO.md) bounds the optimum,
[SHELLS](SHELLS.md) supplies the exact correction, and
[CORE_BAND](CORE_BAND.md) specifies the folding estimates.
The following commands check the new certificates for
.005 to .05 matches per H and the final solver. They require no
numerical optimizer or discovery logs.

```sh
set -e
python3 pattern_pairs.py
python3 pattern_pairs_checks.py
python3 group_prices.py
python3 group_prices_checks.py
python3 upper_prices.py
python3 upper_prices_checks.py
python3 isolated_prices.py
python3 isolated_prices_checks.py
python3 variable_prices.py
python3 variable_price_checks.py
python3 loss_prices.py
python3 loss_prices_checks.py
python3 three_quarters_checks.py
```

Here are the counts for the six parent intervals that use
pattern prices. They exclude the earlier results such as
SHORT_SHIFT and VERTEX_PRICES.

* Each parent interval uses 2,278 pair and 670 individual
  inequalities on the graph. The eight final cubics add
  three sets of 91+7 and five sets of 105+9. In all this
  gives 18,552 graph inequalities and 48,624,792 tests on
  quotient arcs.
* The second check reconstructs the expressions independently
  from the slot products, checks that both forms agree and uses
  20,534 physical arcs. It shares the certificate data and
  parsing code. Including 26 local checks in each of ten
  batches gives 386,285,608 physical arc tests.
* The 798 coordinate pairs in the final cubics require
  53,466 pattern comparisons. All 4,165 normalized cubic
  coefficients are positive, with minimum above .000003976.
  This coefficient is an arithmetic check on the remaining
  polynomial. The reserve used in (2) is the separate
  quantity 1/100000 already in the target.

The [solver checks](three_quarters_checks.py) also verify the
interval union, damage three distinct parts of the last
certificate in memory and require rejection by both paths.
They compare the complete algorithm against separately
enumerated exact optima for all 511 words through eight
letters. They also run the dyadic construction directly on
eleven test words with 512 to 1,034 H's. The
[physical audit](walk_checks.py) checks distinct sites,
backbone steps and nonconsecutive contacts in Cartesian FCC
coordinates. These are tests of the implementation. The
unbounded-length argument is the proof above.

## Audit notes

The final data incorporate corrections made during the search.
The mask alignment in the physical check uses the full window
span, including masks needing four successors. The affected
checks were replayed. The polynomial checks use the same
extension away from the count equalities as
[MIDDLE_GAP](MIDDLE_GAP.md). The exact pair check also rejected
a proposed identification of the two scan directions. Pricing
each pair separately changed 141 numerical minima in the first
interval. The pattern price tables use separate checks for
all pairs.
See [PATTERN_PAIRS](PATTERN_PAIRS.md) and the
[handoff history](STATUS.md) for details.

The rational certificate checks above support the original
computer-assisted proof. The [Lean verification](Lean/VERIFIED.md)
proves the theorem using proofs checked by the kernel, including
the finite calculations. It makes no claim of equivalence between
the fixed-block machine and the source code of the Python solver.

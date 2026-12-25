# Moving the sheet guarantee to a finite circulation

This part starts from the [full physical sheet bound](PAYMENTS.md).
The finite graph and numbering in [WINDOW_SHEET](../WINDOW_SHEET.md)
provide the intended interpretation. Lean does not import the Python
implementation or assume that two of its masks agree.

## Windows and orientation

The [history graph](HP3D/History.lean) already carries a unit circulation
for any putative bad limit. A forward test at position j of a seven-symbol
frame reads the label at j. A reversed test at position j reads the
reversed label at 6−j. The label reversal exchanges the two greedy scans
and exchanges left and right. This pointwise correspondence holds on
complete input windows by [WindowRate](HP3D/WindowRate.lean). To move
a test to its chosen position, translate its argument by j or 6−j in
the original word. A fixed translation preserves the limiting rate.
To discard the overrun, dominate the difference by the indicator of
being past the list shifted by six. The unshifted indicator vanishes
on every input position, so its limiting rate is zero.

[WindowExpr](HP3D/WindowExpr.lean) combines tests by Boolean operations
and one-site motion in either direction. Induction proves agreement on
a complete window when each operation stays within bounds. Backward
motion has a separate positive-index check because subtraction on
natural numbers saturates at zero.

## From row tests to numbered columns

* [Primary tests](HP3D/WindowBasic.lean) include the tests on the two
  possible owners of a loan. A missed long cannot be followed by a
  zero, since the greedy scan would take that edge. Its single-successor
  frequency therefore equals column 0 minus column 4, in either scan.
* The [isolated pair](HP3D/WindowIsolated.lean) proof distinguishes
  all three probes, including their priority. [Even runs](HP3D/WindowEven.lean)
  read from the end of the run. [Transfers](HP3D/WindowTransfers.lean)
  use positions 5, 4, 4 on the three rows, and position 5 on the
  shifted bypasses. A block of length one reads its one test directly,
  avoiding an unnecessary read before the start of the frame.
* The [side decision tree](HP3D/WindowDecision.lean) follows the source
  classification, target kind, predecessor and successor without any
  assumption about which inputs are possible. [WindowLateral](HP3D/WindowLateral.lean)
  assigns temporary indices 190–193 to the additional uses of columns
  5, 43, 7 and 27. Indices 194–197 distinguish the predecessor and
  successor readings of columns 1 and 17. For the latter the anchor
  compensates for the shift, so both read at position 3. Distinct names
  must still be reconciled with their columns on the compressed graph.

[WindowBook](HP3D/WindowBook.lean) proves the bounds on every entry in
the range 0–305 and the side product identity for every listed rule.
[WindowFixed](HP3D/WindowFixed.lean) identifies the fixed frequencies.
Each counts value is the average of its indicated Boolean expression
under the history circulation. Unused entries carry no mathematical
claim about the similarly numbered column in another table.

## Exact expansion and comparison with the integer table

[Poly.offer](HP3D/SheetPolynomial.lean) gives the unconditional inequality
on the full circulation. If w(i,k) is the frequency at entry k in
scan i and Q is the limiting best bridge score per H, it gives

    28 + 8 G + value(w,sheet) ≤ 8 Q.

The factor eight converts the two faces and the two scan parities
in the payment proof into integer coefficients. In detail, multiply
the physical bound by eight. Its neutral-mean term becomes twice
the sum of the two prices. Expand the first 116 terms in
[Polynomial](HP3D/Polynomial.lean) and
[FixedPolynomial](HP3D/FixedPolynomial.lean) by ring identities.
For the other terms, [ListedPolynomial](HP3D/ListedPolynomial.lean)
turns each sum over a finite set into a list with both orientations,
requiring equality of sets and no repetitions. The isolated pairs
and even runs give 18 and 26 terms, [the relays](HP3D/RelayPolynomial.lean)
give 6 and 48, and the side rules give 132. The kernel checks
the length, degree at most five, and 161 distinct mask numbers
after identifying the temporary names.

[ColumnPolynomial](HP3D/ColumnPolynomial.lean) renames each variable
by the intended column, sorts the variables in each term and then
sorts the signed rows. The permutation lemmas justify both sorts even
with repeated factors. The theorem `exact_table` checks equality to
[the reference](HP3D/SheetTable.lean) by kernel reduction. Reproduce
the independent export with
`PYTHONPATH=. python3 Lean/tools/make_sheet_table.py` from HP3D.
That script supplies data only. No conclusion depends on trusting it.

The theorem `projected` uses an explicit hypothesis that column
averages equal the raw history frequencies for every entry in use.
The multiset identity alone cannot imply this hypothesis. The next
task is to discharge it for the shifted, compressed graph.

## Covering the histories and moving columns

[HistoryCover](HP3D/HistoryCover.lean) checks the [six Boolean attributes](HP3D/PackedHistory.lean)
of each of seven symbols in 10,267 proposed rows. Inductively filter
the set of rows by each possible next symbol. The terminal bitmap must
be nonzero on every legal path. Therefore each path has at least one
matching row. No uniqueness assumption or count of all legal paths is
needed. The extra memory bit does not enter this step.

[PackedMask](HP3D/PackedMask.lean) evaluates a test on all rows with
bitwise operations. Reading a single bit commutes with this evaluation
by induction. To translate a test by d places, keep its first 7−d
input symbols and complete the rest deterministically by repeated
application of a function of the last retained symbol. Check on all
rows that this gives the original test. The proof only needs this
equality, so no assumption about a shortest sufficient substring or
the legality of the artificial completion enters the calculation.

Now take the **last** 7−d symbols of the current window and use the
same completion. These symbols are exactly the first 7−d symbols of
the window d steps ahead. [RightEdge](HP3D/RightEdge.lean) uses this
pointwise equality and shift invariance of the full-history rates.
[SlideCover](HP3D/SlideCover.lean) checks the proposed d separately
for every used name in each direction, including the temporary names.
Regenerate both candidate data files with
`PYTHONPATH=. python3 Lean/tools/make_history.py` from HP3D.

## The compressed circulation

[BitNetwork](HP3D/BitNetwork.lean) uses fixed switches. Each output
bit reads its current position or a position one stride above or
below it. The source of a bit depends only on the switches and the
output index. Composition gives a single common arc map for all
columns. The [candidate circuit](HP3D/ProjectionData.lean) uses 41
stages. It first copies inputs to their desired multiplicities in
sorted order, then permutes them. Its construction is immaterial to
the proof. Pulling back the all-ones mask checks that every selected
arc is in range. [ProjectionTests](HP3D/ProjectionTests.lean) checks
the same circuit on every requested column of the 1,872 arcs,
including repeated uses with different temporary indices. This
discharges the column-average hypothesis after lifting the memory.

For incidence, concatenate all prefixes with all suffixes. Filter
these 20,534 ends by every legal six-symbol word, as in the earlier
coverage test. Each of the ten bits of a vertex label must be
constant on each resulting set. This checks both kinds of ends
together. [ProjectionBalance](HP3D/ProjectionBalance.lean) thus shows
that the head of one selected arc is the tail of the next. No
uniqueness or minimality claim for the quotient is required.

[ProjectionCommon](HP3D/ProjectionCommon.lean) checks the shared
gap and run counts by bitwise evaluation. At each start the bit of
memory becomes one exactly when the preceding zero run was longer
than one. Otherwise it retains its value. The streak indicator is
the product of the incoming bit with the singleton indicator.
[LiftedGraph](HP3D/LiftedGraph.lean) proves incidence, unit-mass
circulation and the 346-term sheet estimate on this lifted graph.
[LiftedStats](HP3D/LiftedStats.lean) identifies all eleven affine
inputs on the same flow. Both memory choices are retained at this
stage. To regenerate the data run
`PYTHONPATH=. python3 Lean/tools/make_projection.py` from HP3D.

## Trimming the memory lift and the remaining theorem

Give the vertices removed as sources in successive rounds the ranks
0 through 5, and the remaining vertices rank 6. [TrimCheck](HP3D/TrimCheck.lean)
checks all 3,744 lifted arcs. For each arc, either the rank increases
strictly, or it is unchanged and encoding followed by decoding the
compact arc identifier recovers the original arc. To reproduce
the proposed ranks and indices use
`PYTHONPATH=. python3 Lean/tools/make_trim.py`.

The expected change of rank vanishes by balance. Each summand is
nonnegative, so every strict increase has zero weight. Consequently
on every positive-weight arc the decoder is a left inverse.
[CompactFlow](HP3D/CompactFlow.lean) pushes the weights onto 2,621
arc identifiers. Any function on the lifted graph has exactly the
same average after decoding on the compact graph. Balance follows by
pulling any potential on the 784 vertex identifiers back along the
vertex map. This proof needs only a forward transfer of circulations.

[Compact.realization](HP3D/CompactGoal.lean) gives every hypothetical
bad limit a unit circulation p with the same eleven inputs to the
affine offers and with the reference sheet score at most Q.
[Compact.conclude](HP3D/CompactGoal.lean) proves the requested theorem
given two statements for a common finite set of offer indices.

1. Each chosen offer has score at most Q on every bad limit.
2. On every compact circulation, if every chosen offer is strictly
   below the target then the reference sheet score meets the target.

Indeed Q is itself strictly below the target. Both statements together
exclude a bad limit, so the earlier reduction applies. This is a
conditional endpoint. Offers 33 and 34 have the first property.
The other required offers and the numerical comparison remain open.

## A positive remainder on the full graph

Write \(z_i\) for column \(i\). In either direction a start of a
run of missed longs cannot occur twice in succession.
[CompactHalves](HP3D/CompactHalves.lean) verifies this directly
on the compact graph. For column 29 and separately for column
315, mark every head of a counted arc. No counted arc starts at
a mark. Hence twice the indicator on an arc is at most one plus
the increase of the mark. Average and cancel the difference by
balance to obtain \(z_{29},z_{315}\le 1/2\).

Of the 34 negative terms of the signed sheet polynomial, 30
have degree four or five. Every one contains a positive cubic
term's three indices and at least one additional factor 29 or
315. For example, with common product \(M=z_{29}z_{33}z_{315}\),
one group contributes
\[
 M(18-4z_{315}z_{25}-8z_{29}z_{311}-8z_{315})\ \ge\ 8M .
\]
[CompactCredits](HP3D/CompactCredits.lean) proves the argument
for an arbitrary group. [CompactReduction](HP3D/CompactReduction.lean)
checks the full multiset by sorting, so no positive term is spent
twice and multiplicities within products are preserved. Fourteen
groups use 14 positive and 30 negative terms. The remaining 302
terms comprise 298 positives and four quadratic losses. Keeping the
unspent amount of each cubic produces a list of 312 positive terms
\(S\), with doubled coefficients.

The four losses in contact units are
\[
  \tfrac72(z_{24}z_{311}+z_{25}z_{310})+
      z_{28}z_{311}+z_{25}z_{314}.
\]
The first factors 24 and 28, as well as 310 and 314, are at most
\(x=z_1\). Columns 25 and 311 are at most \(\mu=z_2+z_4=G+v\).
[CompactDual](HP3D/CompactDual.lean) proves a general linear
certificate rule. Each arc's linear charge must dominate a
specified vertex potential increase. Balance then proves that the
linear charge is nonnegative. [CompactPrices](HP3D/CompactPrices.lean)
checks the six potentials. Thus [CompactSavings](HP3D/CompactSavings.lean)
gives, on every normalized compact circulation,
\[
       \operatorname{score}(z)\ \ge\ 7/2+G-9x\mu+S(z)/16 .
\]
This is a lower bound. It can lose strength compared with the full
polynomial, which is still available for either comparison.

Generate the candidate potentials with
`PYTHONPATH=. python3 Lean/tools/compact_prices.py` from HP3D.
`PYTHONPATH=. python3 Lean/tools/check_compact_credits.py`
independently compares the grouped rows with the original window
generator and checks both marks and all six potentials on every arc.

## Keeping the run correction

The last display charges the full \(9x\mu\) even when many misses
start runs. This can be wasteful. [CompactExact](HP3D/CompactExact.lean)
uses tight potentials to certify equality on every circulation.
[CompactRunLoss](HP3D/CompactRunLoss.lean) proves
\[
  z_{29}+z_{26}=z_{315}+z_{312}=x,\qquad
  z_{28}=x-z_{29}+z_{61},\quad z_{314}=x-z_{315}+z_{347}.
\]
Also \(z_{61},z_{347}\le v\). Since \(z_{28},z_{314}\le x\), both
summands of
\(J=(z_{29}-z_{61})+(z_{315}-z_{347})\)
are nonnegative. Substitution in the separate quadratic losses gives
\[
      \operatorname{score}(z)\ge 7/2+G-(9x-J)\mu+S(z)/16 .
\]
The same two scripts generate and independently replay the extended
tables. This stronger inequality still requires a comparison with the
target.

## An elementary high-match region

[CompactDomain](HP3D/CompactDomain.lean) and
[CompactMatch](HP3D/CompactMatch.lean) use five potentials to check
\[
 x+v\le G,\quad x+R\le G,\quad G+R\le1,\quad v\le2R,\quad G+v\le1.
\]
Take any circulation on which both strip offers 1 and 2 fall below
the target \(A\). The second implies \(x+v<.271\).
When \(v\ge.178\) it gives the more useful \(x\le.092\), by
\(x+R\le G\) and \(G+R\le1\). Also \(\mu=G+v\ge.356\).
Expanding the nonnegative product \((.092-x)(\mu-.356)\) gives
\[
 9x\mu\le9(.092\mu-.356(.092-x))\le 7/2+G-A .
\]
The last inequality is linear and follows from the two failed offers,
\(v\ge.178\) and \(2R\ge v\). The transverse estimate alone now pays
the target. Thus on the entire high-match interval the sheet and
two strip prices suffice. This implication uses the price formulas.
Proving that both prices come from physical strips remains separate.

From HP3D regenerate with
`PYTHONPATH=. python3 Lean/tools/compact_counts.py`
and run `PYTHONPATH=. python3 Lean/tools/check_compact_match.py`
for the independent exact replay. It checks all arcs against the
printed potential digits and enumerates the 20 vertices of the
relaxation in four variables. The smallest slack in the linear
comparison there is 775361/930000000.

## Ten products and a cutoff of 163 per thousand

[Ten.cutoff](HP3D/CompactTenGoal.lean) now handles \(v\ge .163\)
on every circulation from just offers 1, 2 and the sheet. As above
this is a numerical implication. It places no restrictions on how
either strip price is to be proved.

Write \(n=z_{29}, u=z_{61}, m=z_{315}, w=z_{347}\). We have
\(0\le u\le n\le x\) and \(0\le w\le m\le x\). Let
\[
 \mu=G+v,\qquad t=\mu-R,\qquad B=1-\mu,\qquad e=B-R.
\]
[Clearance](HP3D/CompactClearance.lean) proves on both scans that
\(z_{27}\ge t,\ z_{33}\ge e,\ z_{41}\ge B,\ z_{39}\ge u\).
For the second scan add 286 to the indices and use \(w\) for \(u\).

From the 312 savings take the [ten entries](HP3D/CompactTen.lean)
giving, summed over both directions, the contact credit
\[
 \tfrac94 (x-n)z'_{27}
      +(z_{33}m+z_{41}z'_{39})(n+\tfrac94u).
\]
The second term is at least \(\tfrac{13}4(e+B)uw\). Indeed the
first factor is nonnegative and is at least \((e+B)w\), so lower
the second factor to \(13u/4\) before lowering the first. Together
with the run discount this [saves](HP3D/CompactTenBound.lean)
at least
\[
 Q=\mu(n-u+m-w)+\tfrac94 t(2x-n-m)+Kuw,\quad
 K=\tfrac{13}2(2B-R)
\]
over the transverse price. These estimates even allow \(e<0\).

Suppose the two strip offers and the sheet all fail to reach \(A\).
Set \(d=9x\mu-(7/2+G-A)\). The transverse bound implies \(d>0\),
and the ten products imply \(d>Q\). But for \(v\ge .163\)
[three inequalities](HP3D/CompactThree.lean) give
\[
             d\le x\mu,\quad d\le \tfrac94xt,\quad d\le x^2 K.
\]
Each follows by taking a nonnegative linear combination of products
of at most three domain constraints, including the failed strip
prices. Thus \(x>0\). Multiply the three inequalities respectively
by \(x(n-u+m-w), x(2x-n-m), uw\). These multipliers are nonnegative
and sum to \(x^2+(x-u)(x-w)\ge x^2\). This gives \(d\le Q\),
a contradiction.

For independent verification run `PYTHONPATH=. python3 Lean/tools/check_compact_ten.py`
after the earlier graph checks. The script checks the eight potentials
and the ten products and solves for rational weights on the three
lists of products. It checks equality on the full simplex grid of the
corresponding degree. This suffices by triangular interpolation in
the basis of products of binomial polynomials. There are 13, 15 and
33 weights including the three strictly positive constant terms.

## The twenty-four product cutoff

[Cubic.cutoff](HP3D/CompactCubicGoal.lean) brings the high-match
boundary down to \(7/50=.14\). As in the ten-product bound it
needs only the two basic strip prices. This treats part of the
region of [MERGE_CUBIC](../MERGE_CUBIC.md) by a smaller polynomial.

From \(x+v<.271\) we have \(x\le.146\) even for \(v\ge1/8\).
[Reprice](HP3D/CompactReprice.lean) therefore charges the run factors
in the higher-order losses at \(73/500\). It proves a reusable
rule for any cap \(a/500\) checked on the same circulation.
After the subtraction all 312 products stay nonnegative at 73.
Use [these twenty-four](HP3D/CompactTwentyFour.lean) at scale 4000.

Keep \(\mu,t,B,e,n,m,u,w\) as in the previous calculation.
The forward and reverse scans together save at least
\[
 \mu(n-u+m-w) + F(n,u,m,w)+F(m,w,n,u)
\]
over the transverse price. The [one-direction calculation](HP3D/CompactScanBound.lean) uses
\[
 F(n,u,m,w)=\tfrac94(x-n)(t+Bw)+\tfrac12t(nm+uw)
       +(em+Bw)(3.06 n+u).
\]
Here are the three estimates for the forward direction.

* The first pair of products uses \(z'_{27}+z_{41}z'_{64}\).
  We have \(z'_{27}\ge t,\ z_{41}\ge B,\ z'_{64}+z'_{27}-t\ge w\).
  As \(0\le B\le1\), this pays at least \(t+Bw\).
* Use \(z_{32}\ge t\ge0,\ z_{42}\ge u,\ z'_{42}\ge w\)
  to get the second term.
* For the last term the first factor available is
  \(z_{33}m+z_{41}z'_{39}\ge em+Bw\); the actual factor is nonnegative.
  The second factor pays
  \[
    (7540n+4708z_{30}+5000z_{60}+9000u)/4000\ge3.06n+u
  \]
  by \(z_{30}+z_{60}+u\ge n\). Lower it first.

At fixed \(x,G,R,v\) the bound is affine separately in each
of \((n,u),(m,w)\). The triangle \(0\le u\le n\le x\) has
vertices \((0,0),(x,0),(x,x)\). For \(x>0\), interpolate with
weights \(x-n,n-u,u\) divided by \(x\).
[CompactCorners](HP3D/CompactCorners.lean) uses this twice and
symmetry to reduce the test to six cases. Four [cubic inequalities](HP3D/CompactFourPrices.lean)
cover the pairs of vertices \(22,13,23,33\) in the displayed order.
For \(11,12\) the credit is at least that of \(13\), using
\(Bx\le t,\ \tfrac94Bx\le\mu\). The first follows from \(R+x\le G\);
the second uses \(G\ge x+v,\ v\ge .14,\ x+v<.271\).
When \(x=0\) the test for \(13\) already rules out positive deficit.

Run `PYTHONPATH=. python3 Lean/tools/check_compact_cubic.py`
for a separate replay. All eight additional graph potential tests
passed on 2,621 arcs. Exact interpolation gives respectively
35, 33, 35 and 35 nonnegative weights, with strictly positive
constant terms. A floating-point selection of products for the
fourth inequality initially failed in Lean. The current support
also passes the independent rational test.

## Remaining graph comparison

[CompactResidual](HP3D/CompactResidual.lean) collects all necessary
conditions for a counterexample in `Compact.DomainLeft`. The earlier
split at offer 32 still applies. The additional price from the run
calculation applies in both branches. Combining it with offer 4,
\(F\le Y\) and \(F\le R-Y\) gives the common floor
\(G>.157417+.1493(x+v)\).
The upper band from offers 33, 36, 37 gives \(G+.46v<.612\).
In both branches we now have \(v<.14\) and \(x+v<.271\).
A proof of the one implication `Compact.Residual` suffices along
with the eight physical strip inequalities, by
`Detour.Library.after_cutoff`.

## Packed cubic certificates

The numerical identity for [MERGE_CUBIC (3)](../MERGE_CUBIC.md)
is now proved as [Eligible.bound](HP3D/CompactMergePrice.lean).
The remaining task for this step is to justify the hypotheses on the
two scans and show that the sheet pays the resulting cubic.

[WideTensor](HP3D/WideTensor.lean) extends the sign test for
[linear combinations](HP3D/WideLinear.lean). To check a cubic in
\(n\) nonnegative variables, write it as an integer weighted list
of products of three integer linear forms. Choose the base
\(b=2^{k+1}\). Pack the three coefficient vectors at strides
\(1,n,n^2\). For instance the first becomes
\(\sum_{i=0}^{n-1} a_i b^i\). The product has coefficient
\(a_i c_j d_l\) at position \(i+nj+n^2l\), by two applications
of the mixed radix multiplication lemma. This is an identity
of integers and works for signed entries.

Replace each triple by its six orderings. The real value is six
times the original. The ordered positions for the same monomial
now agree, including when two or three indices coincide.
The bound carried with a packed value dominates the absolute value
of every coefficient. Under multiplication multiply the bounds,
under addition add them, and under scaling use the absolute value.
Reject the certificate unless this bound is strictly below \(2^k\).
Adding the marker \(2^k\) in each position now puts every coefficient
between zero and \(b-1\) without a carry. Its high bit is set exactly
for an originally nonnegative coefficient. Thus a single bitwise
test proves the sign of every coefficient, and
[WidePolynomial](HP3D/WidePolynomial.lean) gives the real inequality.
[WideSymmetric](HP3D/WideSymmetric.lean) also allows subtraction
of nonnegative multiples of products of three forms already proved
nonnegative on the domain.

For this proof \(n=12,\ k=95\). Clear the denominators of the
[25 products and 240 deductions](HP3D/CompactMergeData.lean) by
806848250000000000000. [CompactMergeCheck](HP3D/CompactMergeCheck.lean)
passes the kernel test on 1,728 ordered positions.
[CompactMergeCoords](HP3D/CompactMergeCoords.lean) gives the
nonnegative change of variables in the note and
[CompactMergeForms](HP3D/CompactMergeForms.lean) proves all
46 integer linear forms represent the intended quantities. Dividing
out the positive scale proves the cubic lower price is nonnegative.

Regenerate with `python3 Lean/tools/compact_merge.py`
and run `PYTHONPATH=. python3 Lean/tools/check_compact_merge.py`
from HP3D. The separate replay reads the emitted terms, checks all nine
planes and weights against the original table, compares the cubic
on the homogeneous degree-three grid and computes all coefficients
by ordinary multiplication. The magnitude bound fits 83 bits and the
minimum normalized coefficient equals
4402684935298119/25214007812500000000.

## L165. One eighth matches

[Merge.cutoff](HP3D/CompactMergeGoal.lean) proves that every unit
circulation with at least one matched long per eight H's meets the
target by the sheet or by one of the first two offers. No other offer
hypothesis or band restriction is needed. The
[remaining hypothesis](HP3D/CompactMergeGoal.lean) now has the strict
inequality v < 1/8. The other hypotheses of `after_merge` are unchanged.

[Count bounds](HP3D/CompactMergeArc.lean) use two tables of twelve
potentials. Generate them with
`PYTHONPATH=. python3 Lean/tools/compact_merge_counts.py`. These prove
the signs needed from (2) of [MERGE_CUBIC](../MERGE_CUBIC.md)
including both signs of the run difference. The last three identities
are only used as lower bounds. The common J is the maximum of the
absolute run difference and u + w − v. It is at most either merger
loss. The surplus is symmetric too, so the scans can be ordered
after the [price comparison](HP3D/CompactMergeScan.lean).

[Product selection](HP3D/CompactMergeRows.lean) verifies multiset
equality after filtering the repriced sheet. It keeps the preceding
24 products and 19 more. The eight terms for position 40 extend
the clearance factor. Four each pay for endings and singles. Three
supply the tangent. In the [local bounds](HP3D/CompactMergeProducts.lean)
we lower the position 68 factor while the other factor is still
nonnegative. This allows the subsequent lower bound on that other
factor to be negative. The paired terms pay for μJ by retaining
the fraction μ of the merger loss after using the rest to pay for
the missing follow positions. Summing and applying the L164 cubic
eliminates the entire interval including equality.

`python3 merge_cubic_checks.py` independently recovered the original
rectangle, checked 266,942 physical window inequalities and tested
568 mixtures, including 70 with unequal run counts. The Lean proof
uses none of the replay outputs.

## L166. Lower bound for the three slot intervals

[Slot.band](HP3D/CompactSlotLower.lean) gives the whole lower
bound C in [SLOT_CUBIC (3)](../SLOT_CUBIC.md) whenever
1/10 ≤ v ≤ 1/8, l ≤ G ≤ b in the unit interval and the second
offer falls short. It makes no assumption on the sign of C. A positive
certificate for C is still needed in each interval.

* Generate the two tables with
  `PYTHONPATH=. python3 Lean/tools/compact_slot_counts.py`.
  [Slot.Data](HP3D/CompactSlotData.lean) includes five exact identities
  per orientation. Each follows from equality on all 2,621 arcs.
  The remaining 17 bounds per orientation use weak inequalities.
* [Retaining products](HP3D/CompactSlotRows.lean) checks a multiset
  equality against the reference sheet after filtering and proves
  that every omitted row has nonnegative coefficient. The
  [signed expansion](HP3D/CompactSlotBase.lean) retains 123 rows,
  including every negative one. Of these, four give the familiar
  run discount and 42 are the new slots. The remaining 77 give
  the two scan blocks and the squares. Intermediate products in
  the longer derivation that are eventually discarded are omitted
  directly from the filter.
* [Slot.common](HP3D/CompactSlotTangent.lean) applies the tangent
  to the two empty-position factors only after the bracket has
  been reduced to its nonnegative lower bound. The
  [three paired payments](HP3D/CompactSlotPay.lean) use the
  partitions 124–125, 126–127, 128–129, which total x−n, u, n−u.
  The [run prices](HP3D/CompactSlotPrices.lean) keep the actual
  mass G+v in F and H, giving the coefficient
  K = 7/2 − (513/2000)(1+b+1/8). The final estimate uses the
  [two orientations](HP3D/CompactSlotScan.lean) and the earlier
  square tangent.

Run `python3 slot_cubic_checks.py` to replay the independent physical
verification. This also checks the numerical certificates in Python,
which is useful for comparison but contributes no facts to Lean.

## L167. Removing the offer-32 exception above 1/20

Suppose the earlier estimates force a profile into
[Region](HP3D/LowMatch.lean) with offer 32 meeting the target and
1/20 ≤ v ≤ 1/8. Now x < .052 so the 24-product bound of L163
applies. Write n and m for the numbers of unmatched runs per H.
The old interpolation has a difficult corner with n = 0 and m = x.
It cannot occur, since n ≤ 2m and m ≤ 2n by L165. To pass from
these inequalities to a bound throughout both triangles, set

    P = 3x² − 4x(n+m) + 6nm.
    3P = (3x − 2(n+m))² + 2(2n−m)(2m−n) ≥ 0.

Subtract (17/25)P from the guaranteed gain. This is safe on physical
counts, and preserves affine dependence on each triangle separately.
At (n,m) = (0,x) the new expression has increased by (17/25)x².
The other corners can absorb the expense.

[Adjusted.cover](HP3D/CompactAdjusted.lean) interpolates the modified
expression. The [six certificates](HP3D/CompactAdjustedPrices.lean)
use x, 2R−v, G−R−x, v−1/20, the new base surplus from the replacement
price, 1/8−v and the surplus of offer 32 over target. Their products
of degree at most three give positive margins. Run
`PYTHONPATH=. python3 Lean/tools/check_adjusted.py` for an independent
rational reconstruction on the 35-point simplex. The six supports
use 14, 13, 34, 34, 34 and 34 products and all constants exceed .0001.

[Adjusted.high](HP3D/CompactAdjustedGoal.lean) concludes the target
from the physical sheet. Consequently every remaining obstruction
with v ≥ 1/20 has all 37 original offers below target and
.164 < G < .612. Below 1/20 the earlier exceptional region persists.
This does not assert physical availability of offer 32.

## L168. Checking 78 supports together

The F rows in [SLOT_CUBIC](../SLOT_CUBIC.md) assert linear inequalities
on all circulations, with a different price for each unordered pair of
coordinates. Each interval uses 78 rows and both assignments of the
scans. The three `proved` theorems in [A](HP3D/CompactSlotARev.lean),
[B](HP3D/CompactSlotBRev.lean) and [C](HP3D/CompactSlotCRev.lean)
give all 468 inequalities for the literal cost matrices. All entries
have the common scale 29967600000000000000000. Relating these integers
to the auxiliary polynomial and the offer shortfalls is a separate
algebraic step.

[Vector](HP3D/CompactVector.lean) stores a vertex potential for each
of the 78 inequalities as one integer per vertex. Each digit has
88 bits, with only the low 85 retained for a potential. Masking
protects even against arbitrarily malformed potential values.
The proof reconstructs the masked integer from the extracted digits.
The [arc test](HP3D/CompactVectorDual.lean) sums the selected cost
columns, adds the source potential and subtracts the destination
potential. The magnitude bound precedes the packed sign test.
Nonnegativity in each digit therefore proves all 78 arc inequalities.
The flow equations telescope the potentials in each digit separately.
[Exchanging scans](HP3D/CompactVectorSwap.lean) permutes the columns.
A fresh potential table is checked for this assignment too.

Generate with `PYTHONPATH=. python3 Lean/tools/compact_slot_supports.py`.
The tables use an integer at each entry of a 28 by 28 array of vertices.
Build dependencies serialize the six large checks. Run
`PYTHONPATH=. python3 Lean/tools/check_slot_supports.py` to reconstruct
the coefficients by the other polynomial expansion, extract every
potential as ordinary digits and compare all 1,226,628 individual
arc inequalities. The packed arithmetic is used only in Lean.

## L169. Combining a graph estimate with a cubic certificate

The [transfer theorem](HP3D/WideTransfer.lean) uses two polynomial
tables. The first consists of products of three forms in x. The
[second](HP3D/WideMixed.lean) has two forms in x and one in y. Only
the first two factors of the second table are symmetrized. Both
groups of input coordinates must be nonnegative.

For a pair of nonnegative prices f, g suppose a support has been
proved in the form A(x)+B(y) ≥ 0. Subtract cfgA in the first table
and cfgB in the second, with the same nonnegative c. Their sum has
only decreased. The tables can now be tested separately. The first
can deduct further products of three nonnegative prices as well as
[linear prices times squares](HP3D/WideSquares.lean) of arbitrary
signed forms. No sign is required of A or B separately.

[Vector.total](HP3D/CompactVectorLink.lean) provides exactly the needed
supports. For each column label, split its linear expression into two
parts using x and y. On the graph matrix these parts must add to
the actual count times a common nonnegative scale. On the extra
matrix of offer shortfalls their sum must be nonnegative and every
matrix entry must be nonnegative. Contracting each matrix row with
the two lists of forms now gives A and B. The same hypotheses apply
to every row. In particular no per-row estimate may change the
coordinates or the assignment of the graph to the two scans.

## L170. The three coefficient certificates

[Intervals](HP3D/CompactIntervals.lean) applies the transfer theorem
to the actual matrices and polynomial tables in the order of
[SLOT_CUBIC](../SLOT_CUBIC.md). All three pure and all three mixed
sign checks pass in the kernel, as do the signs and index bounds on
the rows of multipliers. These results are conditional on identifying
the inputs of the tables with the measured quantities and checking
the signs of the linear price forms.

For each interval the first 12 variables are the primary coordinates.
The remaining 17 are columns 5, 6, 7, 8, 23, 300, 301, 31, 317, 39,
325, 40, 326, 42, 328, 64, 350 in that order. Both group losses S
are in the first set. Thus each graph count and every affine margin
has an expression in the two groups. Matrix entries use the scale of
L168. The margins have labels 1001 through 1042. The matrices of
linear forms have a common denominator within each interval. The
kernel evaluates their products with the integer support rows before
performing the coefficient tests. Each mixed test uses 2,448 ordered
entries and each pure test uses 1,728. The digit width is 136 bits.

Generate the data files with `PYTHONPATH=. python3 Lean/tools/compact_slot.py`.
Run `PYTHONPATH=. python3 Lean/tools/check_compact_slot.py` for the
independent source replay. It finds zero at every mixed coefficient
and the three exact pure minima from the written proof, with absolute
sum bounds of at most 130 bits.

## L171. One matched long per ten H's

[Input](HP3D/CompactSlotFrame.lean) records the two sets of run and
merger constraints, mass, sign and offer hypotheses and the consequences
of every dual estimate checked in both assignments. Exchanging the
columns numbered 27 through 64 with their two-scan partners preserves
this package and the lower bound. The resulting vector need not be a
circulation image in its own right. The input hypotheses and the
literal equality of the score estimate suffice. This permits ordering
the run counts even when they tie.

[Slot.coords](HP3D/CompactSlotCoords.lean) gives the twelve
nonnegative coordinates from Section 4 of SLOT_CUBIC. The proof for
the common part a takes the minimum of u−(n−m) and w. In each case
one of u ≤ n and w ≤ m proves nonnegativity of the remaining part.
The remaining seventeen coordinates are selected graph columns.

For each of [A](HP3D/CompactIntervalAApply.lean),
[B](HP3D/CompactIntervalBApply.lean) and
[C](HP3D/CompactIntervalCApply.lean) Lean proves three facts.

1. Every label appearing in a graph cost is the sum of its two
   integer form evaluations divided by the positive common denominator.
2. Every extra margin used is nonnegative by its actual offer or
   interval constraint. All 33 deduction prices are nonnegative too.
3. Adding the two polynomial evaluations gives the positive scale
   times the slot gap. See the ring proofs for
   [A](HP3D/CompactIntervalAValue.lean), [B](HP3D/CompactIntervalBValue.lean)
   and [C](HP3D/CompactIntervalCValue.lean).

[Slot.cutoff](HP3D/CompactSlotGoal.lean) applies these results to the
three closed intervals .164–.270, .270–.400, .400–.612 with
1/10 ≤ v ≤ 1/8. L167 supplies their shortfall hypotheses in every
remaining case with v ≥ 1/20. L165 has already disposed of the
higher match rates. The graph premise of `Slot.after_slot` therefore
has **v < 1/10**. At or above 1/20 only the original interior is
needed. The open problem below 1/20 still includes the replacement
branch. The other premises remain the two base strip tests and the
six binary strip tests.

## L172. Paired lower estimate

[Paired.band](HP3D/CompactPairedLower.lean) proves the lower
estimate of [PAIRED_CUBIC](../PAIRED_CUBIC.md) against the measured
sheet. Its sign has yet to be checked. It is valid for interval
endpoints 0 ≤ l ≤ G ≤ b ≤ .9, v between 3/40 and 1/10 and a
shortfall in offer 2.

* [Paired.Data](HP3D/CompactPairedData.lean) gives 19 exact
  identities and six more count constraints in each scan direction,
  including the group starts needed for SHARED_STARTS.
* [Rows](HP3D/CompactPairedRows.lean) retains 237 of the 346 signed
  entries. Four give the previous quadratic loss, 77 supply the
  earlier scan blocks, 40 restore the payments based on run lengths,
  and 116 are slot products. Seven positive entries used earlier
  in the written derivation are omitted directly. The filter proves
  every remaining row has nonnegative coefficient.
* [Items](HP3D/CompactPairedItems.lean) covers both classes of tangent
  and all three choices for the last factor. Its inequality uses the
  sign of the actual product and of the lower bound on the last
  factor. The [tangent bound](HP3D/CompactPairedTangent.lean) allows
  a negative tangent. It uses v−S ≤ .1 and the positions .43 and .53.
* [Levels](HP3D/CompactPairedLevels.lean) retains the detailed run
  counts, applying the tangent to the square at .32 and the lower
  estimate v+n for position 86. [Core](HP3D/CompactPairedCore.lean)
  keeps both position-42 counts, with F and H at the band-dependent
  coefficient K = 7/2 − (147/500)(11/10+b).

Regenerate the counts using
`PYTHONPATH=. python3 Lean/tools/compact_paired_counts.py`.
The [row replay](tools/check_paired_rows.py) compares the selected
products with the original 244 and reports the exact seven omissions.
The independent scripts `long_cubic_checks.py` and
`paired_cubic_checks.py` passed 616,020 local and 10,739,282 paired
physical arc tests. The second also verified 189 mixtures.

### L173. The 513 paired supports

[VectorRoute](HP3D/CompactVectorRoute.lean) and
[VectorFast](HP3D/CompactVectorFast.lean) evaluate the cost once per
feature pattern. On the 1,872 quotient arcs a decision at label ℓ
splits the current bit set into its intersection with the feature
and its relative complement. Starting with the full set, the actual
restored arc stays in the selected subset. Every leaf verifies that
each requested column is constant there. Thus its sum gives exactly
the cost on every selected arc. The tree has 170 leaves. Column 8
depends on the lift and is added separately.

For each band, 171 inequalities share 150 cost columns, with signed
coefficients at common scale 31,289,700,000,000,000,000,000.
Each of the 784 potentials stores the shifted prices in 88-bit
lanes. The same digit bound and balance argument as in L168 proves
nonnegativity of all 171 means for every circulation. See
[PairedA](HP3D/CompactPairedA.lean), [PairedB](HP3D/CompactPairedB.lean)
and [PairedC](HP3D/CompactPairedC.lean). B and C prove equality of
their column indices to A's before reusing its coverage proof.

From HP3D use `PYTHONPATH=. python3 Lean/tools/compact_paired_supports.py`
to regenerate. The independent
[replay](tools/check_paired_supports.py) uses the same invocation with
`check_paired_supports.py`. It reconstructs the equations from the
retained products, decodes the actual Lean literals, then checks
1,344,573 scalar inequalities directly. The Lean proof does not use
the Python checks. The next step is to relate the supports by the
three polynomial certificates to L172.

### L174. Columnwise mixed terms

The paired test can keep 24 columns in the small calculation, 17
from the main coordinates and seven additional counts. For each of
the other 126 columns ℓ the remaining contribution is a quadratic
in the main coordinates multiplied by zℓ. Check it separately using
a single auxiliary variable with value zℓ. [Vector.portions](HP3D/CompactVectorColumns.lean)
sums these bounds over the matrix, including the same charges on
the supports as in the main calculation. [Vector.joint and
Vector.transfer](HP3D/CompactVectorTransfer.lean) combine them with
the main polynomial and the affine margins. They prove the full
inequality assuming successful Boolean checks, coordinate identities
and the graph bounds. Each use of a support must be in range and
is multiplied by two nonnegative forms. The argument does not
assume the individual partial costs are nonnegative.

### L175. All three paired polynomial certificates

The [three certificate theorems](HP3D/CompactCubics.lean) bind the
actual PairedA, B, C graph supports to the pure polynomial and the
126 remaining column terms. Their only interpretation hypotheses
are nonnegativity of the coordinates and prices and the equations
and inequalities for the graph and affine columns.

1. The 171 unordered pairs of 18 coordinates are the multipliers
   of the supports. Each entry in the F table includes the
   shortfall corrections with the opposite sign. Add the affine
   shortfalls with nonnegative multipliers. The seven auxiliary
   counts cancel in every resulting row.
2. For each remaining mask the product expansion is a quadratic
   times its occurrence rate. [Vector.quick_sound](HP3D/CompactVectorQuick.lean)
   proves that the two orders of each quadratic factor may be
   computed once and multiplied by every corresponding column
   entry. Each group covers 42 masks, with three groups per band.
   Together with [Vector.separate](HP3D/CompactVectorSeparate.lean)
   this proves that every cost is accounted for.
3. The symmetric deductions average the original and reflected
   tables. Include both signs of the zero form for the E rows.
   Products and weighted squares have nonnegative weights. After
   subtracting them the packed test checks all 5,832 ordered cubic
   coefficients per band. [WidePortions](HP3D/WidePortions.lean)
   checks the proposed integer and the magnitude bound of each
   partial sum separately before checking the sum. The 31 batches
   limit memory during kernel reduction. Each batch has at most 90
   products before symmetrization. The result is the original
   `Tensor.squared` predicate.

From HP3D run `PYTHONPATH=. python3 Lean/tools/compact_paired.py`
after the support generator. Run
`PYTHONPATH=. python3 Lean/tools/check_compact_paired.py` for a
separate expansion directly from the emitted Lean files. This
checks the 378 quadratic identities, the exact minima from the
independent PAIRED_CUBIC audit, the cancellation of the other seven
columns and all packed lanes against the unordered coefficients.
The main tests need 136, 136 and 137 bits of magnitude respectively,
against a 140-bit limit. Python supplies candidate data only.

### L176. The cutoff at 3/40

[PairedFrame](HP3D/CompactPairedFrame.lean) uses the four common
coordinates and two seven-coordinate run blocks. Every coordinate
is nonnegative. The [slot reconstruction](HP3D/CompactPairedRecover.lean)
also accounts for 178 and 179. The two signs of the equality
constraint both evaluate to zero. No ordering of the scans is
needed.

In each band, first evaluate all the graph and affine columns and
prove all required price signs, then expand the integer tables in
the actual counts, using both scans' identities. See the proofs for
[A](HP3D/CompactCubicAFrame.lean), [B](HP3D/CompactCubicBFrame.lean)
and [C](HP3D/CompactCubicCFrame.lean) and the corresponding full
identities [A](HP3D/CompactCubicAValue.lean),
[B](HP3D/CompactCubicBValue.lean), [C](HP3D/CompactCubicCValue.lean).
The positive scaling factor cancels. [Paired.cutoff](HP3D/CompactPairedGoal.lean)
then uses L172 and splits G at .27 and .4. Together with the previous
cutoff this excludes every deficient limit with v at least 3/40.
The next target is v ≥ 1/20. The first interval of FOUR_PRICES and
all three of SHARED_STARTS suffice for that step.

### L177. One lower bound for FOUR_PRICES and SHARED_STARTS

[Four.band](HP3D/CompactFourLower.lean) bounds score minus target
from below by the new gap on 1/20 ≤ v ≤ 3/40. It is uniform in
both G endpoints and any nonnegative first tangent parameter.

* [FourRows](HP3D/CompactFourRows.lean) adds the two payments for
  runs of exactly four, for 239 retained products. The seven omitted
  positive terms are the same as for the paired comparison.
* [FourData](HP3D/CompactFourData.lean) uses arc potentials to prove
  the additional count identities and inequalities. In particular,
  position 32 is μ less the actual start rate, and 86 is at least
  n + R − S + u. [FourLevels](HP3D/CompactFourLevels.lean) uses
  those values before changing any other factors.
* The [tangent](HP3D/CompactFourLine.lean) uses w² ≤ R/2 + .17v.
  If D and D+w are both negative, the tangent is nonpositive.
  [FourNear](HP3D/CompactFourNear.lean) applies this to all 116
  slot products.
* For [F](HP3D/CompactFourLoss.lean) use the sign of F to replace
  its multiplier, then apply B ≤ 1 − l − 1/20 and μB ≤ 1/4
  separately. For [H](HP3D/CompactFourLossH.lean) keep the actual
  safe count in the positive term and bound it by the upper G
  endpoint in the loss. [FourCore](HP3D/CompactFourCore.lean)
  combines both estimates for either scan.

Run `PYTHONPATH=. python3 Lean/tools/compact_four_counts.py`
to regenerate. Run `PYTHONPATH=. python3 Lean/tools/check_paired_rows.py`
to compare the selection to the original sheet. The independent
physical replays are `python3 four_price_checks.py` and
`python3 shared_start_checks.py`.

### L178. The four families of graph inequalities

[FourA](HP3D/CompactFourA.lean) proves all 171 supports for the
first interval of FOUR_PRICES. [FourB](HP3D/CompactFourB.lean),
[FourC](HP3D/CompactFourC.lean) and [FourD](HP3D/CompactFourD.lean)
prove 210 each for SHARED_STARTS. The last three include both
start counts, hence the increase from 18 to 20 coordinates.
Each family uses all 152 labels, padding unused columns by zero,
so a single 176-leaf decision tree suffices. The common
scale is 65,223,600,000,000,000,000,000.

Regenerate with `PYTHONPATH=. python3 Lean/tools/compact_four_supports.py`.
Independently replay the decoded data with
`PYTHONPATH=. python3 Lean/tools/check_four_supports.py`. This
compares each linear form with a separate expansion and tests
2,099,421 arc inequalities. The L177 physical checks passed with
14,455,936 and 13,429,236 physical arc tests, respectively, as well
as 244 and 303 physical mixtures.

### L179. Four cubic certificates on the same circulation

[RateChecks](HP3D/CompactRateChecks.lean) connects the 801 support
inequalities to the polynomial tests. As in L175 the support
multipliers are all unordered coordinate pairs. Correct each row
by the nonnegative combination of affine shortfalls, then cancel
the seven auxiliary columns. The remaining 128, 126, 126 and 126
mask contributions are checked as separate quadratic identities.
Each one multiplies the actual occurrence rate on the circulation.

There are 52 partial sums. After symmetrizing the deductions, the
kernel checks 18³ + 3·20³ = 29,832 ordered cubic coefficients.
The respective maximum bit lengths in the independent replay are
135, 138, 133 and 133. The mixed coefficients vanish exactly.
For the four tables in order of increasing G the minima after
division by the multinomial factors exceed .000162, .000128,
.000151 and .000139. These stricter comparisons are diagnostics.
The Lean argument only uses nonnegativity.

Regenerate from HP3D with `PYTHONPATH=. python3 Lean/tools/compact_four.py`
after L178. Run `PYTHONPATH=. python3 Lean/tools/check_compact_four.py`
to read the generated files independently and compare every lane
and all four exact minima with the physical replays. The generator
and independent expansion now share their respective routines with
L175. The L175 generator still produces byte-identical Lean files.

### L180. The cutoff at 1/20

[FourFrame](HP3D/CompactFourFrame.lean) uses common coordinates
1−G−R, R−v/2, G−x−v and v−1/20. In each scan it adds
n−I, I−j, u+j−I, j−d, d, x−n−j−d and S. In particular, the third
entry counts actual run endings. The last three bands also carry
the two start rates. [FourFacts](HP3D/CompactFourFacts.lean)
proves the remaining run comparisons for the affine shortfalls.
After evaluating these forms, the four identities
[A](HP3D/CompactRatesAValue.lean), [B](HP3D/CompactRatesBValue.lean),
[C](HP3D/CompactRatesCValue.lean) and [D](HP3D/CompactRatesDValue.lean)
identify the certified polynomials with positive multiples of
the same lower bound from L177.

[Four.cutoff](HP3D/CompactFourGoal.lean) splits G at .27, .35
and .4. The shared endpoints are covered. L167 handles the
exception to the assumption on price 32 throughout this range.
Combined with L176 this excludes deficient limiting profiles for
v ≥ 1/20. The remaining graph obligation includes both branches of
`DomainLeft.split`. Below 1/20 a shortfall on price 32 must still
be justified wherever a table uses it.

### L181. Overlap and all 132 slot payments

[Clear.band](HP3D/CompactClearLower.lean) proves the analytic bound
for MIDDLE_GAP and GAP_PRODUCTS. The argument allows any lower
bound X on x, including zero, and any tangent center for column 57.

[ClearData](HP3D/CompactClearData.lean) checks the additional facts
in each scan by potentials. Write M = G+v−z₂₇. In one scan the
first clear factor a is at least A = 1−G−v−tM+c. For the opposite
scan the other clear factor b is at least
D = 1−x−(t+1)(m+v−w)−J. Here t = 2 or 1. With U = 1−l and V = 1−X
we have a ≤ U and b ≤ V. Thus

\[
 ab - [UD + V(A-U)] = (U-a)(V-b) + V(a-A) + U(b-D).
\]

[ClearBound](HP3D/CompactClearBound.lean) proves the last summand
is nonnegative and gives a second lower bound on b−D that counts
overlaps. This second bound can be negative. [ClearParts](HP3D/CompactClearParts.lean)
and [ClearNear](HP3D/CompactClearNear.lean) first keep just four
terms out of each 58, then reduce their nonnegative multipliers
and only then use the signed estimate. This gives both corrections
of CLEARANCE_OVERLAP (3).

[ClearRows](HP3D/CompactClearRows.lean) and [ClearExtra](HP3D/CompactClearExtra.lean)
include the other sixteen payments. Seven per scan use the product
of two constant lower bounds truncated at zero. The last uses
the upper tangent from L177. [ClearCore](HP3D/CompactClearCore.lean)
uses the new cap v ≤ 1/20 in the second loss. In total 255 of
the 346 sheet products are needed for this lower bound. As before,
seven positive products in the paper's selection are unused here.

Run from HP3D with Python and assertions enabled.

* `PYTHONPATH=. python3 Lean/tools/compact_clear_counts.py` regenerates
  both sets of potentials and their real inequalities.
* `PYTHONPATH=. python3 Lean/tools/check_compact_clear.py` decodes
  the actual emitted inequalities and independently checks 1,026,700
  inequalities using backward potentials on physical arcs. It also
  checks the exact list of 132 products.
* `python3 clearance_overlap_checks.py` passed 1,273,108 arc tests,
  two adversarial profiles and 120 perturbed mixtures.
  `python3 middle_gap_checks.py` passed 22,094,584 physical arc
  tests and recovered all five strictly positive minima. The graph
  support and coefficient tables still require their own Lean checks.

### L182. Removing the exceptional branch when G ≥ .204

[ClearMargin](HP3D/CompactClearMargin.lean) and
[ClearGoal](HP3D/CompactClearGoal.lean) prove this without assuming
physical availability of offer 32. Suppose instead that the price
of 32 is at least the target and v ≤ .05. The earlier Region bounds
give x < .052 and G+.11v+.61R < .244. Put μ = G+v. For G ≥ .204
these imply 1−μ−R ≥ 2/3 and 9(μ−R)/4 ≥ μ+2x. Consequently one side
of the 24-product estimate pays at least

\[
 (\mu+2x)(x-n)+2mn+\tfrac32 xw.
\]

For the sum of both sides use n ≤ 2m and m ≤ 2n. The useful
quadratic identity is

\[
 2x(2x-n-m)+4nm-\tfrac{23}{8}x^2 =
 \tfrac89(n+m-\tfrac98x)^2+\tfrac49(2n-m)(2m-n).
\]

Since u,w ≤ v and 3x/2 ≤ μ, the gain including μ(n−u+m−w)
is at least 2μ(x−v)+23x²/8+3xv. To compare with the loss,
expand (7x+2v)μ−3xv. Bound the product with G−.204 by
.464(G−.204) and the product (4x+2v)v by .308v. Use the tangent
to x² at .051. The remaining linear inequality follows from
G ≥ .204, v ≤ 2R, the shortfall of offer 9 and the assumed
success of 32. Thus the actual sheet reaches the target.

If 32 falls short, linear arithmetic gives x ≥ .049 as in the
paper. The only remaining exceptional case satisfies G < .204.
This permits direct use of all 37 original shortfalls above that
threshold, including the whole MIDDLE_GAP interval.

### L183. Middle interval graph certificates

The nine parameter intervals in order have endpoints
.190, .195, .205, .230, .240, .250, .270, .300, .315 and .325.
They all use the 20 coordinates of [MiddleFrame](HP3D/CompactMiddleFrame.lean).
Coordinate 3 is v. The two slack inequalities G−x−R+S−n ≥ 0
and its reverse follow by applying the space inequality to the
actual start count M and then eliminating M. The 44 nonnegative
rates and bounds precede the 20 coordinate forms and the two
signs of the same scan equality.

[MiddleA](HP3D/CompactMiddleA.lean) through
[MiddleI](HP3D/CompactMiddleI.lean) each verify a full set of
210 quadratic supports at scale 587,600,000,000,000,000,000.
The same 152 labels and the same decision tree suffice for all
nine. The independent decoder compares every column with the
direct product expansion and the 784 potentials with all 2,621 arcs
per support. It passed all 4,953,690 arc tests. The separate physical
replays for MIDDLE_GAP and GAP_PRODUCTS passed 22,094,584 and
17,782,444 tests respectively.

From HP3D regenerate the graph data with
`PYTHONPATH=. python3 Lean/tools/compact_middle_supports.py`.
Use `PYTHONPATH=. python3 Lean/tools/check_middle_supports.py`
for the independent decoder. Run `python3 middle_gap_checks.py`
and `python3 gap_product_checks.py` for the physical replays.

### L184. First gap interval and the cubic deductions

The P rows in GAP_PRODUCTS subtract a nonnegative multiple of
the product of any three certified nonnegative forms. Apply the
same reflection average as for the other deductions. To use
integer vectors, divide the coefficient by the product of the
three denominators used to scale those forms. The old deduction
with two coordinate factors is the special case when the first
two denominators equal one. The general kernel check of each
deduction is unchanged. The ordered cubic storage uses a
144-bit magnitude limit for these bands.

[SlabsAFrame](HP3D/CompactSlabsAFrame.lean) proves the signs and
all graph equations. [SlabsAValue](HP3D/CompactSlabsAValue.lean)
links the table on [.190,.195] to Clear.band with X = .049,
θ = .725 and center .12, using all 132 slot terms.
[SlabsA.solved](HP3D/CompactSlabsACert.lean) cancels the positive
scale and proves the actual full score comparison.
[Middle.after_middle](HP3D/CompactMiddleGoal.lean) removes this
interval on the original shortfall branch. For the other branch
we still need the estimate with no assumption that x ≥ .049.

Regenerate from HP3D with
`PYTHONPATH=. python3 Lean/tools/compact_middle.py` and
check with `PYTHONPATH=. python3 Lean/tools/check_compact_middle.py`.
Band A uses 122 bits of magnitude and 17 kernel batches. Its
126 quadratic identities and all 8,000 ordered cubic entries
agree with the independent exact expansion.

### L185. Interval union up to .230

[SlabsB](HP3D/CompactSlabsBCert.lean) and
[SlabsC](HP3D/CompactSlabsCCert.lean) apply L184 on [.195,.205]
and [.205,.230]. Both use the same slope and tangent center.
Their magnitudes use 141 and 139 bits. Splitting at .195 and
.205 gives [Middle.covered](HP3D/CompactMiddleGoal.lean) without
any open endpoint. Across A–C, the decoder verifies 378 quadratic
identities, the auxiliary cancellations and 24,000 ordered cubic
coefficients.

### L186. Two new certificates for the exception

Assume the hypotheses of DomainLeft, v ≤ .05 and
A ≤ offer 32, where A = 3U/4 + .00001. For G ≥ .204 apply
L182. In the rest of this branch the floor in DomainLeft and
x,v ≥ 0 imply .157 < G < .204. The two closed intervals in the
table below suffice. The proof here avoids using the physical
realization of offer 32.

Use the 20 coordinates of L183, replacing the domain with
[Narrow.Input](HP3D/CompactNarrowFrame.lean). Put
M = (443707−414674G−207483R)/100000, which equals Stats.mix.
Use zero for X in Clear.band, θ = .725 and center .12.
Thus the second coefficient in the clearance plane becomes 1.
Keep the old omitted-slot estimate. The proof of Clear.band
only requires X ≤ x, supplied by nonnegativity.

In zero-based indexing, replace domain costs 31 and 32 by M−A
and A−offer 32. Both are nonpositive. All remaining offer costs
are still nonpositive by DomainLeft.miss. Replace nonnegative
forms 35, 36, 37 by A−M, offer 32−A and x. This simultaneous
replacement matters because the old lower bound x ≥ .049
does not follow here. Keep all other coordinates, inequalities,
the signed equality and reflection as in L183–184.

|G interval|Supports|Linear or triple deductions|Squares|Minimum exceeds|
|---|---:|---:|---:|---:|
|[.157,.173]|210|367|18|.00001861|
|[.173,.204]|210|517|27|.00113992|

The [weights](../lean_exception_weights.txt) are rational data.
For each coordinate pair add a nonnegative combination of the
domain costs to the difference of the flow coefficient and its
proposed linear support. The vertex potentials certify this sum
is nonnegative on every circulation. Removing the combination
therefore preserves the lower bound. Multiply by the coordinate
product and sum. Subtract the reflection average of the listed
deductions, whose unsigned terms are nonnegative and whose
signed terms vanish. The minimum in the table is taken after
dividing each coefficient by the multiplicity of its monomial
among ordered triples. Hence the remainder is at least the
minimum times the cube of the coordinate sum. Even a zero
remainder suffices for comparison with A. The .00001 offset is
already included in A.

The two graph proofs [ExceptA](HP3D/CompactExceptA.lean) and
[ExceptB](HP3D/CompactExceptB.lean) are checked by Lean. Their
scale is 587,600,000,000,000,000,000. Run
`PYTHONPATH=. python3 Lean/tools/compact_exception_supports.py` to
regenerate them and `PYTHONPATH=. python3 Lean/tools/check_exception_supports.py`
to compare with direct expansion and check 1,100,820 quotient
arc inequalities. Run `python3 lean_exception.py` to reproduce
the two exact minima from the original slot products and check
9,158,164 physical arc inequalities. The search used floating
point linear optimization only to propose the weights. The
polynomial part still needs its Lean proof at this checkpoint.

### L187. Joint clearance inequality

[JointPlane](HP3D/CompactJointPlane.lean) establishes the
difference range [−1,1/2] using the upper bound on column 175,
the start inequalities and the bounds for the opposite scan.
For the difference a*−b′ choose the nearest of the ten centers
(6k−37)/40 for k from 0 to 9. Its distance is at most 3/40.
Bounding the square of the difference above with this fact,
and the square of the sum below by its tangent at t, proves
the chord estimate. This works for negative a* because b′ ≥ 0.

[JointGroups](HP3D/CompactJointGroups.lean) expands the 58
principal rows into nine groups in either direction. The
coefficient F in each group is a nonnegative combination of
column counts. Given P ≤ F, b′ ≥ D and a plane with slope s ≥ 0,
the residual omitted when replacing F by P in the correction
is Q(F−P)s(b′−D) ≥ 0. This is valid for signed P and signed
plane values. [Joint.price](HP3D/CompactJointPrice.lean) applies
this identity to the full sum, conditional on the nine support
and twenty chord inequalities per orientation and band.

### L188. Removing the exceptional branch in Lean

[NarrowA.solved](HP3D/CompactNarrowACert.lean) and
[NarrowB.solved](HP3D/CompactNarrowBCert.lean) prove the actual
comparison on the two intervals of L186 using only the stated
signs. The linear identifications, products, squares, integer
batches, all mixed cancellations and the final division by
the positive scale are now checked in Lean. Their coefficient
bounds use 140 and 144 bits. Regenerate with
`PYTHONPATH=. python3 Lean/tools/compact_exception.py` and
independently check all 252 auxiliary identities and 16,000
ordered entries with `PYTHONPATH=. python3 Lean/tools/check_compact_exception.py`.

[Narrow.covered](HP3D/CompactNarrowGoal.lean) applies the
floor from DomainLeft, splits at .173 and covers through .204.
L182 handles the higher range. Thus in the remaining graph
problem we have **all 37 original strict shortfalls**. The
argument needs the replacement price to fall short and does
not need to produce the physical layout for offer 32.
This removes no assumption about the two base and six binary
strip tests needed for the other prices and the replacement.

### L189. Two further middle bands

[SlabsD.solved](HP3D/CompactSlabsDCert.lean) and
[SlabsE.solved](HP3D/CompactSlabsECert.lean) add [.230,.240]
and [.240,.250]. The independent comparison through E covers
40,000 ordered entries and 630 quadratics. The last two
magnitudes use 122 and 120 bits. Thus
[Narrow.after_exception](HP3D/CompactNarrowGoal.lean) needs
the residual comparison only with v < .05, x ≥ .049 and
either .164 < G < .190 or .250 < G < .612.

### L190. Instantiating joint clearance

[PlaneA](HP3D/CompactPlaneA.lean) and
[PlaneB](HP3D/CompactPlaneB.lean) establish the 203 linear
bounds per orientation. [JointRows.decode](HP3D/CompactJointRows.lean)
identifies the sparse signed row of any column test by induction.
For every interval, the 9 source rows bound the explicit source
sums of L187. In two of these rows column 67 is replaced by
29 minus 61 of the same scan using the exact count identity.
Each group of 10 remaining rows bounds the corresponding
chord less the proposed plane plus a nonnegative combination
of nonpositive affine costs. The individual proofs use only
the indicated shortfalls, domain inequalities and decoded row.
The estimates therefore apply to **every** normalized flow
under these assumptions. The exact chord and source expressions
are compared directly, including both signs of every subtraction.

Run from HP3D with `PYTHONPATH=.` and Python 3 in this order
to regenerate or independently replay the data.

* `Lean/tools/compact_joint_supports.py` generates the packed costs and potentials.
* `Lean/tools/check_joint_supports.py` reconstructs the costs from
  the original products and compares 1,064,126 arc inequalities.
* `Lean/tools/compact_joint.py` writes the seven pairs of Lean
  proofs using those tables and the rational prices.
* `joint_clearance_checks.py` checks the uncompressed graph.

### L191. The 342-product lower estimate

[SixRows](HP3D/CompactSixRows.lean) extends the 255 terms of
L181 by the seven earlier omitted terms and the eighty additional
payments of [SIX_PAYMENTS](../SIX_PAYMENTS.md). Four of the seven
give the two pair payments. The remaining three expand to
`(z53 z317 + z31 z339)² / 4` and can be dropped. The kernel
checks the entire selected list against the 346-term score.
It checks the exact expansion first, before any count replacement.
In particular the term with factors 25 and 207 of opposite scans
uses 199. The equality with 200 is applied only later.

[SixData](HP3D/CompactSixData.lean) proves all count identities
and inequalities by potentials with scan offsets 0 and 286
and path offsets 0 and 92. The longer run counts N₄,N₅,N₆
are columns 187,199,203. The excess after six is nonnegative.
These statements are about circulations, including any constant
cycle. Regenerate via `PYTHONPATH=. python3 Lean/tools/compact_six_counts.py`.
The separate decoder `PYTHONPATH=. python3 Lean/tools/check_six_counts.py`
matched the exact 342 terms and all 241,132 signed quotient arc
tests against the physical formulas. The independent
`python3 six_payment_checks.py` replay passed
1,889,128 physical arc inequalities and 217 mixtures.

[SixRecovery](HP3D/CompactSixRecovery.lean) uses
`p(p+n) − H = (p+n/2−t)² + n(.271−n)/4`.
For K, bound the square of the difference of m+v and the
opposite group count by .271(m+v) plus the group count times
min(b,.5). The cross term removed in this bound is nonpositive.
Both arguments use the actual nonnegative factors to multiply
the resulting inequalities. There is no required sign for H or K.
The same proof file recovers the free-window payment from the
three-end bound on column 89.

[SixShift](HP3D/CompactSixShift.lean) proves the common lower
bracket W first on actual nonnegative counts. Its slack includes
(x−ρ)² and xn/2. W is positive by x ≤ .271 and 0 ≤ ρ ≤ .25.
For the single shift use the combined loss inequality and the two
longer length upper bounds. For all three, multiply each missed
count by its target rate, bound that rate by the rate
of the length-two target, and use the one bound on
the sum of missed counts. This is valid even if the final
coefficient of that target rate is negative.

[SixEven](HP3D/CompactSixEven.lean) recovers the even streak
terms by substituting the exact run counts and bounding column
33 below by B−M with nonnegative multipliers.
[SixLower](HP3D/CompactSixLower.lean) combines the two scans,
the tangent bound on the common squares and the score comparison.
[SixPlans](HP3D/CompactSixPlans.lean) supplies both orientations
of L190 for all seven intervals and fixes the individual tangent
parameters. Thus `Six.certified` bounds the short and full
polynomial expressions by the actual score minus the target.
Nonnegativity of those expressions requires additional proofs.

### L192. Short-shift support checks

[ShortA](HP3D/CompactShortA.lean) and
[ShortB](HP3D/CompactShortB.lean) establish 420 graph supports
on [.187,.190] and [.325,.335]. The lower estimates use the
enclosing intervals [.187,.205] and [.325,.350]. The domain
costs in these 420 tests use the smaller intervals.
Regenerate with `PYTHONPATH=. python3 Lean/tools/compact_short_supports.py`
and compare with `PYTHONPATH=. python3 Lean/tools/check_short_supports.py`.
All 1,100,820 quotient arc tests passed. The independent
`python3 short_shift_checks.py` also passed 9,158,164 physical
arc inequalities and checked 284 terms on 202 mixtures.
The cubic proofs remain to be connected.

### L193–L194. Two more middle intervals and both short shifts

[Middle.covered](HP3D/CompactMiddleGoal.lean) adds [.250,.270] and
[.270,.300]. The argument of L185 applies on both closed intervals.
For [SidesA](HP3D/CompactSidesACert.lean) and
[SidesB](HP3D/CompactSidesBCert.lean) first use L191 with the
short version of the estimate on the enclosing band. For each
of the 210 unordered pairs of the twenty nonnegative coordinates
use the corresponding support in L192. Multiplication by the pair
product preserves the lower bound. After summing, the mixed
terms cancel. The residual pure cubic has nonnegative
coefficients by the integer comparisons. This proves the
target on [.187,.190] and [.325,.335] including the endpoints.
[Sides.residual](HP3D/CompactSidesGoal.lean) combines those
implications with the middle and exception proofs.

Regenerate and independently replay the coefficients from HP3D
with `PYTHONPATH=.` and the scripts in `Lean/tools`. Run
`compact_middle.py` and `check_compact_middle.py` for the middle,
`compact_short.py` and `check_compact_short.py` for the sides.
The seven middle tables checked here give 882 quadratic identities
and 56,000 ordered cubic entries. The two short tables add 272
identities and 16,000 entries. Both short minima exceed .00017.
The exact minima are in the replay scripts.

### L195. A direct certificate for simultaneous scan and capacity constraints

For a transition let w be the 22-vector of
[linear forms](HP3D/CompactScanProject.lean). Its first fifteen
coordinates are δ in [SPARSE_PERTURBATION](../SPARSE_PERTURBATION.md),
starting with the match count v. The last seven are the resources
J in [RUN_CAPACITY](../RUN_CAPACITY.md). Use the 67 integer pattern
vectors with their demands appended. Append seven extra unit
vectors in the resource coordinates to represent unused capacity.
Write R for this list of 74 vectors.

For each of 32 reduced states u take a nonempty finite set V(u)
of integer vectors. The [data](HP3D/CompactScanData.lean) assign
each original state to one reduced state. All 2,621 transitions
map to specified edges among 93, preserving both endpoints under
this assignment and all 22 coordinates. For each edge u → t
and each x in V(u) we supply y in V(t) and a list of indices I
with repetitions allowed such that

    x + w = y + ∑_{j in I} Rⱼ.

[Replay](HP3D/CompactScanReplay.lean) checks all these statements
by kernel reduction. The data use 368 vectors, 1,005 updates and
192 distinct sums. Given a linear form f nonnegative on R, take
the potential at u to be the minimum of f(x) over V(u). Use the
update for a minimizing x. The potential at t is at most f(y),
which is at most the potential at u plus f(w). Pull this
inequality back to the original edges, multiply by the flow,
and sum. The potential terms cancel by conservation. Thus
f(d) ≥ 0 for the total vector d of any admissible flow.
The proof uses no enumeration of faces of the cone.

### L196. Recovering one set of weights for all 22 entries

[Scan.decompose](HP3D/CompactScanCone.lean) proves the needed
finite separation result. Let m sum the match and resource
coordinates. Each m(Rⱼ) ≥ 1. Set L = |m(d)|+1 and let C be
the image of the coefficient box [0,L]⁷⁴ under linear combination
with R. This set is compact and convex. If d lies outside C,
strict separation gives g(d) < u < g(y) for every y in C.
In particular u < 0 by y = 0. Taking y = L Rⱼ shows that
f = Lg − u m is nonnegative on every Rⱼ. But
f(d) < u(L − m(d)) < 0, contradicting L195.

Take the resulting nonnegative coefficients, drop the seven
resource slack terms, and multiply each remaining coefficient
by the positive match count of its direction. Divide that
direction by the same count. The first coordinate now gives
∑α = v. In [Scan.decomposition](HP3D/CompactScanMass.lean)
the same α reconstructs all fifteen deviations exactly and
uses at most J in every resource. The argument includes v = 0
and retains the neutral pattern 0222.

Regenerate using `PYTHONPATH=. python3 Lean/tools/compact_scan.py`.
The search uses facet inequalities to discard candidates.
The Lean proof only uses the checked equalities and inequalities
above. The independent `PYTHONPATH=. python3 Lean/tools/check_compact_scan.py`
decodes the literals, derives the directions from physical
cyclic strings, checks the resource formula and projects the
full graph without calling the generator. All 1,005 updates
passed and none uses more than three matches.

### L197. The whole middle interval

[SlabsH](HP3D/CompactSlabsHCert.lean) and
[SlabsI](HP3D/CompactSlabsICert.lean) add [.300,.315] and
[.315,.325]. The same nonnegative pair and pure cubic argument
as L193 applies. These close the last gap between the two short
shifts. Each bound includes its endpoints. Combining the nine
middle and two short certificates leaves only .164 < G < .187
or .335 < G < .612 in [Sides.Remaining](HP3D/CompactSidesGoal.lean).
Rerun the two middle scripts of L193 for all nine intervals.
Independent decoding matched all 1,134 quadratic identities
and 72,000 ordered cubic entries for those nine.

### L198. Ten common masses and the 26 counts

Use [Scan.simplex](HP3D/CompactScanSimplex.lean). At unit mass
let mₜ denote the mean count reaching threshold t over the two
scans and put M = R − (S+T)/2. With positive band endpoint b,
multiply the ten coordinates by b to give

    b−G, M, G−x−M−m₁, 2(m₁−m₂), 3(m₂−m₃), 4(m₃−m₄),
    5(m₄−m₅), 6(m₅−m₆), 7m₆, x−∑mₜ.

The first is nonnegative by the upper endpoint. The next two are
averages of the directional group counts and leftover gap counts.
The last seven are positive multiples of the available resources
from L196. These are nonnegative since the checked demands are.
The seven add to x+m₁ by cancellation, so the ten sum to b.

[Scan.recover_common](HP3D/CompactScanMeans.lean) inverts these
equations. Recover each count mₜ by summing the exact lengths
from t up, then add and subtract half the signed difference
for that threshold. Recover R by adding half the total group
loss to M. The remaining offsets of δ give the directional
values of I and c, and similarly on the reverse scan.
[Scan.reconstruct](HP3D/CompactScanRecover.lean) proves the
resulting 26 linear formulas simultaneously. These identities
use the excess above length six directly and also cover zero
counts and constant cycles.

### L199. Signed quadratic terms in the small-match comparison

[Scan.vertex_weights](HP3D/CompactScanVertex.lean) exploits the
identity 2r₃ = r₃₉ + r₄₅ for the fifteen deviations. Transfer
half the weight of 0222 to each of these two patterns and remove
it from the index set. This gives 66 nonnegative coefficients
β of sum v. The identity is restricted to the deviation entries.
The seven resources still use the full L196 representation.

[Scan.eval_signed](HP3D/CompactScanSigned.lean) maps each
remaining direction separately to 21 nonnegative coordinates.
Keep the first nine entries and split the last six into
positive and negative parts. Restore the sign when evaluating
a linear form. Applying that identity twice gives the bilinear
version. Write J for sign restoration. Let H be a matrix on the
fifteen coordinates and suppose G is bounded entrywise above
by Jᵀ(H+Hᵀ)J/2. Let gᵢ ≤ 0 be at most the pairing under G of
the lifted direction i with every lifted direction j.
Then [Scan.vertex_term](HP3D/CompactScanQuadratic.lean) gives

    δᵀHδ ≥ ∑ᵢ βᵢ ∑ⱼ βⱼ gᵢ ≥ ∑ᵢ βᵢ ηgᵢ      when v ≤ η.

Indeed symmetrization leaves the quadratic unchanged, expanding
both slots uses the same weights, and the lifted coordinates
give nonnegative multipliers for the matrix inequalities.
In the last step gᵢ is nonpositive. The actual table entries
and their relation to the score require separate checks.

### L200. The first outer table and the packed column check

The three families of graph rows for [VERTEX_PRICES](../VERTEX_PRICES.md)
on [.164,.187] are [AG](HP3D/CompactVertexAG.lean),
[AB](HP3D/CompactVertexAB.lean) and [AF](HP3D/CompactVertexAF.lean).
They have 231, 660 and 66 rows respectively. Each theorem
`proved` establishes nonnegativity of every emitted integer
form for every unit circulation. For each transition its cost
plus the price at the source less the price at the destination
is nonnegative. Multiplication by the flow and summation cancel
the price terms. The price search computes the negative shortest
distance to any end. Repeated price vectors share an index.
The proof rechecks all original transitions without any
shortest-path or equivalence-class assumption.

[Vector.Lane](HP3D/CompactVectorLane.lean) uses base 2^(k+1)
and gives each coefficient a bias of B = 2^(k−11). A mask
retains digits from 0 to 2B−1 and a single subtraction of the
packed bias gives the exact integer encoding of all signed
coefficients. The proof of this assertion applies the digit
identity to the masked integer first, so borrowing is harmless.
At every leaf of the checked routing tree the active columns
are fixed except the history bit, handled separately. Add the
corresponding packed blocks and the difference of two potential
blocks. The existing magnitude test bounds every absolute digit
by less than 2^k before the sign test is used.

For the signed prices use the [integer pairing](HP3D/CompactScanPrice.lean).
The matrix entries have denominator s = 10¹². Write cᵢ for
the positive match count of a pattern and aᵢ for its integer
vector after splitting signs. For the stored integers Lᵢ and
matrix T, [VertexAPrice](HP3D/CompactVertexAPrice.lean) checks
Lᵢ ≤ 0 and Lᵢ cᵢ cⱼ ≤ 4 aᵢᵀ T aⱼ for every ordered pair.
Division by 4s cᵢ cⱼ gives Lᵢ/(4s) as a valid lower price for
each interaction under T/s. This establishes the last numerical
premise of L199.

From HP3D with `PYTHONPATH=.`, run `Lean/tools/compact_outer.py`
and `Lean/tools/compact_vertex_price.py`. The independent
`Lean/tools/check_compact_outer.py` rebuilds coefficients from the
alternative polynomial expansion and checks all 2,508,297 arc
inequalities against the emitted data. `Lean/tools/check_vertex_price.py`
uses direct cyclic observations, verifies 441 matrix entries and
recomputes the minimum for each of the 66 patterns over all
4,356 ordered pairs. Both replays passed. Matching the graph
forms to the symbolic score expansion and certifying the final
cubic are separate remaining Lean obligations.

### L201. Cancellation on the same mixture and the small-match argument

Let r be the pattern vectors with nonnegative weights α, let
δ = ∑αᵣr and suppose ∑αᵣJᵣ ≤ J componentwise. Fix a coordinate
pair. Given γ ≥ 0 and two bounds

    A ≤ D + c·δ − γ·J,      c·r − γ·Jᵣ ≤ Kᵣ,

multiply the second bound by αᵣ and sum. The left side is at
least c·δ − γ·J, so A ≤ D + ∑αᵣKᵣ.
[Scan.capacity_price](HP3D/CompactScanTrade.lean) proves this
for the 67 directions with seven capacities. The same file
proves the 66-direction case without capacities and sums the
pair bounds against the nonnegative coordinate products.
The [triangular sum identity](HP3D/CompactScanTriangle.lean)
converts an ordered sum to this form by adding the transposed
contribution strictly above the diagonal.

For v ≤ 1/200 write η = 1/200 and use the 66 coefficients β.
Let bᵣᵢⱼ be the individual prices. Increase them by ηgᵣ,
extend by zero on the optional eleventh coordinate and combine
transposed entries. [Scan.split_charge](HP3D/CompactScanCharge.lean)
shows the total correction is precisely

    ∑ᵢ pᵢ ∑ᵣ βᵣ ∑ⱼ pⱼ bᵣᵢⱼ  +  ∑ᵣ βᵣ ηgᵣ.

Here only the first ten coordinates participate, of sum one.
Bound the second term by L199. For the first term assume
∑ⱼ pⱼ bᵣᵢⱼ ≤ Lᵢ·r. Applying linearity to the same weights gives
the upper bound ∑ᵢ pᵢ Lᵢ·δ. This proves the conditional
[Scan.small_match](HP3D/CompactScanSmall.lean) for any dimension
at least ten. For dimension eleven the mean subtraction belongs
in L and its compensating column in D. The eventual score
identity must use those modified entries.

### L202. All numerical comparisons of the six small-match tables

The [six instances](HP3D/CompactScanTables.lean) contain the
signed prices and the B and c arrays used in L201. Write s = 10¹².
The B and c entries in the generated files are integers scaled
by s. Since the stored loss is 4s gᵣ, the augmented individual
price at scale 800s equals 800Bᵣᵢⱼ plus this loss. Set it to
zero outside the first ten indices, then add the transposed
entry off the diagonal. Call the result K*. For the integer
direction u of match count m check

    800 ∑ₖ uₖ cᵢⱼₖ ≤ m K*.

Dividing by 800s m gives exactly the desired comparison for
the normalized direction. [Scan.compare_prices](HP3D/CompactScanCredit.lean)
proves this conversion. The 11-dimensional table has 66 pairs
and the other five have 55 each. This gives 22,506 comparisons
and, separately, 26,136 signed interactions across the six tables.

Regenerate and replay with `PYTHONPATH=.` from HP3D and the
`Lean/tools` scripts `compact_vertex_price.py`, `check_vertex_price.py`,
`compact_vertex_credit.py` and `check_vertex_credit.py`. The decoders
use the physical cyclic examples, check the emitted integers
against the original tables and recompute all margins. All
six minimum comparison margins were positive. The L200 graph
generator now marks the large data definitions noncomputable,
avoiding C emission for the stored constants. The tests still
use kernel reduction. The three graph families for A passed again.

[Scan.apply_table](HP3D/CompactScanTable.lean) supplies the
simplex and both finite comparisons. Its remaining premises
are the three functional inequalities for the matrix, the
linear terms and the pair supports, plus the residual cubic
bound. Identifying the resulting expression with the full
six-payment estimate is also outstanding.

### L203. Nonnegative projected forms

Write M for the mean group count and let A₀ be the target
price evaluated at M, x and zero matches. With R the original
group count, 0 ≤ R−M ≤ v by the two loss bounds. The actual
target price is

    A₀ − (9/16−207/23504)(R−M) − (9/16+171/23504)v.

[Scan.projected_nonneg](HP3D/CompactScanForms.lean) uses
the interval endpoints and G ≤ 1 for the first three forms.
For forms 3 through 6 use the shortfalls of offers 1, 2, 34
and 33 in order. The difference in target prices absorbs the
change in the lower price on replacing R by M. For forms 7
through 11 use offers 4, 8, 35, 36 and 37. The additional
1/100 in the projected price covers the difference because
v ≤ 1/200. For offer 4, use F ≤ Y and F ≤ R−Y to bound
the offer below by 543(1−G)/128 + 347R/256. For 36 and 37
drop nonnegative multiples of Y and D. These calculations
are linear inequalities after clearing the fixed denominators.
[Scan.affine_input](HP3D/CompactScanAffine.lean) gives the same
four statistics in the ten and eleven coordinate systems.
The extra form 1/10−q₁₀ is nonnegative since both counts
whose sum is multiplied by ten are at most v.

### L204. Six certified residual cubics

[Scan.Cube.lower](HP3D/CompactScanCube.lean) reads a cubic C
and one linear form per unordered pair of coordinates. After
clearing a common positive denominator, add the product of
each linear form and its pair to C. Subtract nonnegative
multiples of products of three forms from L203 or of one
such form times a square of an arbitrary signed form. The
packed certificate collects all six permutations of each
product and checks every resulting coefficient. Nonnegative
coefficients on nonnegative coordinates prove the lower bound
after subtraction, hence also before it. The ordered coefficient
test uses the general packed magnitude and sign proof, so the
check includes divisibility and sign issues from repeated indices
through the same permutation sum.

| Band | Dimension | Deductions | Ordered entries | Minimum exceeds |
| --- | ---: | ---: | ---: | ---: |
| A | 11 | 72 | 1,331 | .000002637 |
| C | 10 | 50 | 1,000 | .000967063 |
| D | 10 | 75 | 1,000 | .000220110 |
| E | 10 | 91 | 1,000 | .000079721 |
| F | 10 | 106 | 1,000 | .000063243 |
| G | 10 | 116 | 1,000 | .000029188 |

The minima are per multinomial coefficient, rounded down, in
the independent replay. Lean proves the non-strict bounds
needed here. From HP3D with `PYTHONPATH=.`, run the generators
`Lean/tools/compact_vertex_cube.py` and
`Lean/tools/compact_vertex_nonneg.py`. The independent
`Lean/tools/check_vertex_cube.py` decodes the Lean files,
derives the pure terms from a separate physical expansion,
checks the gain and price forms using rational coefficients,
and reconstructs all deductions and minima. It matched
1,320 base coefficients and 510 deductions across the six bands.

[Scan.Band.compare](HP3D/CompactScanBands.lean) combines the
concrete cubic and numerical proofs with the conditional
matrix, linear and pair inequalities and the six-payment
estimate. [Scan.after_tables](HP3D/CompactScanGoal.lean)
makes each outstanding link explicit. No small-match interval
is removed from the unconditional comparison by the cubic
certificates alone.

### L205. Converting the graph bounds to the signed matrix

[AuditRow.Valid](HP3D/CompactRowLinear.lean) establishes that
a packed linear combination of the 780 flow coordinates is
represented exactly whenever its declared magnitude is below
the checked limit. A variable outside the allowed range has
an inadmissible bound. Addition and subtraction add bounds.
Scaling by a nonzero integer cannot decrease the bound, and
scaling by zero gives the zero form. This prevents a bad
coordinate from silently contributing to an accepted test.

For a desired linear form f, a [transfer](HP3D/CompactRowTransfer.lean)
supplies one graph row d at a nonnegative integer rate and
a nonnegative integer combination of the affine slacks. The
check tests the coefficients left in f after subtracting
these contributions. Since every flow coordinate is nonnegative,
the residual and both contributions are nonnegative on the
actual flow. Each of the 41 slack forms is a positive multiple
of an offer shortfall, a match bound or a band endpoint.
For the six small-match bands these are checked individually
against the original definitions.

Take T to be the signed price matrix with denominator 10¹²,
and let U be the integer denominator of the coefficient forms
for H. For each of the 21 indices i let a be the original index
and εᵢ its sign. Apply the transfer to

    εᵢ εⱼ U (Hₐᵦ+Hᵦₐ) − 2(U/10¹²) Tᵢⱼ h.

[Scan.verified_matrix](HP3D/CompactRowMatrix.lean) divides by
2U and uses h = 1. Both orders of each pair are tested. The
A, C, D, E, F and G instances together use 1,386 graph rows
with 3,632,706 arc inequalities. Each reconstructed matrix
has 68 nonzero linear forms before symmetrization.

For the six graph tables use the L200 scripts. Then run
`Lean/tools/compact_row_matrix.py` and
`Lean/tools/check_row_matrix.py` with `PYTHONPATH=.` from HP3D.
The independent check rebuilt the quadratic forms from
the original physical product expansion, verified the affine
expressions, and matched all 1,386 row identities coefficient
by coefficient.

### L206. A nonnegative expansion for band A

[Scan.verified_slope](HP3D/CompactRowSlope.lean) clears the
integer match count of each pattern and the positive denominators
of the linear forms. For each mass i and pattern r, apply the
same transfer to the difference between Lᵢ·r and the individual
price evaluated at the ten masses. The resulting 660 checks
use the modified L. In columns 3 and 4 subtract the mean of
the two columns from both. The compensating term belongs in
D at column 10, multiplying the coordinate 10(u+w).

[Scan.verified_pair](HP3D/CompactRowPair.lean) applies the
transfer to Dᵢⱼ + cᵢⱼ·δ minus the actual linear reward from L204.
This gives all 66 pair inequalities on the eleven coordinates
of A. Thus the three graph families, both pattern tests, and
the cubic bound apply together. Their conclusion is
[VertexA.meets](HP3D/CompactVertexA.lean), nonnegativity of

    C₀ + ∑_{i≤j} qᵢqⱼDᵢⱼ + ∑ᵢ pᵢ Lᵢ·δ + δᵀHδ.

The input requires a flow with the middle hypotheses for
[.164,.187] and v ≤ .005. The comparison of this exact
expression with Six.gap is the separate proposition
`VertexA.Transfer`. The theorem `VertexA.linked` shows that
the transfer suffices to finish this band in L204.

Regenerate the remaining two families using
`Lean/tools/compact_row_slope.py` and
`Lean/tools/compact_row_pair.py` after the L200 and L204
generators. The independent `Lean/tools/check_row_slope_pair.py`
recovered 135 nonzero slope forms and 65 nonzero pair forms
from the physical expansion and checked row indices, scales
and all 726 sets of multipliers. Run from HP3D with
`PYTHONPATH=.`.

### L207. Comparing cubics in the original flow variables

There are 780 observed counts. Every term has the form
\(w A(z)B(z)C(z)\) where two linear factors are supported on a
fixed set \(S\) of 25 counts. Constants are homogeneous, using
\(z_0=1\). For each ordered pair \(i,j\in S\) take the six
permutations of the factors. In each ordering multiply the
coefficient of \(i\) in the first factor by that of \(j\) in
the second and retain the third linear form. Add these linear
forms with weights \(w\) over all terms, giving \(R_{ij}\).
Include multiplicities even for coincident factors or indices.

Let \(y_i=z_i\) on \(S\) and \(y_i=3z_i\) elsewhere. Then

\[
  \sum_{i,j\in S}z_i z_j R_{ij}(y)=6\sum wA(z)B(z)C(z).
\]

Indeed each expanded monomial supported inside the set appears
six times. A monomial with a variable outside the set occurs
twice, since that variable must come last, and is tripled.
Equivalently \(C(y)=3C(z)-2C(z|_S)\), the identity used in
[Polar.six](HP3D/CompactPolarSlice.lean).

Each linear row is packed in signed integer digits. Its bound
is computed by the triangle inequality. If the packed integer
vanishes and the bound is strictly below half the digit base,
the old sign test applied to both signs proves all coefficients
zero. Thus [Polar.valid](HP3D/CompactPolarTest.lean) proves a
polynomial identity on arbitrary signed real vectors. Checking
the two supports is a separate premise. [PolarBase](HP3D/CompactPolarBase.lean)
and [PolarGrid](HP3D/CompactPolarGrid.lean) turn the indexed
cubic and the three sums over pairs, slopes and matrix entries
into this representation.

### L208. First unconditional small-match link

On band A the sheet estimate is a sum of 167 signed products
of sparse linear forms. [VertexA.physical_eval](HP3D/CompactVertexAPhysical.lean)
uses the run equations on both scans, in particular the
identities giving the counts of length exactly three and
exactly four, and proves this representation by ring arithmetic.

[VertexA.difference_eval](HP3D/CompactVertexAAlgebra.lean)
multiplies both expressions by a common positive denominator,
substitutes the masses and deviations, and identifies their
difference with the input of L207. All 625 ordered rows vanish
by kernel computation at width 234. So
[VertexA.exact_gap](HP3D/CompactVertexAComplete.lean) gives
equality even before imposing the extra .005 cap.
Combining with L206 yields `VertexA.complete`, which supplies
`Scan.bandA.link` with no remaining premise.

Reproduce from HP3D with `PYTHONPATH=.` and run
`Lean/tools/compact_polar.py` after the previous generators.
The independent `Lean/tools/check_polar.py` expands the 167
sheet products and 488 nonzero expansion products into ordinary
integer coefficients on sorted triples. All 2,985 nonzero
coefficients agree. It also checks four flows against the
independent physical product accounting and tests sensitivity
to sign, weight and column changes on a nonzero term. These
checks contribute no assumptions to Lean.

### L209. Two further expansions and the larger-match reduction

[VertexC.meets](HP3D/CompactVertexC.lean) and
[VertexD.meets](HP3D/CompactVertexD.lean) combine the respective
graph tables with the pattern and residual cubic tests.
The independent reconstructions in `check_compact_outer.py`
and `check_row_slope_pair.py` now include both bands, adding
1,430 support rows, 3,748,030 arc inequalities and 380
nonzero linear forms. Generation uses the L206 scripts.

[Pattern.lower](HP3D/CompactPatternBound.lean) gives one
reduction for all eight larger-match certificates. Use
\(\delta=\sum_r\alpha_r r\) with the seven capacity inequalities
already proved. Write \(A=T\delta\) for any list of linear
averages and take directions \(d_a\). The oriented pair bounds
have the form
\[
 b_i\cdot T r_j + b_j\cdot T r_i \le
 r_i^TH r_j+r_j^TH r_i.
\]
Multiplication by \(\alpha_i\alpha_j\) and summation in both
orders bounds \(\sum_i\alpha_i b_i\cdot A\) by
\(\delta^TH\delta\). Applying the individual prices to
\(r-\sum_a(Tr)_a d_a\) gives
\[
  \sum_a A_a L_i d_a+\sum_r\alpha_r e_{ri}\le L_i\delta.
\]
Sum with weights \(p_i\) of total one. This puts the pair and
individual prices into a single payment per pattern while
retaining the directional part. The two exact identities
`Shifted` and `Paid` express these terms in the new coordinates.
The graph inequality and numeric comparisons then combine by
`capacity_price`, and the cubic comparison finishes the bound.
These hypotheses still have to be supplied for each table.

[Pattern.first_band](HP3D/CompactPatternRestore.lean) also
undoes the extra column used only for the small-match argument
on band A. Since \(D_{10,10}=0\) and
\(p_{10}=10(\delta_3+\delta_4)\), deleting that column from
the triangle and adding \(10D_{i,10}\) to both indicated
columns of \(L\) preserves the full expression exactly.

### L210. Exact band C link and two more nonnegative expansions

[VertexC.complete](HP3D/CompactVertexCComplete.lean) uses L207
with 163 sheet products and 478 nonzero products in the priced
expansion. The integer width is 200. There is no eleventh
coordinate. The independent coefficient comparison found
2,985 nonzero coefficients and tested four physical flows.
[VertexE.meets](HP3D/CompactVertexE.lean) and
[VertexF.meets](HP3D/CompactVertexF.lean) extend nonnegativity
to two further expansions. Independent replay of the new
individual and pair rows checks 1,430 rows, 380 nonzero linear
forms and 3,748,030 arc inequalities. Use the L206 and L208
commands with the updated generators.

### L211. The shifted coordinates and possible averages

For the common group tables let \(U\) be the mean count of
runs followed by a matched long gap, \(B\) the mean loss of
group starts and \(J\) the portion of \(U\) from isolated runs.
The common group coordinates are \(A=(U,v-U,B)\).
Give the third entry zero direction and zero bonus. This is
the two-direction convention of GROUP_PRICES with an explicit
coordinate for the shared loss. For the isolated-run tables
use \(A=(U-J,v-U,B,J)\). From the two scans' slot identities,
\(0\le J\le U\le v\) and \(0\le B\le v\). Hence each entry
is between zero and \(1/20\). The proof and the explicit
maps and directions are in [PatternAverages](HP3D/CompactPatternAverages.lean).

Choose an axis \(a\) and lower endpoint \(l\) for the split.
Use the first ten masses, then \(q_{10+i}=20(A_i-l[i=a])\).
Since the first ten sum to one we can recover any linear
function of \(A\) by adding its value on \(l e_a\) to the
first ten coefficients and dividing the remaining coefficients
by twenty. [Coordinates.route_eval](HP3D/CompactPatternCoordinates.lean)
proves this identity. [PatternShift](HP3D/CompactPatternShift.lean)
adds these rows to the upper triangle of \(D\) and to the
individual price rows and folds the two orientations.
It proves both representations required in L209, allowing
an arbitrary affine individual price in the shifted basis.
[Pattern.close](HP3D/CompactPatternTable.lean) thus uses a
common test for all eight tables.

### L212. Valid factors and both group cubics on A

[PatternPrimary](HP3D/CompactPatternPrimary.lean) derives the
twelve affine factors by using the actual group count and
the upper price at \(x+v\). Offers 4, 8 and 32, with the two
run-count inequalities, give \(G\ge.164962+.1499v\).
[PatternFactors](HP3D/CompactPatternFactors.lean) proves the
remaining factors directly. In particular, the count of
length-one runs bounds the number of marked ones, and
the count of longer runs bounds \(U-J\). These follow from
the two nonnegative slack counts in each scan. Thus no
extra graph certificate is needed for these factors.

[BandBase](HP3D/CompactBandBase.lean) embeds the same pure
cubic into the extended coordinates. Only indices below ten
occur in its monomials. Multiply the weights and denominator
by the same positive integer. [BandFrame](HP3D/CompactBandFrame.lean)
reconstructs every common and shifted coordinate for evaluating
the factors. [FullA0Cube](HP3D/CompactFullA0Valid.lean) and
[FullA1Cube](HP3D/CompactFullA1Valid.lean) then apply the packed
cubic test after the 199 and 191 deductions respectively. This
proves both final cubic inequalities for the A split. The
pattern and graph inputs of the larger-match test are separate
obligations.

Run `Lean/tools/compact_band_cube.py` then
`Lean/tools/check_band_cube.py` with `PYTHONPATH=.` from HP3D.
The latter reads the integer tables, rebuilds the original
coefficients and all projected forms, verifies the weights of
every product and square and checks positivity on sorted triples.

### L213. Exact link for D and the sixth nonnegative expansion

[VertexD.complete](HP3D/CompactVertexDComplete.lean) closes the
third small-match band by the proof of L207 with digit width
210. It uses 163 sheet products and 478 nonzero terms in the
priced expansion. The independent comparison found 2,979 nonzero
coefficients and checked four flows. [VertexG.meets](HP3D/CompactVertexG.lean)
completes nonnegativity of the expansions. The independent
replay of G adds 715 rows, 1,874,015 arc inequalities and 190
nonzero linear forms. This finishes the six nonnegativity
proofs. The sheet comparisons are complete for A, C and D.

### L214. Three more cubics and the symmetric pair checker

The validity proofs for [C](HP3D/CompactFullCValid.lean),
[D below the loss split](HP3D/CompactFullD0Valid.lean) and
[D above the split](HP3D/CompactFullD1Valid.lean) use the
fourteen-coordinate version of L212. The independent replay
checks 311, 336 and 308 deductions, respectively. The D split
is on the mean loss, axis two. The C certificate uses the
whole interval for axis zero.

Here is the integer calculation for the pair supports. Write
\(u_i=c_i r_i\) for the integer row of pattern \(i\), where
\(c_i>0\). Store the average map as \(2T\), write the bonus
as \(b_i=B_i/10^{12}\), and store the sparse flow forms
\(M=(s\cdot10^{12})H\), with \(s=1762800000\). If
\(P_{ij}=B_i\cdot(2Tu_j)\), the packed expression is
\[
  2(u_i^TMu_j+u_j^TMu_i)-s(c_iP_{ij}+c_jP_{ji})z_0 .
\]
At unit mass this equals the right side of the symmetric
inequality of L209 minus its left side, multiplied by
\(2s\cdot10^{12}c_i c_j\). [Rate.certify](HP3D/CompactRatePair.lean)
uses the graph comparison to prove its sign. The
[block theorem](HP3D/CompactRateRows.lean) covers the upper
triangle by the four row ranges beginning at 0, 10, 21 and
35 and uses symmetry for the other orientation. The diagonal
retains both contributions. Actual graph data and the tests
connecting each of these rows to its data remain separate
proof obligations.

### L215. Fourth sheet comparison and sixth larger-match cubic

[VertexE.complete](HP3D/CompactVertexEComplete.lean) proves
the link on \(2/5\le G\le47/100\). The L207 identity compares
163 original products with 478 expansion terms at digit width
240. Independent expansion recovers 2,981 nonzero coefficients
and agrees on four physical flows. [FullECube.cubic](HP3D/CompactFullEValid.lean)
uses fourteen coordinates, including the isolated-run rate.
The proof subtracts 330 certified products or squares and
checks the remaining coefficients as in L212. Each subtracted
term is nonnegative by the frame inequalities and the sign of
a square. Reproduce the independent checks with
`PYTHONPATH=. python3.13 Lean/tools/check_polar.py` and
`PYTHONPATH=. python3.13 Lean/tools/check_band_cube.py`
from HP3D.

### L216. Fifth sheet comparison and seventh larger-match cubic

[VertexF.complete](HP3D/CompactVertexFComplete.lean) uses the
L207 identity for 157 physical sheet products, 478 expansion
terms and digit width 236. Independent multiplication finds
2,968 nonzero coefficients and agrees on four physical flows.
[FullFCube.cubic](HP3D/CompactFullFValid.lean) certifies the
fourteen-coordinate bound on \([.470,.550]\), including
340 deductions. The checks use the same commands as L215.

### L217. Individual prices and the pattern inequalities

For a pattern \(r=u/c\), let \(T\) be the average map and
\(d_a\) its associated directions. The integer expression
\(2u-\sum_a(2Tu)_a d_a\) equals \(2c\) times the residual
\(r^*=r-\sum_a(Tr)_a d_a\). In the three-direction system,
\(r^*_3+r^*_4=0\) since the first average is
\((r_3+r_4)/2\) and the first direction has both entries one.
Consequently the equal additions to columns 3 and 4 used
when restoring band A have zero contribution to the residual.
[Rate.restore_individual](HP3D/CompactRateResidual.lean) applies
this observation to the entire table.

Write \(X=tq\) for the integer forms of the shifted coordinates,
\(L'=10ta\cdot10^{12}L\), and \(E'=10^{13}E\) for the individual
fee vectors. The row
\[
 L'_i\cdot(2c r^*)-2ca X\cdot E'_{ir}
\]
is \(2cta\cdot10^{13}\) times the difference between the
residual price and the fee. [Rate.linear](HP3D/CompactRateLinear.lean)
proves the inequality by transferring the graph rows at this
positive scale. It covers all ten common masses and all 67
patterns, including the neutral pattern.

[Rate.receipt_real](HP3D/CompactRateReceipt.lean) multiplies
the two terms of the invoice by \(200\cdot10^{12}\). This
clears both the lower endpoint \(h/200\) and the factor
\(1/20\) of an extra coordinate. The diagonal takes one
contribution, each off-diagonal entry takes both orientations.
For raw rebate and capacity rows \(C,G\) at scale \(10^{12}\),
the remaining integer check is
\[
 200(u_{0:15}\cdot C-u_{15:22}\cdot G)
 \le c\,\mathrm{receipt}.
\]
[Rate.numeric and Rate.sign](HP3D/CompactRateNumeric.lean)
divide out the positive factors and separately require each
capacity price to be nonnegative. These are general transfer
lemmas. Each concrete table still needs its integer tests.

### L218. Exact larger-match comparison on A

[FullA.complete](HP3D/CompactFullAComplete.lean) proves the
original score comparison on \([.164,.187]\) for
\(1/200\le v\le1/20\) in the remaining domain. The two
[lower](HP3D/CompactFullA0Close.lean) and
[upper](HP3D/CompactFullA1Close.lean) tables meet at the
followed rate \(3/200\). Both include that endpoint.

Here is the last transfer from integer graph tests. Use a
positive common multiple \(M\) to place both matrices at
scale \(10^{12}M\). [Rate.replaceCols_ok](HP3D/CompactRateCells.lean)
adds the restored columns at this scale. For each of the
first ten rows, take the inner products of that linear row
with the direction vectors. Multiply the resulting coefficients
by the matrix \(200\,\mathrm{represent}\) and add 200 times
the upper triangle of the common matrix in the first ten
columns. Add the transpose only off the diagonal, with missing
rows set to zero. [Rate.shifted_ok](HP3D/CompactRateMoved.lean)
gives exactly \(200\cdot10^{12}M D'\). The factor of 200
accounts for the shift and the three or four extra coordinates.

At this scale [Rate.graph](HP3D/CompactRateGraph.lean)
adds the deviation rebates, subtracts the seven capacity
charges and subtracts the reward of the cubic. It certifies
the result by graph potentials and nonnegative combinations
of the 41 common slacks and two bounds on the chosen axis.
The capacity terms have already been included, so these
seven terms are excluded from the slack list. The second
inequality in THREE_QUARTERS follows from L217. The common
pattern combination cancels the rebates and the run bounds
pay for the capacity terms. Apply the cubic and use the
exact identity of L207 to return to the score.

The common graph data for A cover 2,278 unordered pairs
and 670 individual rows. Each of the two shifted tables
adds 91 rows, 6,097 pattern comparisons and 637 capacity
signs. The separate checks reconstruct all prices from
the physical patterns, undo the affine shifts and replay
8,203,730 potential inequalities on the original arcs.
The upper and lower tables use the same pair and individual
graph data. Lean checks their payments independently.

Run from HP3D after generating the small-match data and cubics.

```sh
export PYTHONPATH=.
for part in supports pair linear numeric graph end close
do
  python3.13 Lean/tools/compact_full_$part.py
done
for part in supports prices graph
do
  python3.13 Lean/tools/check_full_$part.py
done
cd Lean
LEAN_NUM_THREADS=2 lake build HP3D.CompactFullAComplete
```

### L219. All small-match bands and all eight cubics

[VertexG.complete](HP3D/CompactVertexGComplete.lean) closes
the last sheet comparison. The L207 calculation uses width
246, 157 sheet products and 478 terms. Independent expansion
has 2,968 nonzero coefficients and checks four physical flows.
[Scan.complete](HP3D/CompactScanAbove.lean) supplies all six
links. The proof of Scan.covered now applies for \(v\le1/200\)
without another certificate. [FullGCube.cubic](HP3D/CompactFullGValid.lean)
adds the last 295 deductions, bringing the total to 2,310
across all eight larger-match cubics.

### L220. Exact larger-match comparison on C

[FullC.complete](HP3D/CompactFullCComplete.lean) uses the
fourteen-coordinate form of L218. The fourth extra coordinate
is the isolated rate. The first is the followed rate less that
isolated rate. Both are nonnegative by Pattern.limits. There
is no internal split. Independent replay includes 2,948 common
graph rows and 105 final rows, or 8,001,913 arc inequalities,
and 7,035 pattern bounds with 735 capacity signs. Regenerate
and check as for L218, building HP3D.CompactFullCComplete.

[Scan.after_ac](HP3D/CompactScanAbove.lean) first separates
the small-match case. For larger matches, A covers the lower
side of the excluded middle interval, and C covers its upper
side through .350. The overlap starts at .325, so no limiting
argument at .335 or .350 is needed. The remaining comparison
is Scan.Above (.350).

### L221. Exact larger-match comparison on D

[FullD.complete](HP3D/CompactFullDComplete.lean) closes both
halves of the mean loss split on \([.350,.400]\). Here the
individual prices are vectors, so shifting the loss changes
the first ten entries of each vector by \(20\ell E_{12}\).
This is valid because the first ten masses sum to one. The
new coordinate \(20(B-\ell)\) then gives exactly the original
loss term when evaluated. Each half checks its own vector
entries against the common 670 individual supports, with
the same 2,278 pair bounds. [Scan.after_acd](HP3D/CompactScanThroughD.lean)
uses this score through .400, including the endpoint.

Reproduce with the L218 commands and build
HP3D.CompactScanThroughD. The independent replay includes
8,277,118 arc inequalities, 14,070 pattern comparisons
and 1,470 sign checks.

### L222. Exact larger-match comparison on E

[FullE.complete](HP3D/CompactFullEComplete.lean) covers
\([.400,.470]\) with the same four-rate argument as L220.
The proof uses the E linear forms and the exact E expansion
throughout. [Scan.after_acde](HP3D/CompactScanThroughE.lean)
instantiates the comparison at .470 as well.

Reproduce with the L218 commands and build
HP3D.CompactScanThroughE. The independent replay includes
8,001,913 arc inequalities, 7,035 pattern comparisons
and 735 capacity signs.

### L223. Exact larger-match comparison on F

[FullF.complete](HP3D/CompactFullFComplete.lean) uses all 14 coordinates
with the L220 endpoint and potential proof. The two terminal prices
pay their patterns throughout F. Consequently
[Scan.after_acdef](HP3D/CompactScanThroughF.lean) leaves only the
open interval (.550,.612) of the larger-match comparison.

Reproduce with the L218 commands and build
HP3D.CompactScanThroughF. The independent replay includes
8,001,913 arc inequalities, 7,035 pattern comparisons
and 735 capacity signs.

### L224. Exact larger-match comparison on G

[FullG.complete](HP3D/CompactFullGComplete.lean) uses the
13-coordinate endpoint comparison on [.550,.612]. Its 91 final
rows and the earlier comparisons cover the last interval left by
L223. The strict outer bounds on G make further intervals unnecessary.

[Scan.after_acdefg](HP3D/CompactScanThroughG.lean) now proves
the target from just the two basic and six affine strip hypotheses.
All circulation, polynomial, and pattern inequalities used in this
implication are discharged in the kernel. Across the larger-match
tables the six common blocks have 17,688 rows, to which the eight
final tables add 798. Thus there are 48,451,806 arc inequalities
and 53,466 pattern comparisons with 5,586 sign checks.

Reproduce with the L218 commands and build
HP3D.CompactScanThroughG. The independent replay includes
7,965,219 arc inequalities, 6,097 pattern comparisons
and 637 capacity signs on G.

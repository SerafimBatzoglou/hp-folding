# From the graph to weighted H runs

This is the common comparison in [AVAILABILITY](../AVAILABILITY.md),
[FOURTH_RUN](../FOURTH_RUN.md) and [LOW_MATCH](LOW_MATCH.md).
Lean has checked all the weighted inequalities. The remaining input
is to prove the layout prices by construction.

## What a cut does

For the gap segment of length \(h\), temporarily include the next H.
There are \(h+1\) H residues. [RunSizes](HP3D/RunSizes.lean) reads a
zero by increasing the length of the current H run. A positive gap
outputs that length and resets it to one. Output the last length
even at the sentinel. Thus the sum of the lengths is \(h+1\), and
the number of outputs is \(g+1\). Subtracting one per output and
one more for each nonsingleton leaves exactly the sum of
\((m-2)_+\).

Counting the runs satisfying **any** Boolean predicate on their
length agrees with counting completions in the original string to
within two. Only the first run length and the final sentinel can
differ. For a streak, the memory bit is initially on. On seeing a
nonsingleton, issue a request if the bit is on and this is HH,
then set it to true exactly for runs longer than HH. The effect of
changing the bit ends with the first nonsingleton.
[RunStreaks](HP3D/RunStreaks.lean) bounds the absolute discrepancy,
including the sentinel, by three.

[RunRates](HP3D/RunRates.lean) identifies these whole-string events
with the same history windows that feed the graph. In the limit the
rates of nonsingletons, runs of size at least three and runs of size
at least four are \(R,R-Y,d\). Requests have rate \(F\). The sum of
excesses divided by \(h\) tends to \(1-G-R\).

## Testing individual generators

In [RunPrices](HP3D/RunPrices.lean) a price assigns a number to
each of three external generators weighted by \(G,R-F,F\), and
one number to each H run of length \(m\ge3\). Add the three
weighted numbers to the sum over actual long runs divided by
the sample H count. The statement that a price pays \(a\) means
this expression converges to \(a\). Taking sums, differences and
scalar multiples preserves payment. Pointwise order implies
order of payments since all generator weights are nonnegative.
This argument compares the entire finite sums before passing
to the limit. It avoids interchanging a limit and an infinite sum.

[RunBasis](HP3D/RunBasis.lean) builds the constant 1 from \(G,R\)
and the excess mass. It proves the general six-parameter return
price formula in the same units as the affine offers.

## Choosing a band and applying the certificate

Write \(n=\max(2,\lceil m/3\rceil)\) for \(m\ge3\). Both \(n\)
and \(\min(3,n)\) are between zero and \(2(m-2)\).
[RunSupply](HP3D/RunSupply.lean) proves the corresponding normalized
sums have limits \(\chi,C\) with \(0\le C\le\chi\).
Choose \(1000(\chi-C)/\chi\) in thousandths, using zero if
\(\chi=0\). Every interval containing this number gives the two
availability inequalities, even when both moments are zero.

[RunComparison](HP3D/RunComparison.lean) proves the five charges
are nonnegative. The last three follow from \(G\ge R,\ F\le Y\)
and \(F\le R-Y\). Suppose each layout in a nonempty list of
positive weights has a payment at most \(Q\), yet the desired
price pays strictly more than \(Q\). The weighted sum of the
layout prices minus the desired price for each would have
strictly negative payment. If 1000 times that sum dominates
the charges on every generator, its payment is nonnegative,
a contradiction. This is the theorem `HP3D.Profile.Runs.certify`.

## Shortening the unbounded comparison

[DepthPrice](HP3D/DepthPrice.lean) defines the variable-depth integer
menu in [VARIABLE_SLAB](../VARIABLE_SLAB.md), Section 2. Prices are
in units of \(1/131072\). Set
\[
 c=(10k-3)65536-16(L^2+S_0^2)-15P^2-24S_1^2,\qquad
 d=\lfloor c/k\rfloor,\quad b=393216+3840P-1024L.
\]
For all twelve keys Lean checks \(131072\le d\) and \(0\le b\le d\).
If \(m\ge1024\), take \(n=\lfloor m/k\rfloor\) columns. There are
at least 50 columns. All \(r=m-kn\le k-1\le19\) remaining sites
fit as rises, even on an odd number of columns. Use no cuts or
holes. The choice earns at least \(cn+br-131072\). Hence
\[
 V(m)\ge d(m+1-k)+b(k-1)-131072
\]
in integer units. Indeed replace \(c\) by \(dk\) and use the worst
possible remainder \(k-1\) in \(dm+(b-d)r\).
[DepthTail](HP3D/DepthTail.lean) proves the choice is in the menu,
the bound is valid, and the increase of this lower estimate over
three steps is \(3d\). The verification of physical walks earning
the menu prices is separate.

This cuts the number of finite run lengths from 7,798 to 1,021
per record. [RunField](HP3D/RunField.lean) uses lanes 0 through 2
for the external generators, 3 through 1023 for actual lengths,
1024 through 1026 for the start of the three tails and 1027 for
the common three-step increment. The strip maximum already equals
\(134(m-190)\) throughout the tail. The short-run indicators
vanish or are constant, the number of columns increases by one
and the number of cuts stays the same. The common increment rule
holds under every integer linear combination.

## Signed arithmetic in the kernel

[WideDigits](HP3D/WideDigits.lean) and [WideLinear](HP3D/WideLinear.lean)
prove a general check for many inequalities with a shared linear
expression. Pack lane \(i\) with weight \(2^{(k+1)i}\). Evaluate
the whole integer expression on these packed inputs. Calculate a
separate bound on the absolute values using the triangle inequality.
Require this bound to be strictly below \(2^k\). Adding one marker
\(2^k\) per lane now yields digits between zero and \(2^{k+1}-1\),
so no carry or borrow affects their interpretation. The bit at
position \(k+(k+1)i\) is set exactly for a nonnegative answer.
One bitwise intersection checks all lanes.

[WideColumn](HP3D/WideColumn.lean) requires every cached digit
to equal its defining formula and satisfy the declared bound.
It also checks that repacking returns the original integer.
[RunColumns](HP3D/RunColumns.lean) and [DepthTable](HP3D/DepthTable.lean)
cache twelve columns each. [RunLinear](HP3D/RunLinear.lean) combines
the column equalities with the sign test and the induction for all
lengths. The resulting theorem is applicable to any integer linear
formula over these fields. It still requires a successful sign test
for the particular formula.

To regenerate and separately test the columns, run from Lean

```sh
python3 tools/make_depth.py
python3 tools/make_run_columns.py
python3 tools/check_depth.py
```

The independent Python audit checks the variable price samples
against geometric recomputation and all 621 rows against the shorter
range. The residual minima after division by weight, in billionths
rounded down, are 4184 for G and for the lesser group test, 4183
for finite runs, 25639663 for the tail starts and 75263 for the
three-step differences. This is a diagnostic. Only successful
kernel tests can discharge Lean obligations.

## From the 621 rows to offers

[RunCurrency](HP3D/RunCurrency.lean) uses a common integer unit
of \(1/2048000000\) contact. Divide a signed formula by this
denominator to read its price. The six-parameter line and the two
band fees plus three count fees give exactly the functions above
on every valid generator. [RunBids](HP3D/RunBids.lean) encodes the
five sources of lower bounds listed in AVAILABILITY §3. For
the six-layer formula take \(x=u/64,y=v/64\) and measure both
return prices in millionths. The twice-mark term is \(2b-2+q\)
on long runs. The other generators have zero cuts and marks.

For one row with prescribed line \(f\), bids \(p_j\), positive
weights \(w_j\) and combined fee \(c\) in thousandths, test

\[
          1000\sum_j w_j(p_j-f)-c\ \ge\ 0.
\]

There must be at least one bid. On a band containing the actual
ratio, the weighted price differences cannot all have strictly
negative limits, by the fee comparison. [RunBands](HP3D/RunBands.lean)
proves that the recursive check of endpoints covers the entire
closed interval including both ends. [RunQuotes](HP3D/RunQuotes.lean)
checks 23 such lists of 27 intervals, 638,388 lanes including the
three-step increments. Regenerate it with `python3 tools/make_bands.py`
in Lean. No generated equality is assumed. The kernel checks each
list and its intended six-parameter conclusion separately.

[RunLayouts](HP3D/RunLayouts.lean) collects offers 8–18, 21–31,
and the extra low-match line. The skew, steep and strip bids also
imply 4, 1 and 2 directly, by dropping the nonnegative run bonus
for 2. The remaining hypothesis `Physical menu L` asks for achieved
prices for the three basic layouts, twelve variable depths and
the six-layer layout with the 43 listed triples of band endpoint
and prices. The numerical argument does not prove this hypothesis.

## Positive returns

[ReturnTable](HP3D/ReturnTable.lean) defines the maximum payment
of [POSITIVE_RETURNS](../POSITIVE_RETURNS.md) §2. Each side carries
the number of consecutive free pairs and the triple bit on the
nearest row. For short joins use the corresponding orientation
of that triple. Payment is monotone in all four inputs and at most
\(4k\) for \(k\) intervening runs, by
[ReturnOrder](HP3D/ReturnOrder.lean).

For \(k\ge17\), increasing \(k\) by two increases the payment by
at least one on the union of three events. These are two available
pairs backward, one backward and three forward, or four forward.
Indeed the tube then covers every constant payment and each
eligible nested option grows by one. Off the union only the
unchanged short payment is relevant. This is a pointwise argument.

[ReturnMean](HP3D/ReturnMean.lean) recursively conditions on the
next free pair. The nearest row splits into failure, pair only
and triple, with integer weights \(3000-3l,3l-b,b\) where
\(b=(4l-1000)_+\). After that only the pair indicator matters.
A failure multiplies by the full weight of every unused row.
The denominator on the two sides together is \(3000^{14}\).
[ReturnPrices](HP3D/ReturnPrices.lean) checks all 43 menu entries
in eleven kernel reductions. These test the 18 initial sizes,
both directions, both HH bits and the mass of the growth event.
The latter covers twice the per-run rate, so induction covers all
larger sizes. The full check is 3,096 size and direction tests
plus 43 growth tests. No floating point estimates enter.

[ReturnTrials](HP3D/ReturnTrials.lean) equates the integer total
to the scaled real expectation. [ReturnBounds](HP3D/ReturnBounds.lean)
and [ReturnLoss](HP3D/ReturnLoss.lean) allow unequal rates.
For a continuation with means \(x\le y\le z\) in \([0,M]\)
after failure, pair only and triple, the mean is
\(x+a(y-x)+b(z-y)\) at pair and triple probabilities \(a,b\).
If each probability is short by at most \(\delta\), the loss
is at most \(\delta(z-x)\le\delta M\). A common continuation
error is added just once since branch probabilities sum to one.
Induction over the fourteen rows gives a loss at most \(56k\delta\).
[ReturnCredit](HP3D/ReturnCredit.lean) therefore proves
\[
  (vk+w[{\rm HH}])/10^6 \le \text{actual independent mean}+56k\delta.
\]
The hypotheses are lower bounds on pair and triple frequencies
on the tested rows. Relating these frequencies to physical rows
and realizing the table by nonintersecting walks are separate steps.

## Uniform estimates on subintervals

[Interior](HP3D/Interior.lean) uses the aligned pieces of length
\(m\) in a sample with parameter \(n\). For a window of \(l\)
gaps, apply the aligned estimate on \(\lfloor l/m\rfloor\) pieces
starting at the preceding grid point. Moving the start changes
a Boolean count by at most \(m\), and the remainder costs at most
\(m\) more. Thus for every fixed positive \(\delta\), eventually
every window simultaneously has count within \(2m+\delta l\)
of \(l\) times the limiting rate. This includes all shifts
chosen after observing the string.

[Regular](HP3D/Regular.lean) and [RegularRates](HP3D/RegularRates.lean)
allow a fixed multiple of \(m\) per window. These bounds persist
under finite signed linear combinations and bounded counting
discrepancies. Since \(n\) tends to infinity the relative error
tends to zero uniformly on windows of length at least \(nm\).
The whole sample yields the same limit.

[RegularPrices](HP3D/RegularPrices.lean) handles *every* run
price with a three-step affine tail starting by 1024. If the
three-step difference is \(d\), subtract \(d(k-2)_+/3\)
from the price for a run of length \(k\), using zero price at
1 and 2. The remainder has just 1027 possible keys. Each key
is a Boolean run count and the subtracted term is a multiple
of the excess mass. [RegularBids](HP3D/RegularBids.lean)
adds the three external generators using the finite counts of
positive gaps, nonsingletons and HH streaks. A bid is earned
exactly when this sum per H is eventually at most \(Q+\delta\)
for each \(\delta>0\).

There is an additional simplification for a hypothetical bad limit.
The signed bound and offer 33 already imply the band inequality
in [LimitingScore](HP3D/LimitingScore.lean). With \(R\le G\)
it gives \(1-G-R>1/14\). Each column accounts for
at most three units of excess, so
\(\chi\ge (1-G-R)/3>1/42\). In particular the zero-density
case is impossible. [RegularSupply](HP3D/RegularSupply.lean)
gives at least one emitted column per 50 gaps on all long
subsegments. For a run contributing \(u\) columns there are
\((u-3)_+\) free pair slots and \((u-4)_+\) triple slots.
The first is the full count less its truncation at three.
Three times the second is at least four times the first minus
\(u\). Thus [RegularFree](HP3D/RegularFree.lean) obtains both
required lower frequencies up to an arbitrarily small common
error on every long subsegment in gap coordinates. Passing
to windows indexed by columns requires control of the two cut
runs, and the physical implementation still needs the path proofs.

## One choice of shifts

[ReturnProbe](HP3D/ReturnProbe.lean) indexes the tests on each
side by the physical target rows. A test sees the shift of
one row. The triple test on the first row must imply the pair
test there. [ReturnSplit](HP3D/ReturnSplit.lean) splits the
three outcomes without any independence assumption between the
two tests. If the respective continuations are \(f,g,h\), the
value is
\[
    f + [\text{pair}](g-f) + [\text{triple}](h-g).
\]
Each continuation is invariant under changing just this row.
Swapping the shift with a fresh coordinate in the finite uniform
sum therefore factors both products.

[ReturnIndependent](HP3D/ReturnIndependent.lean) repeats this
argument to the first failure or the cap. Distinct row indices
ensure that every continuation is invariant as required.
[ReturnOffsets](HP3D/ReturnOffsets.lean) applies it to both
sides and then averages over the source shift. The queried
columns may depend on that source shift. The hypotheses require
distinct rows for this one join, including its source.

[ReturnBoard](HP3D/ReturnBoard.lean) sums the result over any
finite set of joins. Add the expected transverse payment as
well. Some single assignment earns at least the sum of the
lower bounds less \(56\delta\sum k\). Different joins can
depend on the same rows. This is an existence proof inside the
lower bound, sufficient because the polynomial-time search has
already been verified separately.

## From gap windows to column windows

Let \(W\) be the number of columns. Concatenating two gap words
merges just the final and initial H runs of lengths \(x\) and
\(1+y\) into one of length \(x+y\). The common H occurs only
once. If \(w\) gives the width of one run (zero below 3), then
\(m-2\le 3w(m)\le m+3\).
[ColumnCuts](HP3D/ColumnCuts.lean) proves that the total width
changes by between \(-3\) and \(2\). The number of slots for
\(k\) consecutive free columns drops by at most three.

Fix a window \([x,x+s)\) of columns. Cut at the first gap prefixes
whose widths reach \(x,x+s\), respectively. A single gap raises
the width by at most two, so each overshoot is at most one.
[ColumnMask](HP3D/ColumnMask.lean) bounds the number of hits in
a prefix using only the number \((w-k-1)_+\) of successes per
run. [ColumnWindow](HP3D/ColumnWindow.lean) gives a gap segment
of length at least \(s-3\) and width between \(s-3\) and \(s+4\).
Its slot count exceeds the actual window's hits by at most \(k+5\).
The cuts work for both tests. [ColumnFrequency](HP3D/ColumnFrequency.lean)
absorbs these constants into any positive error by using \(s\ge2nm\).
In particular this only changes the shift length by a constant
factor relative to the first choice of scales.

[ColumnTests](HP3D/ColumnTests.lean) marks the pair at \(i,i+1\)
when both indices are strictly internal. It tests a third column
at either \(i-1\) or \(i+2\) with the same condition.
[ColumnOffsets](HP3D/ColumnOffsets.lean) proves that all bijective
orders of the offsets give the exact same hit fraction.
[ColumnReturns](HP3D/ColumnReturns.lean) gives the summed return
guarantee for any board in the sample with its tests on complete
windows. A physical layout must still supply those windows and
account for boundary joins separately.

## Reservations for the selected routes

[ReturnChoice](HP3D/ReturnChoice.lean) expands every branch
of the scalar maximum into an eligible route with that exact
quoted payment. [ReturnGuard](HP3D/ReturnGuard.lean) proves
that every lower row index before the stopping count passed
its pair test. For the reach declared by each route it checks

* backward reach at most two, or at least four further tested
  rows beyond the backward reach,
* forward reach at most four, and if positive at least two
  further tested rows beyond that reach.

[ReturnReserve](HP3D/ReturnReserve.lean) turns the observed
shift assignment into a reservation on the two source columns.
Each of those columns is blocked at the source and free out
to the successful test counts, provided the Boolean tests are
accurate. [ReturnSeparation](HP3D/ReturnSeparation.lean) proves
that any family of such reservations is pairwise disjoint when
same-row source pairs are disjoint. Indeed, at a common
abscissa on different source rows the positive source distance
exceeds both inward test counts. If the lower reservation has
no forward reach the upper one cannot reach it. Otherwise,
if the upper reaches backward by at most two, use the two
extra rows tested by the lower. For a greater backward reach
use the four extra rows tested by the upper. In every case
the sum of the inward reaches is strictly less than the source
distance. This excludes intersections throughout the reserved
columns, at every level. Each route still needs an actual walk
inside its declared reservation with the quoted payment.

## Contour, Pair and Front

All coordinates here are the normalized ones on one face.
Use endpoint levels \(p,q\) in \(0,1,2\), one less than the
column depths in the paper. [ReturnRails](HP3D/ReturnRails.lean)
and [ReturnContour](HP3D/ReturnContour.lean) give the fallback
when their absolute difference is at most one. Raise the lower
endpoint by one if necessary and use the parallel rays. Both
parities work and the bound is six straight segments.

For four or more intervening runs there are at least five positive
gaps between the endpoints. Split after two positive gaps and
then one more. The H's at the two split points are at least
four steps from the respective endpoints and at least two
steps apart. [ReturnSelection](HP3D/ReturnSelection.lean) proves
this even when omitted runs have arbitrary length.

For the backward route send the selected pair to \((x,3,-1)\)
for \(x=0,1\), and for the forward route to \((x,3,1)\).
[ReturnArms](HP3D/ReturnArms.lean) climbs to level two or three,
respectively, and uses outward rays on the two near rows.
[ReturnMiddle](HP3D/ReturnMiddle.lean) connects the selected H's
using the next row outward. For a single intervening bead the
diagonals are opposite, requiring \((1,3,-2)\) or \((0,3,2)\).
[ReturnPlaced](HP3D/ReturnPlaced.lean) proves simplicity, all
nearest-neighbor steps, the selected visits and the total bound
of 23 straight segments.

[ReturnDonors](HP3D/ReturnDonors.lean) checks three donor edges
backward and five forward, plus one for the third column when
available. Include the edge between the selected sites. The
geometric volume increment in the presence of the donor set is
at least twice the quote, four or six plus the extra bit.
The two selected sites are separated on the chain. Integration
with the remaining H sites and backbone deductions is still
required for the whole-layout score.

## Short requests

[ShortDirection](HP3D/ShortDirection.lean) chooses the direction
before the row shifts. The input specifies whether the intervening
string contains HH. [ShortDonors](HP3D/ShortDonors.lean) counts
only contacts to neighboring retained columns. Every credited H
is at least two chain steps inside the join. In particular the
HH edge itself is excluded.

A shallow endpoint at level zero with H two steps in requests
the positive side. Raise both ends to level two and fit the
remaining length across the shelf. The shortest case with two
zero-level endpoints uses a descending diagonal. The H at level
two earns two contacts and at least three if the extra column
is free. [ShortShelf](HP3D/ShortShelf.lean) and
[ShortFront](HP3D/ShortFront.lean) verify both geometries.

Otherwise every intervening H has enough room on each flank
to reach the backward head. For HH take a direct step between
the two heads, earning three donor contacts and a fourth with
the extra column. With isolated H's take the first one on the
left head and the immediately following bead on the right head.
This earns two and is always possible with two or more runs.
For a single run, if there is room only before the H, instead
put it at the right head for one. [ShortBack](HP3D/ShortBack.lean)
proves these paths. If both flanks are tight, rise at the left
to level three for that H, cross diagonally to level two and
descend. This earns one on a positive request.

[ShortPayment](HP3D/ShortPayment.lean) combines the cases
through three intervening runs, with the contour on failure.
The short options in larger joins use the same direction theorem.

## Overlapping triples in a tube

[TubeBounds](HP3D/TubeBounds.lean) gives a shortcut to the
height bound in [OVERLAP_TUBE](../OVERLAP_TUBE.md). Along any
\(n\)-step FCC walk from height \(x\) to height \(y\), the
height \(r\) at step \(i\) is at most both \(x+i\) and \(y+n-i\).
Consequently \(2r\le x+y+n\). This applies to the existing
unbounded ladder lemma, with no need to reopen its parity cases.

Use rails \(z=0,-2\) and set \(s=[z=0]\). For a triple with
positive P gaps \(a\le b\), start at \((y,z)\) on a fixed
\(X\) plane and put the middle H at \((y+s,-1)\). This earns
one contact. A parallel ladder on the two rails realizes the
first \(a+1\) steps. The height bound just proved gives at most
\(y+a\), because \(s\le a\). Step over to the opposite extreme
rail and rise straight through \(b\) more steps. The two parts
share only the middle H. If \(s=1\) the starting and ending
levels contain only their respective tips. This is proved in
[TubeLadder](HP3D/TubeLadder.lean) and [TubeRise](HP3D/TubeRise.lean).
[TubeTriple](HP3D/TubeTriple.lean) deals with the other order
by reversing and reflecting centrally. Reflection negates the
step vectors and preserves the number of straight segments.

[TubeVolume](HP3D/TubeVolume.lean) proves that volumes of sets
meeting at most at one site give a lower bound on their union's
volume. [TubeArm](HP3D/TubeArm.lean) concatenates any list of
these triples. Since the orientation switches, one of any two
adjacent triples has a clean common level. The resulting arm
earns at least one geometric edge per triple and uses at most
ten straight segments per triple. All gaps in these triples
are positive, so those edges join nonconsecutive H's.

## Exact closure

[TubePlan](HP3D/TubePlan.lean) proves the crossing test for a
nonempty list of triples when neither initial tip exceeds the
entire opposing arm. At the first triple, compare the next left
level with the level reached by the right suffix. If they have
crossed, use this triple. Otherwise advance the left arm and
apply the test to the shorter list. The inequalities ensure
the process cannot exhaust the list. If the omitted triple has
gaps \(a,b\), its tips are separated by \(a+b+2\) steps.
The height difference \(\Delta\) is at most
\(\max(a,b)+[z_{\rm low}=0]\). After subtracting \(\Delta\)
at least two steps remain. With just two the lower rail is
zero and the height difference is at least two. With three
the heights differ.

[TubeHigh](HP3D/TubeHigh.lean) closes equal heights. A common
rail permits a ladder, and four or more steps suffice across
different rails using a ladder one level higher on the middle
rail. [TubeLow](HP3D/TubeLow.lean) handles the short cases by
stopping the rise one level early. Cross the last two rails
at the upper level. With one fewer bead, take the diagonal
from the lower tip to the middle rail there.
[TubeClose](HP3D/TubeClose.lean) gives a wire with at most
ten straight segments in either order. On each plane it
meets the arm's levels only at its tip.

## Complete six-line tube

[TubePicks.isolated](HP3D/TubePicks.lean) takes \(k\) designated
positions at least two indices apart in a path of \(n+1\ge2\)
beads. Every designated position must pass a predicate, for
example being H. On either extreme rail it joins the two
specified first-level sites by a simple \(n\)-step path inside
the tube. A subset of the predicate's sites has geometric volume
at least \(2p\), where \(p=\lfloor(k-3)_+/2\rfloor\). The
construction uses at most \(12+10p\) straight segments.

For \(k<5\) use a ladder. Otherwise use the largest odd prefix
of the representatives. Encode them in successive pairs of
positive gaps. [TubeSplit](HP3D/TubeSplit.lean) transports their
labels to a prefix and a reversed suffix.
[TubePaint](HP3D/TubePaint.lean) pastes walks with specified
eligible positions, adding credits because the only possible
overlap is one shared site. [TubeWing](HP3D/TubeWing.lean)
attaches the straight tails and checks separation from the
closing wire. [TubeWhole](HP3D/TubeWhole.lean) omits one
crossing triple as above. If one initial tip would exceed
the opposing arm, omit the triple nearest that end. Take only
the first bead on the longer side. Its initial tail already
covers the height difference to the other tip, leaving at
least four steps from the omitted gaps. Reversal handles the
other imbalance. The use of the actual first and last beads
at level one allows subsequent translations without imposing
an extra condition on the two adjacent exterior beads.

## Placing representatives and combining payments

[LongPicks](HP3D/LongPicks.lean) selects one H for each
internal run by cutting just after each positive gap except
the last. The representatives are separated from one another
and from both endpoints by at least two steps.
[LongCrop](HP3D/LongCrop.lean) removes up to three steps from
either end. At most one representative is lost on each end,
and the proof retains its index for charging. One can also
reserve the first and last remaining representatives and apply
the tube to those strictly between them.

[LongPrize](HP3D/LongPrize.lean) measures a payment by the
volume of chosen internal sites plus twice their links to a
fixed donor set. Concatenating adds payments if the two
walks meet only at their shared tip and at least one path
excludes the tip from credit. [LongWrap](HP3D/LongWrap.lean)
uses this to enclose a strictly internal payment between two
paid ascents. Translation preserves the tube payment and
step list. [LongFrame](HP3D/LongFrame.lean) enters and leaves
the translated tube by one step each. The two endpoints can
earn an additional payment since simplicity and strict
interiority keep them disjoint from the credited tube sites.

## All five long returns

[LongShape](HP3D/LongShape.lean) checks both entry edges for
Down, Center, Up, Nested and Deep, respectively translating the
tube in \(Y,Z\) by \((2,0),(3,1),(2,2),(3,-2),(2,4)\).
[LongDouble](HP3D/LongDouble.lean) adds the two selected H's
and their flanks for Nested and Deep. The pair and its donor
edges pay four or six, respectively, plus the optional third
column. [LongClimb](HP3D/LongClimb.lean) constructs both
ascents. A representative at step two or three on the climb
always touches its own column's level-two donor, including
Center's diagonal at level three.
[LongBounds](HP3D/LongBounds.lean) proves the paths stay in
the guarded columns and meet the climbs only at their tips.

[LongPaths](HP3D/LongPaths.lean) combines the payments. With
\(k\ge 7\) internal runs, the three direct routes earn
\(\lfloor(k-3)/2\rfloor\), even though the price table only
calls them from thirteen. The two paired routes earn their
pair payment plus \(\lfloor(k-5)/2\rfloor\).
Each consumed representative costs at most one of these
credits and earns one on the climb. The full path uses at
most \(30+10k\) straight segments. The witness set stays
inside separated internal H positions, so none of its
internal edges is a covalent bond.

## From the price table to a physical join

For a gap list \(w\) with polar beads immediately inside both
ends, [ReturnSlots](HP3D/ReturnSlots.lean) indexes the
\(|w|-g(w)\) zero gaps by their left bead. Both ends of
every such bond are internal. [ReturnCovalent](HP3D/ReturnCovalent.lean)
orients them by chain order, using simplicity to count them
once. Neither orientation can occur among a separated set
of representative sites. Thus their double count can be added
to the paid volume. Short paths claim donor links only and
need no separation among the claimed residues.

In [ReturnDelivery](HP3D/ReturnDelivery.lean) each path
therefore gives a simple walk, an internal set \(B\) of
witnessed H sites and a donor set \(D\) with
\[
  \operatorname{volume}(B) + 2\operatorname{links}(B,D)
     \ \ge\ 2(|w|-g(w)+\text{quote}).
\]
This restores exactly the part of the global chain-edge
subtraction that belongs to an omitted stretch.
[ReturnRealized](HP3D/ReturnRealized.lean) chooses a short
direction before observing shifts, and certifies **every**
allowed route for every subsequent observation, with at most
\(30+10k\) straight segments per join.

[ReturnStock](HP3D/ReturnStock.lean) checks every donor against
the row tests. The additional positive-side column is at
\(X=-1\) for fewer than four runs and \(X=2\) thereafter.
[ReturnPhysical](HP3D/ReturnPhysical.lean) proves the actual
reservation realizes its table value in normalized coordinates,
given accurate pair and extra-column tests. Realizing these
tests on whole rows and combining the payments are still needed.

## Combining returns with shared donors

[ReturnAssembly](HP3D/ReturnAssembly.lean) distinguishes retained
sites \(A\), paid sites \(B\) internal to the path, and required
donors \(D\). The first two sets are disjoint witnessed H sites.
The payment is bounded by the geometric edge count on \(B\)
plus links from \(B\) to \(D\). When \(D\subseteq A\), this
payment adds to the retained site's own geometric count by
the volume union identity.

[ReturnCombine](HP3D/ReturnCombine.lean) composes two such
paths meeting only at the shared endpoint. Since neither paid
set contains that endpoint, neither can meet any site of the
other path. The two payments therefore add even if the
donors coincide. [ReturnRigid](HP3D/ReturnRigid.lean)
transports this result by translation or central inversion.
[ReturnLocation](HP3D/ReturnLocation.lean) locates a return on
its actual pair of columns. It can charge a common set
containing levels zero through two on all free columns.
The path stays on its reserved footprint and reaches only
levels three or higher off its source row.

## Straight rows of retained H runs

[TileFill](HP3D/TileFill.lean) joins two disjoint tiles covering
their entire footprints by a single H-H step.
[TilePosts](HP3D/TilePosts.lean) traverses two posts down and
up. Their bottom heights may be equal or the second one lower
by one.

[TileTriple](HP3D/TileTriple.lean) replaces the finite table
for straight triples by a uniform proof. Travel in increasing
\(X\) at fixed \(Z\). Descend the first post. On the second
and third, step right across their bottom level, then diagonally
left and up to the next level of the second post. Repeat while
both posts have at least two levels. With one level on the
second, step across and finish vertically. If only the third
has one level left and the second has two, take one vertical
step on the second and a descending diagonal to the third.
This works whenever the middle depth is at most the last
depth plus one, with any positive first depth.

[TileBar](HP3D/TileBar.lean) peels off pairs to handle arbitrary
widths. [SixColumns](HP3D/SixColumns.lean) checks the column,
cut and mark counts against the run generator.
[SixShape](HP3D/SixShape.lean) realizes every retained run
of size at least three. If a three-H run has no mark, leave
out the bottom site on the left, allowing the descending
diagonal. Either mark instead removes the corresponding
outer site. The proof identifies exactly the H footprint,
including all three levels of every strictly internal column.

## Pairing on a straight row

[SixMarks](HP3D/SixMarks.lean) assigns facing priorities to
successive disjoint pairs of retained runs. A three-H run marks
its preferred end if it faces a cut, otherwise its other end
if that faces a cut. A pair of three-H runs marks both facing
ends. Every mark faces a cut. Therefore the two endpoint levels
at any join differ by at most one.

[SixRefunds](HP3D/SixRefunds.lean) gives the same lower counts
needed in ODD_SLAB without a separate induction on streaks.
Let \(K,S,Q,M\) count retained runs, special runs, cuts and
marks. Across a join, two facing cut bits sum to at most one
plus their product. The external adjacent-cut count is at least
\(Q-K-1\). A missed special run has no facing cut on either
side. Summing the corresponding two inequalities at each join
gives \(2M\ge2S-2K+Q-2\). A preferred pair with \(j\) special
members contributes at least \(j-1\) adjacent-mark pairs.
Thus \(2J_M\ge2S-K-1\) starting on a preferred pair.

[SixSubrows](HP3D/SixSubrows.lean) proves that any contiguous
sublist inherits the rules with one of the two starting parities.
Starting on the second half of a pair changes the last constant
from one to two. Internal adjacent cut pairs occur exactly at
run sizes three and four. The two outermost ends of an entire
scheduled row are unmarked.

## A complete straight row and its free tests

[SixLine](HP3D/SixLine.lean) interleaves retained runs with
the actual intervening gap lists, using the left column of
each boundary as its index. [SixExtent](HP3D/SixExtent.lean)
and [SixBuild](HP3D/SixBuild.lean) prove that if each join
has a permitted paid path then the whole word has one. Each
join meets the tiles only at the two terminals. The first and
last columns of the row are untouched by returns. At most
sixteen straight segments per H-to-H gap suffice for the row.

[SixFree](HP3D/SixFree.lean) identifies full columns strictly
inside an individual run. The two columns of every external
boundary are excluded. These pairs are mutually disjoint.
[SixScan](HP3D/SixScan.lean) reads the emitted masks in either
direction. [SixSignal](HP3D/SixSignal.lean) proves that if
the retained run lengths match a sample interval in that
orientation, then each successful mask lookup really gives a
free pair, and for a triple, the additional free column on
the chosen side. Reversing traversal interchanges the two
triple signals.

## Actual shifted probes and independent row regions

[SixWindow](HP3D/SixWindow.lean) converts a fixed tested pair
into a window of \(s\) columns on a target row with \(s\)
possible shifts. Its permutation is the identity on a
backward row and reversal on a forward row. The two margin
conditions ensure the pair is in range at every shift.
[SixProbe](HP3D/SixProbe.lean) and
[SixSource](HP3D/SixSource.lean) assemble the eight lower
and six upper rows. Distinct levels imply distinct coordinates
of the assignment, including independence from the source.

[SixGuard](HP3D/SixGuard.lean) permits the union of every
guarded reservation for each boundary pair. Even these larger
regions are disjoint across rows. A spill into the other
row's level is above level two on a free column. It misses
that row's own walk. For two spills use the reservation
separation inequality. The union of the retained sets contains
all required donors.

[SixDetour](HP3D/SixDetour.lean) provides the zero-payment
contour including the covalent restoration.
[SixRequest](HP3D/SixRequest.lean) produces an actual request
for each eligible join, with \(k\) equal to the number of
internal H runs. Every internal zero gap ensures the HH bit.
The same request works for every shift assignment. Its
table value is the extra payment realized by the actual walk
in the permitted region.

## Choosing shifts on the entire face

[SixTicket](HP3D/SixTicket.lean) uses one request for a join
with at least one omitted H run in the enabled part of a row
and no request otherwise. [SixBundle](HP3D/SixBundle.lean)
and [SixCollect](HP3D/SixCollect.lean) construct the list of
requests in advance. Its total weight is the number of omitted
runs in enabled joins, and its HH count is at least the number
of those joins containing a zero gap. After any assignment the
walk restores the covalent edges of **all** joins and earns
the sum of the request values.

[SixFace](HP3D/SixFace.lean) applies the finite assignment
bound over the disjoint union of the request lists. There is
a single assignment with all row walks, the priced returns
up to the certified error, and the expectation of any given
additional objective in the combined inequality. The latter
will account for transverse contacts.
[SixGate](HP3D/SixGate.lean) gives a sufficient margin for
rows starting at zero before shifts, with common lower width
\(W\). Discard eight rows at the bottom and six at the top
for purposes of return payments. At unshifted boundary \(u\)
require \(s\le u+1\) and \(u+s+1\le W\). Then all fourteen
tests have complete windows for every source shift.

## Extracting a panel from the HP string

[SixParse](HP3D/SixParse.lean) inducts on whole H runs including
the final run. Splitting at a positive gap concatenates the two
run lists. Reversing the word reverses their order.
[SixSkipped](HP3D/SixSkipped.lean) represents a sequence of
omitted runs by the one- and two-H runs and their actual
positive gaps. In particular each external join has the
required two polar buffers, which may be the same bead.

[SixExtract](HP3D/SixExtract.lean) proves by induction that a
segment is either entirely short runs or a nonempty row
enclosed by two short-run flanks. The exact original list
of gaps is the concatenation of the three pieces, and the
row retains exactly the runs of size at least three.
[SixPanel](HP3D/SixPanel.lean) assigns marks without changing
that decomposition. Any interval of the sample with positive
column count now supplies a regular panel at offset zero in
either orientation.

## Counting demand before the margins

[SixStreak](HP3D/SixStreak.lean) identifies the intervening string
of short runs at each join. Its sum exceeds its length precisely
when it contains a double. Each retained run resets the incoming
bit. [SixTotals](HP3D/SixTotals.lean) proves that the gross HH
demand is the streak count, the gross run demand counts all
omitted interior runs, and the internal covalent edges equal
the retained run lengths minus their count plus restored edges.

[SixOrient](HP3D/SixOrient.lean) proves exact reversal invariance
of the streak count by splitting at runs of length at least
three. The two outer flanks cost at most two streaks together.
[SixDensity](HP3D/SixDensity.lean) proves that every contiguous
subword of either traversal has gap length at most the aligned
span plus fifty times its column count. Each omitted flank
emits zero columns, so each has at most one aligned span of gaps.

[SixLoss](HP3D/SixLoss.lean) bounds the two end losses separately.
Charge a failed test on the left to the initial segment ending
with the last failed join, and on the right to the final segment
starting with the first failed join. Omitted joins emit no extra
columns when inserted between two segments. For unshifted
width \(n\) these two segments have widths bounded by \(s\)
and \((n+s-W)_+\). This accounts for arbitrary clustering of
demand near the ends.

[SixService](HP3D/SixService.lean) combines those estimates.
For a row in the vertical margins, set
\(D=4m+50(s+(n+s-W)_+)+2\), where \(m\) is the aligned span.
Then the positive gap count plus one is at most the kept run
count plus served run demand plus \(D\). Streaks are at most
served HH demand plus \(D\). The served run count never
exceeds the number of gaps.

## Six-level charges on a whole face

[SixMoney](HP3D/SixMoney.lean) evaluates the exact integer bid
on every generator, then sums over the actual HP interval.
The internal term is
\[
  27N/2+K-8Q-11B + (Q-K+D) + (2B-2K+Q) + (B-K/2)
\]
where \(D\) here counts retained runs of length three or four.
Add the tangent of \(2x^2+xy+2y^2\) at \((u/64,v/64)\)
evaluated at \(x=Q/N,\ y=(B-K+Q/2)/N\), times \(N\).
Finally add the two return prices on positive gaps minus
retained count, and streaks, respectively.

[SixLedger](HP3D/SixLedger.lean) compares this internal term
with the physical charges. Use \(3N=\sum m+Q+B\), pay
\(9Q+12B\) for missing sites, return the adjacent cut pairs,
twice the marks, and adjacent mark pairs, and allow four units
for endpoints. The difference between covalent bonds and
retained covalent bonds is exactly the restored term.
[SixInvoice](HP3D/SixInvoice.lean) budgets the service errors
for each panel, including full vertical exclusion near the top
and bottom and \(56\delta\) times its length.
[SixPayment](HP3D/SixPayment.lean) obtains simultaneous walks
on the face paying the resulting balance, with the transverse
tangent still due. It keeps the expectation of any objective
on shifts on the left, and its realized value on the right.
The physical edge rebates and the transverse expectation
must still be proved for the actual missing sites.

## Transverse masks

[SixMiddle](HP3D/SixMiddle.lean) isolates complete runs between
two HP cuts. Discarding the two touched runs loses at most
four units of any upper-bounded run price of at most two,
including a cut in the middle of an unbounded run.
[SixEnds](HP3D/SixEnds.lean) represents cut and mark coordinates
as two finite sets of integers, proving translation, cardinality
and inclusion of the contribution of an interior sublist.
[SixProxy](HP3D/SixProxy.lean) uses the cut count directly and
the signed mark price \(B-K+Q/2\). The latter may overestimate
the actual marks on a contiguous sublist by at most one.

[SixBracket](HP3D/SixBracket.lean) places the second HP cut at
the first prefix reaching column span \(x+s-1\), so its
overshoot remains within the target window. Both orientations
give a sample segment of span between \(s-4\) and \(s+4\).
[SixRates](HP3D/SixRates.lean) divides each limiting price by
the positive column rate and truncates below at zero. For
every tolerance \(\delta>0\), eventually all panels and full
windows of length \(s\) at least four more than the aligned
span have at least \(\rho s-9-\delta(s+4)\) mask entries for
their respective rates \(\rho\).

[SixChance](HP3D/SixChance.lean) bijects successful shifts at a
fixed column with hits in the corresponding integer interval.
The lower probability \(p=(\rho-3\delta)_+\) is uniform when
\(9\le\delta s\). The signed proxy for the whole panel is
at most \((p+4\delta)n\) for its column length \(n\).
[SixTangent](HP3D/SixTangent.lean) proves the tangent bound by
three squares, with additional cost \(5(u+v)\delta/16\)
per column for this change of rates.

[SixFive](HP3D/SixFive.lean) uses the two independent row
shifts on the same probability space as the return prices.
At each common interior position, count two cut-to-cut events,
two mark-to-mark events, and one cut-to-mark event. For
respective lower rates \(q,m\), their sum has expectation at
least \(2q^2+qm+2m^2\).
[SixSurface](HP3D/SixSurface.lean) sums on the common interior
and charges five units per column outside that total area.
[SixFunded](HP3D/SixFunded.lean) obtains one assignment
simultaneously paying the return and transverse prices in
this accounting. The physical interpretation as distinct
missing-site edges is a separate obligation.

## Physical meaning of the rebates

[SixHoles](HP3D/SixHoles.lean) embeds the two masks at levels
two and one. Each of the five event types is a genuine FCC
edge. The two endpoint depths and horizontal displacement
determine its type. [SixAcross](HP3D/SixAcross.lean) injects
all successful events into links between consecutive rows.
[SixPartition](HP3D/SixPartition.lean) decomposes the volume
of the disjoint row sets, including the diagonal and both
orientations of the upward links.

[SixAdjacent](HP3D/SixAdjacent.lean) and
[SixHorizontal](HP3D/SixHorizontal.lean) count the internal
width-two double cut and both kinds of pairs at joins.
[SixShadow](HP3D/SixShadow.lean) and
[SixRebate](HP3D/SixRebate.lean) prove the two cut neighbors
of each mark, at its own column and the preceding column.
[SixDeleted](HP3D/SixDeleted.lean) gives the combined inequality.
Twice the sum of the row refunds and realized transverse
payments is at most the ordered volume of the missing cut and
mark sites. No credit is needed for unmarked level-zero holes.

[SixKept](HP3D/SixKept.lean) uses the self-avoiding walk
inside each chunk to obtain its cardinality lower bound.
[SixExcluded](HP3D/SixExcluded.lean) proves that the mask
sites are absent, also at joins and for width two.
[SixPool](HP3D/SixPool.lean) sums over the face, giving
\(36N\le 12|B|+3|C|+9Q+12S\) for the retained pool \(B\)
and outer cuts \(C\), where \(S\) counts special runs.
[SixRemoval](HP3D/SixRemoval.lean) proves the deletion
inequality for an arbitrary board containing \(B\), using
the full rebate for any subset of missing sites and three
units of saving per missing site of degree at most nine.

## The complete prism

[SixPrism](HP3D/SixPrism.lean) takes \(0\le x<w\),
\(0\le z<n\), and \(-2\le y\le3\). The outer two layers
have degree at most nine. Summing the six degrees on a full
interior column gives 66. [SixBulk](HP3D/SixBulk.lean) drops
the rim to obtain ordered volume at least \(66wn-132(w+n)\).
[SixHalves](HP3D/SixHalves.lean) maps the two normalized
faces by \((x,y,z)\mapsto(w-1-x,-y,-z)\) and
\((x,y,z)\mapsto(x,1+y,z)\).

[SixEmbed](HP3D/SixEmbed.lean) combines the two independent
delete-and-refund estimates. For total face-column count \(N\),
let \(D_i\) be the cut and mark sites on face \(i\), and \(B\)
the combined retained pool. Then
\[
 33N+\sum_i\mathrm{vol}(D_i)
 \le \mathrm{vol}(B)+2\sum_i(9Q_i+12S_i)
    +132(w+n)+39(2wn-N)_+ .
\]
The unused-column coefficient accounts for all absent sites
outside the staggered row footprints.

[SixAmount](HP3D/SixAmount.lean) assembles the face payments.
The net claim is the sum of the bid incomes and chain bonds,
less the row margin errors, unused transverse area and
tolerance. The assigned amount includes both restored bonds
and paid returns. [SixJoint](HP3D/SixJoint.lean) proves that
the two net claims are at most half the ordered volume of the
combined pool, plus both assigned amounts and the explicit
prism rim term. This does not yet connect the rows.

## Exterior connectors

[SixAxis](HP3D/SixAxis.lean) and [SixPad](HP3D/SixPad.lean)
extend a row endpoint horizontally to its boundary column
and rise there to depth two. [SixTurn](HP3D/SixTurn.lean)
uses the two outward rays from neighboring boundary sites
to absorb the remaining physical steps, of either parity,
in a total of at most nine straight segments including both
pads. The input is the exact list of gaps between row endpoints.
[SixExit](HP3D/SixExit.lean) exits two more columns before
running down the normalized z axis, in four segments including
the pad.

[SixSeam](HP3D/SixSeam.lean) gives the central H-to-H connection
at \(x=-2\), with both central levels extending to the left
to absorb the actual number of P beads, even zero.
[SixMeet](HP3D/SixMeet.lean) reads the positive-y half backward
to this connection and continues on the negative-y half.
Decreasing normalized z puts the endpoints at minimum and
maximum physical height. Given the two halves with their
endpoint and clearance conditions, the combined walk
collects the complete pool and both amounts.

[SixChain](HP3D/SixChain.lean) joins two chains inside their
combined reserved sets, leaving both exterior end spaces free.
[SixShell](HP3D/SixShell.lean) and [SixCap](HP3D/SixCap.lean)
attach the starting pad and the final tail, with enough steps
left to move down by at least the full height.

[SixPorts](HP3D/SixPorts.lean), [SixLane](HP3D/SixLane.lean)
and [SixLanes](HP3D/SixLanes.lean) extend the actual row regions
by the two free end spaces. Each end space touches its own
region only at the corresponding endpoint. A spill from another
row requires a vacant interior column, hence cannot meet either
pad. The extended regions are disjoint and each pad costs at
most the width slack plus three steps.

[SixRoute](HP3D/SixRoute.lean) inducts on any ordering of the
distinct rows compatible with the connections and given gap
lengths. [SixTraverse](HP3D/SixTraverse.lean) lifts a complete
such ordering and its two flanks to a paid half walk. For
the positive face use the reversed gap prefix up to the split.
For the negative face use the forward suffix from the split.

## Equal intervals on each half

[SixSlots](HP3D/SixSlots.lean) and [SixOrder](HP3D/SixOrder.lean)
put one segment inside each B-gap interval with at least P
reserved gaps on both sides, allowing one fewer at the last
end. Prefix comparison recovers each actual intervening word.
The inequality \(w+n+7\le W+P\) supplies room for all pads,
including the final exit and descent.

[SixSplit](HP3D/SixSplit.lean) proves the exact factorization
of the sample including the split gap and the final outgoing
gap. [SixScale](HP3D/SixScale.lean) and
[SixPrepared](HP3D/SixPrepared.lean) extract a prepared row
per trimmed interval of length \(L=B-2P\). Their orientation
is the exclusive-or of the half reversal and the local sweep.
[SixLevels](HP3D/SixLevels.lean) gives the full signed level
range, pairing every row except the highest with its successor.
[SixRealized](HP3D/SixRealized.lean) takes uniform width,
density, mask and price bounds to a paid half walk with all
positions in the required region.

## A finite bound for both faces

[SixSize](HP3D/SixSize.lean) and [SixMargins](HP3D/SixMargins.lean)
control missing columns, the unpaired rim and the two flanks.
[SixErrors](HP3D/SixErrors.lean) bounds each face's loss by
a bid-dependent factor times \(nP+B+\delta nB\). Here \(n\)
is the number of rows per face and \(\delta\) is the tolerance
in the uniform estimates. [SixBonds](HP3D/SixBonds.lean)
and [SixScore](HP3D/SixScore.lean) account for covalent
contacts, the outgoing gap and the optimizer's turn budget.

[SixFinite](HP3D/SixFinite.lean) combines the estimates.
For \(n\ge40\) under the two scale and realization hypotheses,
the sum of the incomes on all \(2n\) panels is at most the
actual optimizer's value plus \(K(nP+B+\delta nB)\), where
\(K=2(100+138(r+m)/10^6+5(u+v)/16)+200\).
This bound is uniform in the sample and its individual P gaps.

## Passing to the limit for six levels

[SixReserve](HP3D/SixReserve.lean) and [SixChoose](HP3D/SixChoose.lean)
fix \(0<\delta\le1/1000\). Let \(B=n\,\mathrm{span}\),
\(d=\lfloor\delta B\rfloor\), \(P=10d\), \(L=B-2P\).
Eventually \(\delta n\ge10\), so \(10\,\mathrm{span}\le d\)
and \(980d\le L\). Put \(H=\lfloor L\chi\rfloor\). The density
bound \(\chi>1/42\) gives \(H\ge3d\). The width interval
from \(W=H-2d\) to \(w=H+4d\) fits all rows including shifts
through \(2\,\mathrm{span}+3\), with room for end pads.

[SixRate](HP3D/SixRate.lean) sums the regular lower bounds
\(L(V-\delta)\) on the \(2n\) panels. Since \(P\le10\delta B\)
and \(B\le\delta nB\), the finite error is at most
\(12K\delta nB\). Dividing by the full length \(2nB\) gives
\(V\le\mathrm{score}+\delta(1+20|V|+6K)\).
[SixEarns](HP3D/SixEarns.lean) first passes along the common
filter and then takes arbitrarily small tolerances. This proves
**all six-level bids** at all allowed return prices and all
natural tangent parameters simultaneously in the sense that
each gives a lower bound on the same optimizer. Each bound
may use its own walk. The remaining run bids are skew,
steep, strip and the twelve variable depths.

[DEPTH](DEPTH.md) now completes all twelve variable-depth bids.
The remaining hypotheses of `Depth.remaining` for this comparison
are the skew, steep and strip bids.

[SKEW](SKEW.md) completes the skew bid and offer 4. The hypotheses of `Skew.remaining` are now steep and ordinary strip.

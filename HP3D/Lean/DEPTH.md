# The variable-depth bids

This is the physical part of [VARIABLE_SLAB](../VARIABLE_SLAB.md).
See [Run comparison](RUNS.md) for the twelve price keys, finite
integer tables and infinite tail. Throughout, x increases along
the row in local coordinates and y counts levels from zero.
Before laying out the row, read the gaps in whichever order
will make this so. A completed row can be traversed in reverse.

## Single runs

Each active run of size m uses n columns at depth k subject to
q cuts, e inner holes, a rises and one optional extra H indicated
by c. [DepthTower](HP3D/DepthTower.lean) proves the restrictions
on these numbers directly from the integer menu. In particular
\(a+2\le n\), rises or an extra H preclude cuts and holes, and
positive e requires either all or no columns cut and \(n\ne3\).

**Simplification for straight rows.** Cut the last q columns.
Take rises at indices 1 through a and put the extra H, when
present, above the final column. The nominal top exclusive
height is k. Cuts subtract one and the other changes add one.
Delete the lowest \(\lceil e/2\rceil\) sites in the penultimate
column and the lowest \(\lfloor e/2\rfloor\) in the last.
All columns are nonempty.

[DepthBand](HP3D/DepthBand.lean) joins paths whose top heights
stay level or drop by one in the positive x direction, using
the signed unit or the unit difference. For an ordinary row,
[DepthPlain](HP3D/DepthPlain.lean) peels two columns at a time
until a pair or triple remains. Steps between pieces start
after the first column and end before the last, so the possible
increases at those ends cause no difficulty. A triple uses the
existing arbitrary-height weave. With holes, take the last pair
separately. Its top heights are equal, the lower endpoints differ
by zero or one in the correct direction, and the remaining
prefix, if any, has at least two columns.
[DepthReach](HP3D/DepthReach.lean) checks these conditions.

[DepthMass](HP3D/DepthMass.lean) proves that the filled set contains
exactly the required \(nk+a+c-q-e\) residues in its traversal,
at most m and equal to m when c is zero. The remaining H residues
belong to the connector or the final flank.

## Choices and price

[DepthSelect](HP3D/DepthSelect.lean) proves that any positive
width tried by the menu has \(|nk-m|\le2k\). It packages an
attaining placement with the bounds for traversal.
[DepthPlan](HP3D/DepthPlan.lean) fixes one such choice per key
and run size, or omits a zero-priced run. Omission is impossible
above size 1024 by the positive tail slope. The sum of the
integer charges divided by 131072 is exactly the bid income,
including the run closed by the sentinel.

The remaining proof has to assemble the runs, account for the
bonds and contacts, and pass to the common limit. Traversability
of the individual pieces alone gives no comparison with the
optimizer.

## Joining runs

Read each run in increasing x. Its first top is k−2 or k−1,
and its last lies between k−2 and k. The only endpoint difference
outside the earlier contour lemma is a drop by two. In that
case [DepthRails](HP3D/DepthRails.lean) uses two outward rays
based one level apart, then takes the last step down on the
right. Both parities work for every length of at least two
steps, including a single intervening P.

The connector ends with a positive gap but can begin with
additional H residues. [DepthBonds](HP3D/DepthBonds.lean)
orients each covalent H–H pair in sequence order. Injectivity
prevents any reversal or duplicate, and the final gap keeps
all these pairs away from the terminal endpoint.
[DepthConnector](HP3D/DepthConnector.lean) therefore covers
every such bond using the internal H sites together with the
left endpoint as a donor. No credit is taken for any extra
contacts on the connector.

[DepthRow](HP3D/DepthRow.lean) records the exact gap word,
turn cost and bond count. [DepthRegion](HP3D/DepthRegion.lean)
leaves both exterior endpoint rays clear.
[DepthAssembly](HP3D/DepthAssembly.lean) builds the paid path
for an arbitrary nonempty row by induction. The joining rays
intersect each neighboring block only at the designated bead.

## A row from the real interval

[DepthExtract](HP3D/DepthExtract.lean) inducts on complete H runs
of the gap interval including its sentinel. A run with a chosen
block contributes its initial segment. Its unused tail, the next
positive gap and all skipped runs before the next chosen block
become the connector. If no block is chosen the price is zero.
Otherwise the extracted row is an exact contiguous subword.

## In-row score and outstanding amount

Here is a direct alternative to deleting sites from a full prism.
Each column occupies an integer interval \([l,h)\) at fixed x and z.
Put \(D(s,t)=(s-t)_++(s-t-1)_+\). For neighboring columns
\([l,h)\), \([r,g)\) count the overlaps after moving from the
left column to the right with y change zero and minus one.
[DepthColumn](HP3D/DepthColumn.lean) and
[DepthOverlap](HP3D/DepthOverlap.lean) show that these give at least
\(2h-1-2r-D(h,g)-D(l,r)\) distinct edges. There are also
\(h-l-1\) vertical edges. Their sum is at least
\(3(h-l)-2-D(h,g)-D(l,r)+2(l-r)\).

[DepthSequence](HP3D/DepthSequence.lean) telescopes the last term
and ends the list with a fictitious column \([0,k-1)\), paying
\(2(k+1)\) in boundary loss. Inserting this same fictitious column
at each run end to compute its two D terms can only increase
the charge, since an actual next column has both endpoints at
least as high.
[DepthProfile](HP3D/DepthProfile.lean) and
[DepthDrops](HP3D/DepthDrops.lean) give the total charge per run
from below and above the occupied interval, respectively,
\[
 e-[e\ge2],\qquad\text{at most }[a>0]+[q<n]+2c .
\]
The lower charge comes from the two final columns. The upper
charge can arise only at the end of the rises and just before
the cuts or fictitious endpoint.

For \(d=nk+a+c-q-e\) occupied sites, subtract \(d-1\)
backbone pairs. This leaves
\(2d+1-2n-(e-[e\ge2]+[a>0]+[q<n]+2c)\) before the one
boundary loss per row. [DepthOccupy](HP3D/DepthOccupy.lean)
and [DepthWithin](HP3D/DepthWithin.lean) prove this for the
identical physical sites and account for all connector bonds.

Let \(H=a+c,\ U_0=\min(2,e),\ U_1=\min(2,(e-2)_+)\).
[DepthDue](HP3D/DepthDue.lean) proves that the certified integer
credit divided by 131072 is exactly this in-row term plus
\[
 (3k+1/2)n+H-5q-6e-2U_0+\mathrm{bonus}(n,q,H,U_0,U_1),
\]
where the bonus is the tangent correction in
[VARIABLE_SLAB, equation (3)](../VARIABLE_SLAB.md).
[DepthPayment](HP3D/DepthPayment.lean) sums this equality and
bounds the income of the original interval by the physical
in-row score, the boundary allowance and the displayed residual.
Covering the residual requires transverse edges and the interface
between the faces.

## The transverse comparison

At unit width write \(p_i\) for the occupied fraction at height
\(i=0,\ldots,k\) in the local coordinates of a face. Put
\(u_i=1-p_i\) for \(i<k\), \(q=u_{k-1}\), \(h=p_k\).
The quadratic for independent shifts is
\[
 F=2\sum_{i=0}^k p_i^2+\sum_{i=0}^{k-1}p_i p_{i+1}
               +\tfrac32 p_0^2 .
\]
The first sum represents the two equal-height directions
between rows. The second represents the diagonal with height
change one. The final term shares the three central directions
between the faces.

Expand about the completely full slab below k. The affine part
is \(3k+1/2+h-5q-6\sum_{i<k-1}u_i-2u_0\).
The remaining terms are at least
\(2q^2+2h^2-qh+2u_0^2+3u_1^2\), using \(u_0\ge u_1\ge0\)
for the first cross term. The high-site part equals
\(2(q-h/4)^2+15h^2/8\). Four elementary tangent inequalities
give the desired bonus for all keys. [DepthSquare](HP3D/DepthSquare.lean)
and [DepthTangent](HP3D/DepthTangent.lean) prove this for a common
level distribution.

[DepthLevels](HP3D/DepthLevels.lean) and
[DepthBottom](HP3D/DepthBottom.lean) recover each linear charge
from actual occupied counts, including the identity for each
height below \(k-1\), where a block has exactly
\(\min(2,(e-2i)_+)\) holes. [DepthInvoice](HP3D/DepthInvoice.lean)
proves the identity for the full row. It remains to realize the
quadratic on shifted rows and pass to the limit.

## Common rates and the change of coordinates

[DepthRegular](HP3D/DepthRegular.lean) proves that every bounded
nonnegative integer function of the run length has a uniform
rate. Sum its finitely many value indicators. More generally, if
\(|kf(m)-m|\) is bounded with \(k>0\), apply the first result to
\(kf(m)+K-(m-2)_+\) for a large enough K and use the exact
excess mass. [DepthStream](HP3D/DepthStream.lean) and
[DepthRates](HP3D/DepthRates.lean) apply this to width and all
heights. A run has at most 40 missing columns at any usual
level and at most 41 occupied columns above those levels.
Width times k differs from m by at most 1024 including omitted
runs. No moment assumption on the run-length distribution is
required.

[DepthSplice](HP3D/DepthSplice.lean) and
[DepthPrefix](HP3D/DepthPrefix.lean) consider two neighboring
intervals in gap coordinates. Combining them changes only
the meeting runs. Even if both are extremely long, the width
discrepancy and the change in occupied counts at their join
are bounded absolutely. Choose the earliest input cut whose
width reaches a specified column index. The overshoot is at
most 3074 since a one-gap extension costs at most that many
columns. This argument needs no monotonicity of chosen widths.

[DepthWindow](HP3D/DepthWindow.lean) uses two such cuts to
bracket any window of s columns. The corresponding input
interval has length at least \(s-6147\), its emitted width is
between \(s-6146\) and \(s+6147\), and the physical window
contains at least its occupied count minus 10364 at every
height. The constants are deliberately loose.

## Simultaneous estimates

[DepthPositive](HP3D/DepthPositive.lean) gives a coarse finite
bound on credit per column. If a bid contradicts the limiting
score, its width rate \(\chi\) must therefore be positive.
[DepthDensity](HP3D/DepthDensity.lean) divides the occupied rates
by this common width rate and obtains \(0\le p_i\le1\) and
\(p_0\le p_1\). [DepthMean](HP3D/DepthMean.lean) uses linearity
to give the residual a regular rate bounded by \(\chi F\).

[DepthOrient](HP3D/DepthOrient.lean) makes all estimates uniform
in either reading direction. For \(0<\delta\le1\), use tolerance
\(\delta\chi/8\) in the long input estimates. In any window of
s columns with \(s\ge\mathrm{span}+6147\) and \(\delta s\ge40000\),
the bracketed n-gap input satisfies \(n\chi\le2s\). The two rate
errors and the bounded cut errors together cost at most
\(\delta s\) in occupied count at each level.
[DepthFrequency](HP3D/DepthFrequency.lean) proves this estimate.

[DepthInterval](HP3D/DepthInterval.lean) and
[DepthSample](HP3D/DepthSample.lean) now give a single physical
row with its score estimate and every window estimate.
[DepthScale](HP3D/DepthScale.lean) takes the same B, d and trim
as the six-level proof, with \(\delta\le\chi/100\), \(s=2\,\mathrm{span}\),
\(n\ge10000\) rows per face and \(\delta n\ge40000\).
Here \(M=B-20d\) and \(H=\lfloor M\chi\rfloor\).
Every row has width at least \(W=H-2d\), and width plus s
at most \(w=H+4d\). It leaves enough room that
\(w+n+100\le W+10d\).

## A shared shift assignment for all contacts

[DepthExpected](HP3D/DepthExpected.lean) bounds the expected
number of links between two sets by summing probabilities over
any injective family of possible links. [DepthSight](HP3D/DepthSight.lean)
and [DepthVisible](HP3D/DepthVisible.lean) certify each endpoint
using only the shift of its row. For shifts \(1,\ldots,s\)
the indicators at abscissa x enumerate the s columns from
\(x-s\) to \(x-1\) in reverse. Each edge joining two different
rows therefore has probability at least \(p_i p_j-2\delta\).
Edges need no mutual independence.

In [DepthDirections](HP3D/DepthDirections.lean) and
[DepthAcross](HP3D/DepthAcross.lean) use every integer x from
\(w+1-W\) through W. This strip has \(D=(2W-w)_+\) columns.
To the next higher local z take x unchanged or decreased by
one at the same level, or x unchanged and level decreased by
one. These are distinct directed FCC edges.

[DepthFace](HP3D/DepthFace.lean) uses two frames with exterior
width \(w+2\). The negative face reverses x by \(x\mapsto w+1-x\)
and negates y and z. The positive face increases y by one.
[DepthCentral](HP3D/DepthCentral.lean) and
[DepthInterface](HP3D/DepthInterface.lean) take the same strip
and all physical z from 1 to \(n-1\). Across the center the
three directions increase y by one, either keeping both x and
z fixed or decreasing just one of them by one.

[DepthStack](HP3D/DepthStack.lean) and [DepthSide](HP3D/DepthSide.lean)
partition the sites into disjoint rows on each face, giving all
the transverse payments above the sum of in-row volumes.
[DepthJoint](HP3D/DepthJoint.lean) combines the two faces and
the central links in one finite expectation. One assignment has
geometric volume at least the in-row volume plus
\[
            4(n-1)D\big(F-(6k+7)\delta\big).
\]
This accounts for both orientations of each link in the volume.
The remaining task is to connect the designated rows within
the reserved space and absorb the boundary and tolerance terms.

## From a schedule to a physical half

[DepthAdapter](HP3D/DepthAdapter.lean) and
[DepthAdapted](HP3D/DepthAdapted.lean) lead each endpoint
out by one column, move to height one, and put the remaining
steps in an excursion. Twenty gaps suffice at each end since
\(k\le20\). [DepthPorts](HP3D/DepthPorts.lean) keeps the two
horizontal pads disjoint. For a row of length L each pad
costs at most \(w+3-L\).

[DepthSchedule](HP3D/DepthSchedule.lean) takes twenty real
gaps on either side of the selected word from its margins.
[DepthFlight](HP3D/DepthFlight.lean) then works backwards from
the last row. The two successive rows approach the same
outside rail in neighboring planes. The order and lengths of
their prefixes in the supplied string determine an intervening
word with enough steps to use the rail. The tail chain occupies
only the later planes, which proves disjointness. The same
argument works after any allowed translations.

[DepthClose](HP3D/DepthClose.lean) caps the first and last rows.
[DepthHalf](HP3D/DepthHalf.lean) uses \(w+n+100\le W+P\) to
cover the connector costs including the final descent. For
n rows of B gaps apiece (less one outgoing gap overall), the
half uses at most \(7nB+21n+4\) straight segments. It earns the
sum of the internal payments on top of the translated sites.

## The twelve variable-depth bids

[DepthTrim](HP3D/DepthTrim.lean) parses by real H runs. When a
chosen block leaves a tail, it uses the extra top site and has
no cuts. Its run length is within \(2k\) of its nominal capacity,
so it leaves at most 40 H's. Before the first block every
whole run emits nothing and parsing the unused prefix by itself
emits at most one post. The suffix emits at most 41, even
including the cut run. [DepthMargin](HP3D/DepthMargin.lean)
uses interval accuracy with tolerance \(\delta\chi/8\). At
\(\mathrm{span}\cdot\chi\ge100\) either flank of length at least
one span would emit more than 41 posts. This also deals with a
slot boundary in an arbitrarily long run.

[DepthPositives](HP3D/DepthPositives.lean) telescopes counts of
positive gaps at slot boundaries. [DepthInput](HP3D/DepthInput.lean)
obtains \(D\le 2B\) and \(M\chi\le D+2P+\delta B\) from a single
panel. [DepthSetup](HP3D/DepthSetup.lean) takes the inner M gaps
of each slot of size \(B=M+2P\), parsing them in the required
direction. Replacing the retained length by B in the doubled
score estimate costs at most \(4(P+\mathrm{span})\) per row.

[DepthSubtotal](HP3D/DepthSubtotal.lean) adds the in-row
inequalities. [DepthBridge](HP3D/DepthBridge.lean) joins the
two halves at the real middle gap, and the bridge score lemma
subtracts the full chain penalty. [DepthRaw](HP3D/DepthRaw.lean)
chooses the simultaneous shifts. The bound on twice the income
of one half is the actual value plus
\[
 2nM\chi F - 2(n-1)D(F-(6k+7)\delta)
   + n(4(k+1)+4M\delta+4(P+\mathrm{span})).
\]
Here \(0\le F\le64\) by \(k\le20\) and the probability bounds.
Since \(B=n\,\mathrm{span}\), the width estimates give a total
loss at most \(700(nP+B+\delta nB)\) in
[DepthLoss](HP3D/DepthLoss.lean).

[DepthEarns](HP3D/DepthEarns.lean) takes
\(0<\delta\le\min(1/1000,\chi/100)\) on the common filter.
As \(P\le10\delta B\) and \(10\le\delta n\), division by \(2nB\)
gives \(V\le\mathrm{score}+\delta(1+20|V|+4200)\).
Taking the limit, then arbitrarily small tolerances, proves
\(V\le Q\). The theorem **Depth.earns** applies to each of
the twelve indices and every candidate limiting profile.

# Alternating ends on skew rows

This proves the finite run inequality for the skew bid used in
[AVAILABILITY](../AVAILABILITY.md). It uses the footprint of
[PAIRED_ROWS](../PAIRED_ROWS.md) with a different choice of
shortened ends. The physical realization and limit are proved below.

## Two choices suffice

[SkewBits](HP3D/SkewBits.lean) and [SkewPattern](HP3D/SkewPattern.lean)
use one bit per column. A true bit is a hole at its outer site.
Ignore single H runs. Use two holes for a run of two, two or
more full columns for a longer even run, and one shortened
column at an end for an odd run of size at least three.
Alternate the designated end at **every** retained run,
including those of size two. The two starting choices have
the same number N of columns and B of holes.

Write R for the number of retained runs, t for the number of
runs of size at least three, F for the number of streaks of
twos among the retained runs, and H for the covalent H pairs.
The number of retained H residues is \(H+R=2N-B\).
Write J and T for pairs of holes at distance one and two.
Summing the inequality \(ab+bc\le b+ac\) for successive bits
with zero padding gives \(2J\le B+T\).

[SkewPhases](HP3D/SkewPhases.lean) proves
\[
  577B\le 386R+15t+208F+192(J_0+J_1+1).
\]
To see the induction, let a indicate that the previous run
was a two or an odd run and b indicate it was a two. Start
with both zero. Include the incoming adjacency in each J,
using a in the phase that shortens the first column and b in
the other phase. Replace the constant one by \(1-a\).
For the next retained run let c,d be its corresponding bits.
The two phases give \(ac+bd+2d\) adjacencies together and
the run starts a streak exactly when \((1-b)d=1\). Thus check
\[
 577(c+d)+192(1-c)\le 386+15(1-d)+208(1-b)d+
 192(ac+bd+2d+1-a).
\]
The cases are a two, a longer odd run and a longer even run.
The phases exchange roles in the suffix, whose incoming bits
are precisely c and d.

## Matching the price

[SkewMoney](HP3D/SkewMoney.lean) proves that the exact bid on
the actual gaps is \(V=(543H+285R-15t-208F)/128\).
[SkewInvoice](HP3D/SkewInvoice.lean) takes the phase with larger J
and substitutes the preceding inequalities. The result is
\[
 V+H\le \tfrac{21}{2}N-9B+J+T+(B/4-N/64)+3/2.
\]
This includes terminal runs and allows empty lists.
For a hole density p the tangent \(p/4-1/64\le p^2\) follows
by squaring \(p-1/8\). The geometric proof uses
independent integral shifts along the zigzag to recover the
quadratic across neighboring bands.

## Uniform shifts and missing edges

[SkewWidths](HP3D/SkewWidths.lean) and
[SkewPrefix](HP3D/SkewPrefix.lean) compare input and column
prefixes. A cut changes only one run, which has at most two
holes irrespective of its length. Taking the first input prefix
which attains a requested width overshoots by at most five
columns. [SkewWindow](HP3D/SkewWindow.lean) uses two such
prefixes. For a column window of length s there is an input
interval of length at least \(s-9\), width between \(s-8\)
and \(s+8\), and at most 13 more holes than the window.

[SkewRates](HP3D/SkewRates.lean) obtains a width rate \(\chi\)
and a hole rate \(\chi p\). The income is bounded by ten times
the width, so when the bid could beat Q we have \(\chi>0\).
[SkewRegular](HP3D/SkewRegular.lean) applies interval regularity
to the comparison above. Every window of s columns has at least
\(s(p-\delta)\) holes for either phase in either orientation,
once \(s\ge\mathrm{span}+9\) and \(\delta s\ge40000\).

[SkewFoot](HP3D/SkewFoot.lean) writes column X at
\((\lceil X/2\rceil,y,z-\lfloor X/2\rfloor)\).
The sums of the first and last coordinates alternate between
z and \(z+1\). Distances one and two in the same list are FCC
neighbors at a fixed level. At an odd X there are also the
two neighbors \(X+1,X+3\) in the band beginning at \(z+2\).

[SkewMask](HP3D/SkewMask.lean) separates occupied and missing
sites. [SkewSight](HP3D/SkewSight.lean) shifts the first column
uniformly through \(L+1,\ldots,L+s\). This samples the window
backward and exposes each interior hole with probability at
least \(p-\delta\). [SkewAcross](HP3D/SkewAcross.lean) takes
the two transverse edges on each of
\(\lfloor(W-s-4)_+/2\rfloor\) odd positions for rows of width
at least W. The directed edges are distinct. The row shifts
are independent so each edge is missing at both ends with
probability at least \(p^2-2\delta\).
[SkewPairs](HP3D/SkewPairs.lean) proves the missing-site
volume within one band is at least \(2(J+T)\) by inserting
the columns from right to left.

## Four-level board

[SkewBoard](HP3D/SkewBoard.lean) uses oblique coordinates
\(0\le x<w,\ 0\le x+z+1<2n,\ -1\le y\le2\). The 12 FCC
directions change either footprint coordinate by at most one.
The four levels have total degree 42 in the interior. Discard
one column on each boundary in [SkewBulk](HP3D/SkewBulk.lean)
to obtain ordered volume at least \(84wn-84(w+2n)\).

Band i begins on diagonal \(2i-1\) on the positive side and
\(w-1-2i\) on the negative side, in local coordinates. Translate
the first by one unit in y and invert the second about
\((w-1,0,0)/2\). Both land on the same two physical diagonals.
[SkewBands](HP3D/SkewBands.lean), [SkewFace](HP3D/SkewFace.lean)
and [SkewTally](HP3D/SkewTally.lean) verify separation and counts.
If there are N columns in all and H holes, the retained set has
\(2N-H\) sites. [SkewDelete](HP3D/SkewDelete.lean) bounds the
ordered loss by 24 per unused site, reduced to 18 per hole
because these are outer sites. Add back the volumes of the two
hole sets. This leaves a lower bound on retained volume of
\[
 21N-18H-27(4wn-N)-84(w+2n)
  +\mathrm{vol}(D_0)+\mathrm{vol}(D_1).
\]

[SkewPartition](HP3D/SkewPartition.lean) and
[SkewRefund](HP3D/SkewRefund.lean) sum the within-band and
transverse bounds, then take one assignment attaining the mean
on each face. [SkewReserve](HP3D/SkewReserve.lean) uses
\(H_i\le N_i p+\delta B\) in every row of a slot of B gaps.
For minimum width W and margin P assume \(2w-W\le P\),
\(s+6\le P\), \(n,w\le B\). The difference between the total
tangents on a face and the transverse credit is at most
\(5(nP+B+\delta nB)\). Combining both faces,
[SkewJoint](HP3D/SkewJoint.lean) bounds twice the sum of
the row demands by the retained volume plus
\(300(nP+B+\delta nB)\). No walk is assumed in this estimate.

## Physical skew rows

[SkewArea](HP3D/SkewArea.lean) identifies the occupied set
with the columns of the bit pattern. For a pair descend the
first column, step between bases and ascend the second. For
three columns, with a possibly short first column, descend it
and then follow
\[
              00,\ 20,\ 10,\ 11,\ 21
\]
starting at its base. The first step uses the distance-two
edge. [SkewTriple](HP3D/SkewTriple.lean) proves this for either
parity of the first column. Interchanging the first and last
columns and reversing the path handles a short last column.
[SkewRibbon](HP3D/SkewRibbon.lean) attaches full pairs to a full
end by induction. The resulting run occupies exactly the sites
used in the estimate, with its outer endpoints exposed.

[SkewRails](HP3D/SkewRails.lean) connects the two vertical rays
at adjacent columns. If one endpoint is lower, first take one
vertical step there. The remaining steps use the equal-height
ladder in either direction. [SkewRegion](HP3D/SkewRegion.lean)
uses the inverse column index \(x-z_{\rm physical}+z_{\rm band}\)
to keep the interiors disjoint. [SkewWalk](HP3D/SkewWalk.lean)
preserves both exposed ends under joining, and uses at most
six segments per gap. [SkewParse](HP3D/SkewParse.lean) finds
the actual traversed subword in either phase. Intervening
singleton H's are traversed by the joins and need no credit.

## Connecting the bands

[SkewMarch](HP3D/SkewMarch.lean) moves from column X to Y
on one band at fixed height with one run of distance-two steps
and at most one single step. In [SkewArm](HP3D/SkewArm.lean),
start with a ladder between the endpoint and the next column,
then march to the exterior. This uses any length of at least
\(|Y-X|\) for \(|Y-X|\ge2\) in at most seven segments.
[SkewPad](HP3D/SkewPad.lean) proves clearance of the final
vertical ray at either end.

[SkewAnchor](HP3D/SkewAnchor.lean) selects X equal to twice
the rail abscissa (lower diagonal) or one less (upper).
The first positive-face band enters on its lower diagonal,
the first negative-face band on its upper one. Always depart
on the opposite diagonal. This makes consecutive tips on
the same rail adjacent in the third coordinate. The first tip
has third coordinate zero. [SkewLaunch](HP3D/SkewLaunch.lean)
uses all but ten of the P reserved gaps on each side of each
selected subword. [SkewRoute](HP3D/SkewRoute.lean) inducts
backward through the exact intervening strings. The tilted
bands are disjoint because their diagonal pairs are disjoint.
[SkewStack](HP3D/SkewStack.lean) obtains a chain in either
orientation for any shifts, with at most \(6nB+23n-9\) segments
before joining to the central gap and final descent.

## Capping the board and passing to the limit

[SkewExit](HP3D/SkewExit.lean) steps beyond the final rail,
rises, travels two more columns outward and descends. If the
last rail is on the entrance side its third coordinate differs
from zero, so the entrance ray is clear. [SkewZone](HP3D/SkewZone.lean)
bounds all band heights in absolute value by \(w+2n+3\).
[SkewCap](HP3D/SkewCap.lean) and [SkewMeet](HP3D/SkewMeet.lean)
use a terminal descent of at least twice that radius, giving
the required extremal endpoints in the two physical frames.

Write \(N=t.n,\ B=t.width,\ n=N-8,\ M=B-2P\). Each half has
\(NB-1\) gaps. [SkewCrop](HP3D/SkewCrop.lean) takes the first
\(nB-1\) of these for the scheduled rows. The final \(8B\)
gaps suffice for the exit since \(n,w\le B\).
[SkewInput](HP3D/SkewInput.lean) and
[SkewSetup](HP3D/SkewSetup.lean) take the inner M gaps in
every slot. Each full panel, before trimming to the selected
runs, has exactly \(M-\#\mathrm{positive}\) covalent H pairs.
The total of the positive counts is bounded by that in the
half because the panels occupy disjoint scheduled slots.
[SkewBridge](HP3D/SkewBridge.lean) verifies the full turn
budget and subtracts the covalent bonds from the actual volume.
[SkewFinite](HP3D/SkewFinite.lean) yields
\[
 2NM(V-\delta)\le\mathrm{value}(t)+
   (200+16|V|)(NP+B+\delta NB).
\]

[SkewSize](HP3D/SkewSize.lean) chooses \(d=\lfloor\delta B\rfloor\),
\(P=10d\), \(s=2\,\mathrm{span}\). For
\(H=\lfloor M\chi\rfloor\), let \(W=H-2d\) and
\(w=\lfloor(H+5d)/2\rfloor\). Uniform width estimates at
tolerance \(\delta/2\) give all the required margins.
[SkewEarns](HP3D/SkewEarns.lean) uses these choices once
\(\delta N\ge40000\), divides by \(2NB\), passes to the common
filter, and then takes arbitrarily small positive tolerances.
Thus **Skew.earns** holds on every candidate profile and
**Skew.offer4** proves offer 4 unconditionally.

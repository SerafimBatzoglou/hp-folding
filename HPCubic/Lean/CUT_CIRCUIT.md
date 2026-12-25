# Closing the four tracks

This is the geometric continuation of [the winning cut](CUT_DRAWING.md).
The statement [canonical_suffices](CubicHP/CutCanonical.lean)
reduces the 199/500 guarantee to drawing the tracks in one orientation
and computing the assembled candidate in polynomial time. This file
proves the assembly conditional on those drawings.

## The local specification

Write \(o=0,1\) for parity and \(b=0,1\) for layer. Each track has
\(n\ge1\) markers. Write \(t=n-1\), and let \(A,B\) be the times of
its first and last markers in chronological order. The duration is
\(d=B-A\). In the forward direction the local time of a marker
at time \(s\) is \(s-A\). In reverse it is \(B-s\), and the
marker order is reversed. Read the letter at the corresponding
original time modulo the padded period. Padding carries no H.

A canonical track is a simple unit-step run on times \(0,\ldots,d\)
visiting \((i,i,0)\) at the local time of its \(i\)-th marker, starting
with index zero. Every site must satisfy

\[
 x\le y,\quad z\le0,\qquad
 y>0\ \text{or}\ x=y=0,\qquad x<t\ \text{or}\ x=y=t .
\]

It must also exhibit distinct nonconsecutive HH contacts inside the
run totaling at least the sum of the bonuses on marker indices
\(1,\ldots,n-4\), an empty set for \(n\le4\). No contact with
another track counts here. In reverse order those indices map to
\(n-2,\ldots,3\), exactly the other clipping convention. The map
is injective, giving the same sum as the scheduled strip.

## Placing the track

For reverse readings, read the path backwards and apply
\((x,y,z)\mapsto(t-y,t-x,z)\). This involution interchanges the
two boundary clauses and preserves the other two inequalities.
The map on contact pairs is \((i,j)\mapsto(d-j,d-i)\). It preserves
separation and adjacency, and applying it twice gives the same pair
because both times are in range. Thus all contacts survive.

Next, leave layer zero in place and send layer one through
\((x,y,z)\mapsto(t-y,t-x,1-z)\). When \(o\ne b\), follow this
by \((x,y,z)\mapsto(y+1,x,z)\). All maps preserve the six directions.
The resulting centers are precisely the [scheduled centers](CubicHP/CutContact.lean).
The sign test \(z\ge1\) identifies the layer. The test \(y<x\)
identifies the exclusive OR of parity and layer. Hence the four
tracks are mutually disjoint.

The upper turns have interiors in
\[
 U=\{y>t,\ x\ge t\}\ \cup\ \{x>t+1,\ y\ge t\}.
\]
The bottom links have interiors in
\(F_0=\{x=1,\ y<0\}\) and \(F_1=\{x<0,\ y=0\}\).
Substitution of the placement formulas into the boundary clauses
excludes all three sets. For instance, before the exchange,
\(y>t,\ x\ge t\) would force \(x=y=t\). After the exchange, a
point in \(F_0\) would need \(y=0,\ x<0\) before the exchange,
forcing \(x=y=0\). The upper-layer transformation interchanges the
same boundary clauses on the horizontal coordinates.
See [the reflection proof](CubicHP/CutMirror.lean) and
[placement and clipping](CubicHP/CutCanonical.lean).

## Joining and closing

[CutSplice](CubicHP/CutSplice.lean) treats the first and last times
of each outside piece as included. A gap of \(m>0\) edges requires
a simple bridge with its endpoints equal to the two adjacent endpoints.
Use only its open interior when defining the joined path. Injectivity
follows from the three separate injectivity statements and pairwise
disjointness of their regions. The endpoint equalities handle steps
crossing a piece boundary. For the last bridge repeat time zero at
the period and require injectivity only before the period. This proof
also covers a bridge of one edge and a piece consisting of one point.

Each upper turn has even length at least eight by the omitted middle
markers. The [verified turns](CubicHP/Bends.lean) lie in disjoint
parts of \(U\), distinguished by the predicate
\(x>t+1\) or \(z=2\) or \((x=t,\ z=1)\). This joins the lower and
upper tracks of each parity into a [single row](CubicHP/CutTracks.lean).
Both bottom gaps are odd. Rotate the verified link from \((1,0,0)\)
to \((0,0,0)\) by the maps
\[
 (x,y,z)\mapsto(z+1,y,x),\qquad (x,y,z)\mapsto(y,z,x).
\]
These give the connections down from \((1,0,1)\) and \((0,0,1)\)
respectively, with interiors in the disjoint sets \(F_0,F_1\).
Those regions miss \(U\) even for \(t=0\).
[CutZones](CubicHP/CutZones.lean) proves the separations and
[CutCircuit](CubicHP/CutCircuit.lean) joins the rows and closes the loop.

Finally the two track certificates in each row occupy disjoint time
intervals. Translating the second by its start time relative to the
row and taking their union adds their counts. No bonus on a turn
or link is used. This yields the full [drawing certificate](CubicHP/CutAssembly.lean)
and hence the previously proved cut score.

## Independent replay

Run the following from this directory after building.

~~~sh
python3 -B check_cut_turns.py
python3 -B check_row_edits.py
python3 -B check_row_joins.py
~~~

[The turn replay](check_cut_turns.py) compares coordinates from
[Lean's splices](CheckCutTurns.lean), with ordinary tracks at unequal
spacings, against the original Python drawer and connector formulas.
All 2,592 circuits and 643,104 edges agreed, with a separate check for
unit steps and no repeated site before closure. Widths start at one,
turn lengths at eight and link lengths at one. Both reading choices
vary independently. This test supplies the times directly.

The route and join replays separately check the canonical clearance
inequalities on the Python drawings for 30,292 forced offers and
61,009 clipped tracks across all 5,625 ordered pairs. These finite
checks help test that the new hypothesis is appropriate. The
arbitrary-length local route proof and the polynomial-time circular
position evaluator remain open.

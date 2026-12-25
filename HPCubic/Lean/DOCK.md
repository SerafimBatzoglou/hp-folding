# Attaching an unbounded double

[DoubleTime](CubicHP/DoubleTime.lean) proves that a single local strip
constructor suffices for both orientations and both placements in
[SHIFT_DOUBLE](../SHIFT_DOUBLE.md). Its hypothesis is `Double.Interior`.
The implication includes the machine bound for the entire attachment.

## Time and contact requirements

Use the ordered physical times from [DoubleTimes](CubicHP/DoubleTimes.lean).
Discard the first primary, giving $h+1$ even times $u_0,\ldots,u_h$,
with $u_0\ge4$. If the last secondary has time $D-1$, reserve it.
Otherwise skip the first secondary. The remaining $h+3$ odd times
$v_0,\ldots,v_{h+2}$ start after $u_h$ and end at most at $D-3$.
Write $e=u_0$ and $b=v_{h+2}$. All these times use the original clock
of the branch. [DoubleSamples](CubicHP/DoubleSamples.lean) checks
selection, parity and spacing.

The strip must cover $[e,b]$, start at $(0,0,0)$ and end at $(0,0,1)$.
It needs $3h$ contacts, less one if $u_h+1=v_0$. This equality forces
the reserved-corner case since otherwise there would be another odd
secondary strictly between the two times. Time zero and $D-1$ then
carry H. The placement makes them adjacent, so the missing contact
is replaced. This edge is new because every earlier pair ends by $b$.
[DoubleCredit](CubicHP/DoubleCredit.lean) explicitly restricts the
H predicate of the strip to times at least $e$.

## Geometric argument

For all points of the strip require
\[
  x\ge0,\quad y\ge-1,\quad x+y\ge0,\quad -1\le x-y\le2.
\]
At $x=y=0$ also require $z\le1$. Write $s=0$ for the standard
placement and $s=1$ for the shifted one. Interchange $x,y$ first for
descent, then place each point at $(-1-s-y,2-s+x,z-1)$. This is an
injective lattice isometry. Its second coordinate minus the first is
$3+x+y\ge3$. The sum belongs to $[-2s,3-2s]$ on ascent and
$[-1-2s,2-2s]$ on descent, precisely the assigned bands.
[DoublePlace](CubicHP/DoublePlace.lean) also checks the absolute
clearance conditions of the half-open branch region.

The approach visits the origin and the point just below it, descends
the $(0,1)$ column to height $1-e/2$, crosses to $(-1,1)$ and climbs
to height $-1$. One step reaches the placed strip for either choice
of $s$. All approach points before the strip have coordinate difference
at most two. The return leaves the strip by climbing from its terminal
to height $(D-b-3)/2$, crossing one step to the right and descending
to height zero. The remaining vertices are $(0,1,0),(1,1,0)$.
The rising ray is clear by the condition at $x=y=0$, and the other
return points have coordinate difference at most two. Approach and
return can have a common projection only at disjoint heights.
[DoubleDock](CubicHP/DoubleDock.lean) verifies even the zero-height
detours. [DoubleTrail](CubicHP/DoubleTrail.lean) joins the closed
intervals at shared endpoints and proves the combined walk is simple.

## Reproduction

Run `python3 -B check_dock.py`. The test takes unshifted strips
from [turn_contacts.py](../turn_contacts.py) and inverts the placement.
Lean computes the times and attaches the supplied strip in all four
ways. All 576 walks and 95,168 sites matched. Independent checks covered
28,512 required contacts and 96 covalent bottom links. This regression
tests the attachment. It does not certify the supplied strip interiors.

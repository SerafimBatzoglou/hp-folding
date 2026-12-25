# Exchange and adjacent turns

[TrackExchangeTime](CubicHP/TrackExchangeTime.lean) discharges
100, 101 and 161. [TrackAdjacentTime](CubicHP/TrackAdjacentTime.lean)
discharges 109, 110, 140 and 148–151. These include all three
optional-dummy cases left by the fixed drawing reduction. The paths
follow [exchange.py](../exchange.py) and [adjacent.py](../adjacent.py).

## The common reset

Write \(0,u,d,n\) for the unedited marker times in the local
frame. Marker one is deleted. The edited pins come at \(0,d,d+2\),
with another at \(n\) if \(n>d+2\). Indeed, the final gap is
either short or the optimizer inserts a dummy at \(d+2\).
[TrackTurnReset](CubicHP/TrackTurnReset.lean) proves this by
reading the actual slot list. All charges lie on the first edited
gap, and \(0,u,d\) all carry H. No H is needed on a dummy.
A strict drawing through marker two can therefore be extended
by ordinary ladders, proved in [TrackTurnPay](CubicHP/TrackTurnPay.lean).

## Geometry in reusable pieces

[TrackArc](CubicHP/TrackArc.lean) proves a joining rule for two
pieces with adjacent endpoints and disjoint sets of allowed sites.
An arch replaces a horizontal edge by two vertical runs and a
single crossing between the columns. [TrackZig](CubicHP/TrackZig.lean)
replaces a vertical edge by a staircase and its reversal in the
adjacent layer. After \(j\) steps the horizontal displacement is
\((-\lfloor j/2\rfloor,\lceil j/2\rceil)\). Its coordinate sum
is either zero or one. Both pieces work with arbitrary admissible
lengths.

The entrance has \(x\le0\) and \(0\le x+y\le1\). Both turns then
start a staircase at \((0,2,0)\) and return below it at
\((0,2,-1)\) at time \(c\). This part stays at \(x\le0\) and
\(2\le x+y\le3\). From there climb through columns \((1,2)\)
and \((1,1)\), using depth at least one, to reach \((1,1,0)\)
at time \(d\). The last two steps visit \((1,2,0)\) and
\((2,2,0)\). The three regions are disjoint, and the final
point is the only one with coordinate sum four.
[TrackTurnEnd](CubicHP/TrackTurnEnd.lean) proves this separation.

## Contact witnesses

In an [exchange](CubicHP/TrackExchange.lean), \(t,c\) are the first
two intermediate H times between \(u\) and \(d\). The entrance
descends and returns to \((0,1,-1)\) at time \(u\), extends a
vertical edge at \((-1,1)\) by a staircase, and reaches
\((0,1,0)\) at \(t\). The shared staircase starts at \(t+1\).
The four contacts are \((0,t),(u,t),(u,c),(t,d)\).

In an [adjacent turn](CubicHP/TrackAdjacent.lean), \(t\) is inside
the first gap. The first arch reaches \((0,1,0)\) at \(t\).
An arch through \((-1,1),(-1,2)\) leads into the shared staircase
at time \(u\). Three contacts always occur, namely
\((0,t),(t,u),(t,d)\). If the next gap has a usable interior H
at \(c\), the vertical pair \((u,c)\) is a fourth contact. An
immediate H after the next marker supplies \((u,d+1)\). Both can
be earned together. If the second gap lacks a suitable interior
H, take \(c=u+1\). This vertical edge is consecutive and is
excluded. The immediate H then pays the fourth contact.

[TrackTwoProbe](CubicHP/TrackTwoProbe.lean) and
[TrackContactClock](CubicHP/TrackContactClock.lean) prove the
spacing of actual H times in both row orientations. In particular,
labels 5 and 15 use the second intervening H. The other usable
labels use the first. [TrackExchangeTags](CubicHP/TrackExchangeTags.lean)
and [TrackAdjacentTags](CubicHP/TrackAdjacentTags.lean) verify the
physical masks, the entry requirements and the exact charge for
each alternative. [TrackAdjacentClock](CubicHP/TrackAdjacentClock.lean)
transfers them to the board. The polynomial time proofs include
reading the optimizer's row and timestamps and evaluating each
[geometric piece](CubicHP/TrackArcTime.lean).

## Cross-check

Run `python3 -B check_track_turns.py` after building. The replay
forced 18,180 physical offers, including 14,028 dummy insertions and
336 single-step fallbacks. It added large independent stretches and
compared the Lean and Python positions for 3,411 distinct exchange
and 7,470 adjacent drawings. All 599,381 positions matched. It also
checked the unit steps, pins, slab bounds, injectivity and 48,248
designated contact witnesses. The Lean audit requires both families
in the dependency graph of the successive theorem reductions.

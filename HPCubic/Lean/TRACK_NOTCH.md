# Stretching one of two cube edges

For tags 155, 156, 159 and 160 the six original markers are at
\(0,u,u+2,c,d,d+2\). The edited layout keeps just \(0,d,d+2\).
All times are even and \(u\ge2,\ c\ge u+4,\ d\ge c+2\).
In the early placement \(d=c+2\). In the late placement \(c=u+4\).
[TrackNotchClock](CubicHP/TrackNotchClock.lean) proves these facts
for the actual input, using [the checked masks](CubicHP/TrackNotchTags.lean).

## Walk

Start in the origin column. Descend to depth \(u/2\), cross to
column \((0,1)\) and rise to depth one at time \(u\).
The following sites, with depth written as negative height, suffice
to specify the rest of the walk.

| Time | Site |
| --- | --- |
| \(u+1\) | \((0,1,0)\) |
| \(u+2\) | \((0,2,0)\) |
| \(u+3\) | \((0,2,-1)\) |
| \(c\) | \((1,2,-1)\) |
| \(d-1\) | \((1,1,-1)\) |
| \(d\) | \((1,1,0)\) |
| \(d+1\) | \((1,2,0)\) |
| \(d+2\) | \((2,2,0)\) |

Of the two edges through time \(c\), at most one needs more than
a unit step. For an odd duration \(2r+1\), descend another \(r\)
steps, cross, then ascend \(r\) steps. This visits each site only
once because only one edge can use the column below \((1,2,-1)\).
When both durations are one the two placements coincide.
[TrackPocket](CubicHP/TrackPocket.lean) proves this middle portion.
The first part only uses the origin and \((0,1)\) columns and the
ground site at \((0,2)\). The last three sites are on the ground at
positive first coordinate. Thus the pieces are disjoint and only
the endpoint has coordinate sum four. [TrackNotch](CubicHP/TrackNotch.lean)
also verifies the slab and the named sites.

## Distinct nonconsecutive H contacts

Four pairs are always present,
\((0,u+1),(u+1,d),(u+2,d+1),(c,d+1)\).
Their time differences are at least three. The short occupied
gaps give H at \(u+1\) and \(d+1\). The other four times are
original markers, including two deleted ones.

* The early placement gives H at \(d-1\) and the pair \((u,d-1)\).
  Tag 155 also gives H at \(u+3\) and \(c\ge u+6\), so we add
  \((u,u+3)\) and \((u+3,c)\).
* The late placement gives H at \(u+3\) and the pair \((u,u+3)\).
  Tag 156 also gives H at \(d-1\) and \(d\ge c+4\), so we add
  \((u,d-1)\) and \((c,d-1)\).

This pays five for tags 159 and 160, seven for 155 and 156.
[TrackNotchScore](CubicHP/TrackNotchScore.lean) checks adjacency,
separation and strict lexicographic order of all counted pairs.
[TrackNotchTime](CubicHP/TrackNotchTime.lean) evaluates any site
in polynomial time from three original clocks. The comparison
\(c=u+4\) selects the edge to extend.

## Replay

Run `python3 -B check_track_notch.py` after building. The replay
forced 2,352 offers, compared the dispatched Python walk with Lean
and directly checked both Python edge formulas where applicable.
It checked 526 drawings with 33,482 positions and 3,627 distinct
per-drawing contact witnesses, including the common short case.

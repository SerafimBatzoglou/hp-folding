# Seven paths with stretchable edges

The five two-gap rules and the first two three-gap rules below
have base walks of at most sixteen steps. Only the heights of one
to three detours depend on the input. We check a finite certificate
once for each base walk and prove the result for all heights at once.

## How the check works

Write \(k\) for the number of edited gaps. Number the vertices of
the base walk from zero. For every edge \(i\) between vertices
\(i\) and \(i+1\) let \(h_i\ge0\), zero for a fixed edge.
The time of vertex \(j\) in the expanded path is

\[
 T(j)=j+2\sum_{i<j} h_i .
\]

A stretched horizontal edge goes down \(h_i\) levels, takes the
edge and comes back up. Edge 4 in rule 154 instead stretches a
vertical step. It takes \(h_i\) alternating steps north and west,
descends one level and retraces those steps on the lower layer.
Thus both types are simple unit-step walks of length \(2h_i+1\).
Their ends and all fixed vertices are unchanged.

[TrackRibbon](CubicHP/TrackRibbon.lean) uses the ray geometry of
[ElasticArc](CubicHP/ElasticArc.lean) with the slab test for these
longer paths. Assign each expanded edge all its sites except its
last. Cover them by boxes in \(x+y,y-x,z\). The outward ray
includes its root and the returning ray omits its root. The
[box definitions](CubicHP/ElasticRay.lean) allow arbitrary depth
or staircase length. For each box check

\[
 0\le x+y<2k,\qquad y-x\ge0,\qquad z\le0.
\]

For boxes belonging to different edges demand disjoint ranges
in at least one coordinate. [TrackRibbonRun](CubicHP/TrackRibbonRun.lean)
checks the junctions and proves by induction that no two edge
pieces can meet. The final point \((k,k,0)\) is outside all the
boxes by its diagonal sum.

[TrackRibbonScore](CubicHP/TrackRibbonScore.lean) checks a list of
distinct pairs of base vertices. Each pair must be adjacent in
space, differ by at least two in index, and have both endpoints
among the certified H vertices. Since \(T(j+1)\ge T(j)+1\),
the time difference remains at least two and distinct pairs
remain distinct. [TrackRibbonDraw](CubicHP/TrackRibbonDraw.lean)
combines this result with the pin and duration equalities. It also
compiles the fixed list of conditional edge evaluations into a
polynomial-time program.

## The seven certificates

The following letters specify the original marker gaps. All marker
times are H times, including those removed by the edit.

* S has length two with its intermediate H.
* R has length \(4+2a\) with an H one step from each end.
* B is a label 18 split at the second interior H, giving odd
  durations \(3+2a\) and \(3+2b\). Both boundary H's remain.
* A is an arbitrary initial gap of length \(2+2a\).

Each free parameter supplies one stretched edge, in order of
appearance. The table gives the internal pins and stretch indices
in the base walk, before the transformation by \(T\).

| Tag | Original gaps | Stretched edges | Internal pins | Contacts |
| --- | --- | --- | --- | ---: |
| 92 | SSRS | 5 | 4 | 5 |
| 94 | SBSS | 3, 5 | 10 | 6 |
| 95 | SSBS | 5, 7 | 4 | 6 |
| 96 | RSRS | 2, 7 | 6 | 6 |
| 97 | SRSR | 3, 9 | 8 | 6 |
| 152 | RSSRSS | 2, 9 | 4, 14 | 9 |
| 154 | ARSSRS | 1, 4, 12 | 8, 14 | 9 |

For example, tag 92 has marker times \(0,2,4,8+2a,10+2a\).
It keeps the middle pin at 4. Its pairs of base vertices
\((0,3),(2,5),(2,7),(3,8),(4,9)\) become the five pairs
\((0,3),(2,5),(2,7+2a),(3,8+2a),(4,9+2a)\).
All endpoints are original markers or guaranteed adjacent H's.
In particular the vertex at time \(7+2a\) is one step before
the end of R. No assumption is made about unspecified interior
letters.

[TrackRibbonRows](CubicHP/TrackRibbonRows.lean) gives all base sites
and pair lists. [TrackRibbonClock](CubicHP/TrackRibbonClock.lean)
proves the formulas for the heights from the physical input.
The Lean instantiations for [92](CubicHP/TrackRibbon92.lean),
[94–95](CubicHP/TrackRibbon94.lean), [96–97](CubicHP/TrackRibbon96.lean)
and [152, 154](CubicHP/TrackRibbon152.lean) check the original
masks, deletions, gross prices, all required H positions, diagonal
pins and duration. They incorporate the [time proofs](CubicHP/TrackRibbonTime.lean).
[TrackRibbonRoutes](CubicHP/TrackRibbonRoutes.lean) removes these
seven obligations from the main reduction.

## Reproduction

The Python generators supply explicit data and Lean proof scripts.
All certificate and instantiation claims are checked in Lean.
Run the following from this directory after building.

```sh
python3 -B ribbon_rows.py --check
python3 -B ribbon_bind.py --check
python3 -B check_track_ribbon.py
```

The replay forced 1,152 offers. It compared 67,630 positions on
924 drawings with the original Python generators and checked 7,733
contact pairs printed by Lean. When multiple physical inputs give
the same heights, each claimed contact must be an H pair in every
one of those inputs. Additional stress cases take all combinations
of heights from 0, 1, 2, 7 and 107.

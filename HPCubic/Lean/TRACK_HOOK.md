# Two entrances with a common ground return

Rules 90, 91 and 112–115 start with even marker times \(0,u,d,n\).
All original gaps are at least two, and \(n-d\ge4\).
The rules delete marker one. The required pins are therefore at
times \(0,d,n\). A selected interior H at time \(t\) lies at least
three steps from both ends of its own interval. We choose its first
interior H for labels 2, 3, 7, 13 and 17, and its second for 5 and 15.
The physical input and time inequalities follow from
[TrackHookTags](CubicHP/TrackHookTags.lean),
[TrackHigherTags](CubicHP/TrackHigherTags.lean) and
[the interior H clock](CubicHP/TrackContactClock.lean).

## Return from the middle pin

[TrackHookExit](CubicHP/TrackHookExit.lean) reuses
[the ground hook](CubicHP/GroundHook.lean) with \(h=(n-d-4)/2\).
Run its indices backwards from \(2h+2\) to zero between times
\(d\) and \(n-2\), inclusive. This starts at \((1,1,0)\),
visits \((0,1,0)\) at \(d+1\) and reaches \((0,2,0)\).
Finish through \((1,2,0)\) and \((2,2,0)\). The hook has
\(x\le1,\ y\ge1,\ 0\le x+y\le3\), with \(x+y<3\) or \(x\le0\),
so neither of the last two points occurs earlier. The proof works
at \(h=0\) too.

## Two entrances

Both reach \((0,1,-1)\) at \(u\), then \((1,1,-1)\) at \(d-1\).
Until \(d\), only the initial site lies on the ground. Thus the
entrance and return are disjoint. The new site at time \(n\) is
the only one with coordinate sum four.

* For [the hook rules](CubicHP/TrackHook.lean), \(u<t<d\).
  Descend from the origin to depth \(u/2\), cross to column
  \((0,1)\) and rise to depth one at \(u\). Use the arch through
  columns \((-1,1),(-1,2)\) from \(u+1\) to \(t-1\).
  Visit \((0,2,-1)\) at \(t\). Use another arch through
  \((1,2),(1,1)\) from \(t+1\) to \(d-1\). The two arches use
  disjoint columns at depth at least one.
* For [the higher rules](CubicHP/TrackHigher.lean), \(0<t<u\).
  At time two begin an arch at depth two from the origin column
  to \((0,1)\), reaching \((0,1,-2)\) at \(t\). From \(t+1\)
  to \(u-1\) make a staircase in \(x\le-1\) from depth two to
  depth one, starting and ending in column \((-1,1)\).
  Step to \((0,1,-1)\). If \(d=u+2\) step directly to \((1,1,-1)\).
  Otherwise insert an arch in columns \((0,2),(1,2)\). This arch
  is separated from the earlier staircase by the diagonal sum.

## Contacts

Every rule earns \((0,d+1)\) and \((u,d+1)\). The hook earns
\((u,t)\) and the higher entrance earns \((t,u)\).
All three differences are at least three. In addition, an
outgoing H at \(d-1\) can touch \(u\) on the hook, and one at
\(n-1\) can touch \(d\) on either route.

| Rule | Selected interval | Additional pairs | Contact count |
| --- | --- | --- | ---: |
| 91 | first | none | 3 |
| 90 | first | \((d,n-1)\) | 4 |
| 112 | second | none | 3 |
| 113 | second | \((d,n-1)\) | 4 |
| 114 | second | \((u,d-1)\) | 4 |
| 115 | second | both | 5 |

[TrackHookScore](CubicHP/TrackHookScore.lean) and
[TrackHigherScore](CubicHP/TrackHigherScore.lean) verify
strict pair order, both H endpoints, separation and adjacency.
The [hook](CubicHP/TrackHookTime.lean) and
[higher](CubicHP/TrackHigherTime.lean) cost proofs use bounded
marker and H queries, arithmetic and the timed ground-hook evaluator.

## Independent replay

Run `python3 -B check_track_hook.py` after building. It forced 11,760
offers and compared 365,862 Lean positions with the original
Python generators on 6,550 drawings. The replay checked 23,870
contact witnesses and all six possible combinations of entrance,
shortest return and direct middle step.

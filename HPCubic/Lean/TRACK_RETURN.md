# Returning to the first corner

[TrackReturnTime](CubicHP/TrackReturnTime.lean) certifies tags 116,
117, 124 and 125. All four use [return_corner](../tiles.py) with
different conditions on the input. The construction is explained
in [RETURN](../RETURN.md).

## Path

Let \(0,u,d,n\) be the four marker times in pricing order before
deleting marker one. The input supplies even gaps of at least
two steps, with at least four steps in the final gap.
[TrackTwoGap](CubicHP/TrackTwoGap.lean) proves that the edited
pins occur at \(0,d,n\). Use depth below the ground plane.

* From the origin, descend to depth \(u/2\) and cross to column
  \((0,1)\), returning to depth one at time \(u\).
* Go to column \((1,1)\) at depth one by time \(d-1\). If
  \(d-u=2\), take one step directly. Otherwise use the two
  columns \((0,2),(1,2)\) with maximum depth \((d-u)/2-1\).
  Rise to the first edited pin at time \(d\).
* At \(d+1\) visit the ground at \((0,1)\). To reach the
  ground at \((0,2)\) at time \(n-2\), go directly when
  \(n-d=4\). Otherwise use the arch in columns \((-1,1),(-1,2)\)
  with maximum depth \((n-d-6)/2\). Finish through \((1,2)\)
  on the ground.

[TrackVia](CubicHP/TrackVia.lean) allows the same site evaluator
whether an intervening arch exists or vanishes. The proof checks
the direct step in the latter case and disjointness of the three
pieces otherwise. [TrackReturnParts](CubicHP/TrackReturnParts.lean)
constructs both halves, and [TrackReturn](CubicHP/TrackReturn.lean)
separates them. In particular, the second half uses only the
ground and the negative first-coordinate columns. It avoids
the origin and the first edited pin, the only ground sites of
the first half. Only the final site has coordinate sum four.

## Contacts

The actual masks, checked in [TrackReturnTags](CubicHP/TrackReturnTags.lean),
force an H at \(d+1\). It touches times zero and \(u\), with
both index differences at least three. An outgoing H at \(d-1\)
adds a contact with \(u\) when the middle gap is long. An outgoing
H at \(n-1\) adds a contact with \(d\). Both conditions are
independent.

| Tag | Middle outgoing | Last outgoing | Required contacts |
| --- | --- | --- | ---: |
| 124 | unused | unused | 2 |
| 116 | required | unused | 3 |
| 125 | unused | required | 3 |
| 117 | required | required | 4 |

[TrackWitness](CubicHP/TrackWitness.lean) builds an edge set in
reverse lexicographic order. Each new pair is strictly smaller
than every member already present. This proves distinctness even
when some of the contacts are omitted. [TrackReturnScore](CubicHP/TrackReturnScore.lean)
applies the rule to the four pairs. The machine uses only original
marker times and the two time comparisons for each optional arch.

## Replay

Run `python3 -B check_track_return.py` from this directory after
building. The test forced 15,960 offers and exercised all four
combinations of arch presence, including 23 drawings with neither
arch. It matched 237,100 positions on 4,192 distinct Lean drawings
and checked 12,626 contact witnesses as well as all pins, unit steps,
injectivity and the strict outer slab.

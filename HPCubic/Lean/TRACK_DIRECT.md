# Direct and relaxed turns

The eight rules of [TrackDirectTags](CubicHP/TrackDirectTags.lean)
keep the pins at \(0,d,n\). Their first two original markers after
zero occur at \(u\) and \(d=u+2\). Here \(u\ge2,\ n\ge d+4\),
and \(u,n\) are even. All rules delete marker one. Rules 104 and
105 also delete a marker at \(d+2\).

## Walk

Descend from the origin to depth \(u/2\), cross to the next
column and ascend to \((0,1,-1)\) at \(u\). Then visit
\((1,1,-1),(1,1,0),(0,1,0)\) and reach \((0,2,0)\) at
\(d+2\). This keeps all earlier sites in rows zero and one.

If \(n=d+4\), visit \((1,2,0),(2,2,0)\) and stop. Otherwise
choose an odd time \(t\) with \(d+3\le t\le n-3\).

1. Starting at \(d+2\), take \((t-d-3)/2\) steps on the ground,
   alternating north and west starting north. Descend one step
   and retrace the staircase at depth one, arriving at
   \((0,2,-1)\) at time \(t\).
2. Descend a further \((n-t-3)/2\) steps, cross to the next
   column and rise to \((1,2,-1)\) at \(n-2\).
3. Rise to the ground at \(n-1\) and step to the endpoint.

The staircase lies in \(x\le0\), in the top two layers.
The crossing arch uses deeper layers except at its ends,
with the far end at \(x=1\). All exit sites have \(y\ge2\),
with \(2\le x+y\le3\) until the endpoint. This proves
separation from the entrance. [TrackDirectExit](CubicHP/TrackDirectExit.lean)
checks both degenerate detours, and [TrackDirect](CubicHP/TrackDirect.lean)
joins the pieces and verifies the pins and slab.

## Clocks and contacts

Take \(t=d+3\) unless the rule selects the second retained H
inside the interval starting at \(d\). That happens for labels
5 and 15, and for label 18 on rules 98, 99 and 158. Label 18
on rule 103 uses the fixed time. The short exit ignores \(t\).

The strengthened [second-probe lemma](CubicHP/TrackTwoProbe.lean)
works in either reading direction. The second interior H comes
at least three steps after the marker, because the first and
second interior H's have the same parity. If the last interior
H has an indirect exit, its distance to the next marker is at
least three. With at least three interior H's, even a direct exit
leaves the second H at least three steps from the marker. This
last case covers label 18. The argument uses ordered retained
positions and their parities, independent of the actual gap sizes.

The pairs \((0,d+1),(u,d+1)\) are mandatory. There are four options.

* A long first interval beginning with H at time one adds \((1,u)\).
* When the indicated \(t\) is an H with enough room for the detour,
  add \((u,t)\). This includes \(d+3\) for the four-interval rules.
* An outgoing H gives \((d,n-1)\).
* In the four-interval rules the deleted H at \(d+2\) also
  touches \(n-1\), with \(n\ge d+6\).

| Rule | First | Interior or outgoing | Extra at the deleted H | Required |
| --- | ---: | ---: | ---: | ---: |
| 98, 108 | 0 | at least 1 | 0 | 3 |
| 99 | 0 | 2 | 0 | 4 |
| 102 | 1 | 0 | 0 | 3 |
| 103 | 1 | 1 | 0 | 4 |
| 104 | 1 | 2 | 1 | 6 |
| 105 | 0 | 2 | 1 | 5 |
| 158 | 1 | 2 | 0 | 5 |

[TrackDirectScore](CubicHP/TrackDirectScore.lean) verifies all
pairs in strict lexicographic order. [TrackDirectClock](CubicHP/TrackDirectClock.lean)
derives the timing and H conditions for both word lengths.
[TrackDirectPaid](CubicHP/TrackDirectPaid.lean) links the charge
and pin clocks to the original input. [TrackDirectTime](CubicHP/TrackDirectTime.lean)
computes the walk in polynomial time with marker queries, a
bounded probe and a constant number of arithmetic operations.

## Replay

Run `python3 -B check_track_direct.py` after building. The replay
forced 1,368 offers and checked 548 Lean drawings with 25,746
positions and 2,322 per-drawing contact witnesses. It included
19 shortest exits and all four combinations of positive and zero
detours. It exercised both choices for label 18 with a second H
strictly later than the fixed time. The earlier turn replay also
passed after generalizing the second-probe lemma.

# Four contacts around a deleted marker

[TrackNarrowTime](CubicHP/TrackNarrowTime.lean) discharges
88, 89, 136 and 137 and proves that no two-gap cases remain.

Let 0, u, d, n be the original marker times. Delete the marker at u.
In each of the first two gaps select two odd H times. Write them
as a, b before u and c, w after u. The ordinary narrow rules take
the first two H's of each gap. The offset rules start with label 15
and skip the immediate H in the first gap.

[TrackThirdProbe](CubicHP/TrackThirdProbe.lean) checks the encoding
of label 15 in both readings. There are at least three retained
interior H's. The last one has distance at least three to the exit.
Strict increase and common parity put the second and third at
least two apart. The first is after time zero, so the second is
at least three. The proof uses the actual word indices even in
the reflected reading. [TrackNarrowTags](CubicHP/TrackNarrowTags.lean)
therefore supplies six gaps with lengths at least

    3, 2, 3, 3, 2, 3

between 0, a, b, u, c, w, d. Each excess is even.

## Finite geometry and unbounded lengths

[TrackNarrowRows](CubicHP/TrackNarrowRows.lean) checks all nine
paths of [narrow.FOUR](../narrow.py). The skeletons have the same
four contacts (a,u), (b,u), (u,c), (u,w). The elastic checker
verifies their sites, disjoint regions on separate edges, validity
of each expandable step, endpoints and the first-branch bounds.
All four pairs are distinct and separated by more than one step.

[TrackNarrowSelect](CubicHP/TrackNarrowSelect.lean) proves the
following first-match selection. Number the gaps from 1 to 6.
A stretch of height h adds 2h steps while preserving its endpoints.

| Row | Test after earlier rows fail |
|---|---|
| 0 | gap 6 has length 3 |
| 1 | gap 4 has length 3 |
| 2 | gap 3 has length 3 |
| 3 | gap 2 has length 2 |
| 4 | gap 5 has length greater than 2 |
| 5 or 6 | gap 6 has length 5 |
| 7 or 8 | all other cases |

In either of the last two lines the first row applies if gap 1
has length 3. Each selected row has the prescribed length on
its fixed gaps. Each other gap has nonnegative even slack and
one edge where all of it can be placed. Lean checks this for
arbitrary input lengths. Append the [ordinary ladder](TRACK_BEND.md)
from d to n. Rules 89 and 137 require its extra contact (d,n−1).
Evaluation uses a bounded number of choices followed by the proved
polynomial elastic and ladder evaluators.

## Reproduction

Run `python3 -B narrow_rows.py` and `python3 -B check_track_narrow.py`
after `lake build`. The replay forced 1,368 offers and supplemented
them with every combination of 0, 1 or 12 extra pairs in each gap
and three exit lengths. It exercised all nine rows and matched
253,833 positions on 3,109 drawings, checking 14,142 contact pairs.
The proof does not assume the correctness of either script.

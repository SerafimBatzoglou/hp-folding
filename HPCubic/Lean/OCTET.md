# Eight contacts at two omitted primaries

[OctetBranch](CubicHP/OctetBranch.lean) proves `Single.eight_solved`.
The reduction [one_suffices](CubicHP/OctetBranch.lean) now requires
only the extra single family, the doubles and the circular walk.

## Recovering marks from the schedule

Consider consecutive primary ranks $A,U,V,B$. The endpoints are
the two surviving markers in a single interval. The
[interface](CubicHP/SingleFamily.lean) provides $B$ inside the retained
list and its actual time. This is used explicitly in
[OctetSamples](CubicHP/OctetSamples.lean). A dummy endpoint does
not enter this argument.

For $j=0,1,2$ write $t_j(0)$ for the primary time measured from $A$.
Then $t_j(k)$ for $1\le k\le n_j$ is the time of the $k$-th following
secondary before the next primary. The three counts are $a,b,c$.
Each selected offset is an actual H. If there were an intervening
primary, the primary tally would strictly increase twice between
two consecutive ranks. Primary times are even, secondary times odd,
and the latter increase by at least two.

[OctetGaps](CubicHP/OctetGaps.lean) therefore gives

\[
 t_j(s)-t_j(0)\ge 2s-1,\qquad
 t_j(k)-t_j(s)\ge 2(k-s),\qquad
 t_{j+1}(0)-t_j(s)\ge 2(m-s)+1
\]

for the selected $1\le s<k\le n_j$ and $s<m\le n_j$. The last bound
also holds for $m=n_j+1$ when the last secondary does not immediately
precede the primary. In this case their odd separation is at least
three. This extra allowance only affects the tail of an interval.
It never authorizes selection of a nonexistent H.

## Drawing the four cases

[OctetPath](CubicHP/OctetPath.lean) selects the same paths as
[OCTET](../OCTET.md) on the timed alternatives used in this theorem.
Entries below are one-based secondary offsets after each primary.

| Route | After A | After U | After V | Condition |
|---|---|---|---|---|
| 0 | 3,4,5,6 | none | 2,3,5 | $a,c\ge7$ and $V-U=2$ in time |
| 1 | 4,5 | none | 2,3,4,5 | $a,c\ge7$ and $V-U>2$ in time |
| 2 | 3 | 3,5 | 2,3,4 | remaining cases with $c\ge6$ |
| 3 | 3,4,5 | 3,4 | 2 | remaining cases with $c<6$ |

The first two rows need no middle secondary. The second row has
middle gap at least four by parity. Row 2 uses a first count of at
least four, or three with the extra exit allowance. Row 3 uses the
same alternative in the last group. The checked eligibility test
guarantees the other counts.

The inequalities above verify all the minimum gaps of the selected
row, including the sole fixed gap of row 0. Each surplus is even.
[OctetRows](CubicHP/OctetRows.lean) checks the base paths and
the eight contacts by kernel reduction. [ELASTIC](ELASTIC.md)
preserves their positions for every extension. All time accesses are
at a fixed primary rank plus a constant offset. The polynomial-time
proof composes these accesses with the tests and route evaluator.

## Reproduction

Run `python3 -B octet_rows.py` and `python3 -B check_octet.py`.
The latter compares the actual Lean paths with the original Python
selection and drawing, checks the region and walk, then verifies four
nonconsecutive contacts at each of $U,V$ using only the selected
secondaries. The 465 paths included 90 three-secondary exceptions,
54,061 sites and 3,720 required contacts. All four routes matched.

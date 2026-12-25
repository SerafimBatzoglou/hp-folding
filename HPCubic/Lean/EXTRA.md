# The last single family

The [extra single](CubicHP/ExtraPath.lean) pays $2q+1$ for $2\le q\le28$.
Write $u_0,\ldots,u_{q-1}$ for the increasing even primary times and
$v_0,\ldots,v_{q+2}$ for the later increasing odd secondary times.
The initial H is at zero and the end $D$ is even. The interface gives
all these samples, via [DoubleTimes](CubicHP/DoubleTimes.lean), after
clipping. The endpoint need not carry H. We can also discard $v_0$.

## Three cases with no route table

Write $n=q-1$. Consecutive $v$'s have gaps at least two.
Put $L=D-v_{q+2}$. The geometric primitives are proved in
[CLIMB](CLIMB.md) and [TIP](TIP.md).

1. When $L=1$, pair the $q$ primaries with the reversed times
   $v_q,\ldots,v_1$. All $2q-1$ links count because $v_0$ separates
   the last primary from $v_1$. At $D-1$ the return corner is
   $(0,1,0)$, adjacent to both the origin and the first anchor
   $(0,1,-1)$. The two new pairs have different left times $0,u_0$
   and end later than any old pair. Both are nonconsecutive.
   [ExtraCorner](CubicHP/ExtraCorner.lean) proves the two insertions.
2. When $L\ge3$ and $u_0\ge4$, prepend a virtual primary at time two.
   Use the depth-one extra arm on these $q+1$ primaries and
   $v_1,\ldots,v_{q+2}$. Of the $2q+1$ paired and cross links
   between the two arms, skip the first pair. All $2q$ others
   have genuine endpoints. The additional outer corner at $v_1$
   touches the last primary, with separation at least three.
   [ExtraStart](CubicHP/ExtraStart.lean) proves the extra pair is
   fresh by excluding time $v_1$ from the earlier ledger.
3. When $L=3$ and $u_0=2$, use the ordinary depth-one extra arm
   on the given primaries and $v_1,\ldots,v_{q+1}$. This pays $2q$.
   At least five steps remain, so the third-last site is $(-1,2,0)$.
   It carries the H at $v_{q+2}$ and touches $u_1$ at $(-1,2,-1)$.
   The second primary exists because $q\ge2$.

## Exceptional long exits

This leaves $L\ge5$ and $u_0=2$. Use the sequence of marks
\[
  0,\ u_0,\ldots,u_{q-1},\ v_1,\ldots,v_{q+2},\ D.
\]
The first gap is fixed at two. The switch has minimum three,
the final gap has minimum five, and all internal gaps are even.

[ExtraIndex](CubicHP/ExtraIndex.lean) scans the 27 possible primary
gaps and remembers the last $k$ with $1\le k<q$ and $u_k=u_{k-1}+2$.
When such a gap exists it is fixed at two in the chosen row. All
other primary gaps may be any positive even length. When no such
gap exists we use index zero, requiring every internal primary
gap to be at least four. For $q=2$ only, in the absence of a short
primary gap, distinguish a short first secondary gap
$v_2-v_1=2$ (index two) from a longer one (index zero).
Index two allows the internal primary gap to be any positive even length.

[ExtraSpec](CubicHP/ExtraSpec.lean) defines these requirements
independently of the generated coordinates. [ExtraLong](CubicHP/ExtraLong.lean)
proves by induction over the primary and secondary ranges that every
chosen row fits the actual time stamps. The mark at each left
endpoint is an H. Every adjustable gap has even nonnegative slack.
[ELASTIC](ELASTIC.md) supplies injectivity, unit steps, the region
conditions, endpoint and actual contact count.

The [table](CubicHP/Extra/All.lean) has three rows each for heights
two and three and $q$ rows at height $q=4,\ldots,28$, giving 406 rows.
The original cases are in [FIVE](../FIVE.md), [SEVEN_LINKS](../SEVEN_LINKS.md),
[EVEN_ARMS](../EVEN_ARMS.md) and [RANK_TWO](../RANK_TWO.md).
For the larger heights the original index counts internal primary
gaps *after* the fixed one, so it equals $q-1-k$ even at $k=0$.

The kernel checks each route against its independently specified
gap list and the claimed $2q+1$ contact pairs, and combines the
individual proofs into coverage of every legal height and index.
Neither the Python generator nor enumeration of example slack
values is needed for the theorem. [ExtraTime](CubicHP/ExtraTime.lean)
compiles the fixed scan, the two table lookups and all four cases
from polynomial access to the physical times. The list lookup proof
works by induction on an arbitrary fixed list.

## Adversarial checks

[CheckElastic](CheckElastic.lean) replaces the last staircase of
height two, row zero, by a vertical detour. The local edge tests
still pass and all 23 sites agree at zero slack. Increasing just
the last gap by two creates coincidences at times 4 and 20 and
times 17 and 19. Lean checks both equalities and rejection of
this row, the wrong gap list, a repeated pair, a false contact
and an inflated count.

[check_extra.py](check_extra.py) compares actual Lean positions with
the original Python algorithm, checking spacing, occupancy, endpoints,
clearance and score independently. It gives no credit at $v_0$ or the
terminal. For late starts it also treats time two as polar.
All 1,758 paths matched across 396,772 sites and 64,248 required
contacts. Each exceptional row was tested three times. The other
540 walks included 162 with two contacts at the same corner,
54 using the third-last site and 324 with a virtual first level.

The [audit](Audit.lean) requires the transitive dependencies of
`doubles_and_circular` to contain every one of the 406 route proofs,
the branch selection proof and the compiled time bounds.
The [generator](extra_rows.py) checks all 27 serial batches and
the final coverage proof for byte-for-byte reproducibility.

# Plain and coupled singles

[CoupledBranch](CubicHP/CoupledBranch.lean) closes two of the seven
[family obligations](FAMILIES.md). Both constructions include the
walk, the claimed HH contacts and the polynomial-time coordinate
evaluation needed by the common compiler.

## Arbitrarily spaced climbs

Use zero-based levels, and write z for positive depth so the actual
third coordinate is \(-z\). The two arms have the following rays.

| Arm | Corner of level k | Anchor of level k |
|---|---|---|
| Outgoing | \((-k,k)\) | \((-k,k+1)\) |
| Returning | \((1-k,k+2)\) | \((-k,k+2)\) |

The outgoing arm starts at the origin, and the other arm is drawn
in reverse from \((0,2,-1)\). Its level-zero corner is unused.
The sums of the horizontal coordinates are 0, 1, 3, 2, respectively.
Thus each projection identifies the arm, the type of ray and the
level. The only nonexterior rays that occur are the starting center
and its corner. Every other projection has \(x+2\le y,\ x\le0\)
and \(y\ge1\) with \(0\le x+y\le3\), as required.

For each arm let a be its increasing sequence of even times in
outward order, through last level N. The first time on the outgoing
arm is positive. On the reversed arm it is zero. At time j take the
first k with \(a_k\ge j\), equivalently the number of times strictly
less than j. Put \(p=a_{k-1}\) for positive k and \(p=0\) at level
zero. When \(2j\le p+a_k\) use the corner ray at depth \(j-p\).
After that use the anchor ray at depth \(a_k+1-j\). The reversed
level zero just uses the anchor at depth one.

[Climb](CubicHP/Climb.lean) and [ClimbRun](CubicHP/ClimbRun.lean)
prove that this inverse lookup and these coordinates give a simple
walk. Each ray has strictly monotone depth in its occupied interval.
Even spacing gives equal depth on opposite sides of the middle step.
After reaching an anchor at depth one, the next step reaches the
following corner at depth one. The outgoing center is the only site
at depth zero. The two sets of projections are disjoint, including
when the arms have different numbers of levels.

## The odd tip

Let \(u_0<\cdots<u_n\) be the chosen outgoing times and
\(v_0>\cdots>v_n\) the chosen return times, indexed from the center.
The return clock is \(v_0-v_i\). The positive gap \(g=v_n-u_n\)
is odd. Extend each sequence of outward times by increments of two,
using
\[
       L=\lfloor(g+1)/4\rfloor,\qquad R=\lfloor g/4\rfloor
\]
new levels on the left and right respectively. Then
\(L=R\) or \(L=R+1\), and \(2L+1+2R=g\). The terminal outgoing
anchor is adjacent to the terminal return anchor in either case.
[Ra​isedPair](CubicHP/RaisedPair.lean) proves these identities.
[RaisedRun](CubicHP/RaisedRun.lean) follows the outgoing arm,
crosses in one step and follows the return arm backward. It reaches
\((0,2,-1)\) at time \(v_0\) and visits every specified anchor
at the required time.

## Exact payment

[ClimbLinks](CubicHP/ClimbLinks.lean) uses the ordered pairs
\[
      \big(u_{\lfloor(k+1)/2\rfloor},v_{\lfloor k/2\rfloor}\big)
      \qquad (0\le k\le 2n).
\]
For even k these are the paired anchors, and for odd k they are
the adjacent anchors on consecutive levels. The two time sequences
are strictly ordered, so the pair determines both indices and thus k.
All links except possibly the last have a return time strictly later
than the first return time in traversal order. This leaves at least
one intervening backbone step. When \(u_n+1<v_n\) the last link counts
as well.

For a plain branch with \(r=n+1\) primaries the input supplies
\(r+1\) subsequent secondary H's before the endpoint D. If the last
secondary is at \(D-1\), leave it for the corner, use the first r
secondary H's and keep just the first \(2n\) links. The corner
touches the starting H and gives one fresh contact. Otherwise skip
the first secondary, making the tip nonconsecutive. Use all
\(2n+1\) links. In both cases \(v_0\le D-3\) and the remaining
length is odd, so the proved ground return applies. This proves
\(2r-1\) for [PlainBranch](CubicHP/PlainBranch.lean), also at \(r=1\).

For the coupled rule let q be the number of real outgoing samples,
and set \(r=q+1\). Before the first sample there are at least three
secondary H's. Use the time x of the second one, and prepend the
artificial outgoing time \(x-1\). [BendSample](CubicHP/BendSample.lean)
proves \(x\ge3\), odd parity and a gap of at least three from x to
the first real outgoing H. It uses the primary prefix counts to
exclude any primary between consecutive primary positions. The
clock differences are measured on the actual word.

If \(x-1\) is polar, erase the first pair. At x the outgoing path
visits the corner \((-1,1,-1)\), which touches the first real
outgoing anchor \((-1,2,-1)\). This is a nonconsecutive HH contact.
Its later endpoint is still on the outgoing arm, making it distinct
from all retained links. When the last link must be omitted there
are still at least two levels counting the artificial one,
so the first link is present to be replaced. With the same two
exit choices the score is \(2q+1\).

## Machine and regression

[ClimbTime](CubicHP/ClimbTime.lean) computes the inverse lookup by
a bounded tally over the extended sequence. The number of virtual
levels is bounded by the gap, and each clock entry is obtained by
a sample query or a linear expression. Arithmetic and comparisons
of unary counts give the ray, level and depth. The compiler computes
signed coordinates on the chosen ray and uses the already checked
hook evaluator after the raised exit. The coupled version adds one
physical time query and a shift of the early indices.

Run `python3 -B check_climb.py` after building. The driver exports
each coordinate from the actual Lean drawing. The Python check uses
the original MIXED routine, tests the path and region, and checks
each claimed HH pair separately. Only the required samples and the
start are marked as H, leaving the artificial anchor polar. All
616 paths and 57,500 sites matched, including 168 coupled cases
and 22 covalent tips.

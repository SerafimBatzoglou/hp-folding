# Adjustable edges and the boosted and unit singles

[WideBranch](CubicHP/WideBranch.lean) proves `Single.boost_solved`
and `Single.unit_solved` using the same drawing. Its input is a marker
of time 0, $q$ primary H's at even times $u_0,\ldots,u_{q-1}$, $q+3$
later secondary H's at odd times $v_0,\ldots,v_{q+2}$, and the even end
time $D$. Here $1\le q\le3$. Time zero carries H. The terminal may be
a dummy. The required count is $2q+2$.

## Choosing the bend

Both tests in [SingleMenu](CubicHP/SingleMenu.lean) imply at least
three secondary H's between the start and $u_0$. Use the second one,
at time $x$. This applies the [UNIT_GAP](../UNIT_GAP.md) choice to
both branches and avoids a separate test of whether the third is tight.
The time is odd and at least two, so $x\ge3$. At least one more H
precedes $u_0$, and $u_0-x$ is odd, so $u_0-x\ge3$.

When $D-v_{q+2}$ is 1 or 3, use the short exit of [TIP](TIP.md) on
the primaries $x-1,u_0,\ldots,u_{q-1}$. The bend at $x$ pays for the
possibly polar first primary. This invocation needs $q>0$ at exit 3.
Parity forces every other exit to have length at least 5.

## Eighteen long-exit certificates

Use the ordered marks $0,x,u_0,\ldots,u_{q-1},v_1,\ldots,v_{q+2},D$.
Their initial gaps are at least $3,3$, with odd parity, the successive
primary gaps are positive even, the switch to $v_1$ is odd and at
least 3 because $v_0$ lies strictly inside it, and the remaining
secondary gaps are positive even. Each row gives baseline gaps and
indicates which may increase by any even amount.

* For $x=3$, choose by whether $u_0-x=3$ or $\ge5$. These are
  [UNIT_GAP](../UNIT_GAP.md) and [LONGER](../LONGER.md).
* For $x\ge5$, the baseline first gaps are 5 and 3, both extensible.
  Choose independently by switch length (3 or at least 5) and exit
  length (5 or at least 7). These four cases express the depth-three
  arm of [WIDER](../WIDER.md) as extensible edges.

[ElasticSelect](CubicHP/ElasticSelect.lean) verifies the gap arithmetic
and the correspondence to physical hydrophobic times in all six cases
at each height. [ElasticRows](CubicHP/ElasticRows.lean) contains all
coordinates and pairs of contact indices. [The generator](elastic_rows.py)
recovers them from the original algorithms. Lean checks the emitted
data by kernel reduction. Soundness does not require the generator
to have selected a particular drawing.

## Why checking a finite row suffices for unbounded lengths

An elementary directed edge $p\to q$ has two strands. For height
$h$, follow the first at radii $0,\ldots,h$ from $p$, then the
second at radii $h,\ldots,0$ from $q$. The length is $2h+1$.
A fixed edge requires $h=0$. The possible displacements at radius $j$ are

* vertical $(0,0,-j)$,
* plus $(-\lfloor j/2\rfloor,\lceil j/2\rceil,0)$,
* minus $(-\lceil j/2\rceil,\lfloor j/2\rfloor,0)$,
* inner, using minus below $h$ and plus at $h$.

The turn between the two strands is a translate of the original edge.
Each strand is simple by its depth or by the strictly increasing
difference $y-x$. Vertical strands require distinct projections.
Two ordinary staircase strands require distinct layers. In the mixed
case the outer root is one positive $x$ step from the inner root.
Interior points of the inner strand have smaller coordinate sum $x+y$
than all outer points. The inner tip has larger difference $y-x$ than
the entire outer strand, so even a change of staircase there is safe.
[ElasticRay](CubicHP/ElasticRay.lean) and [ElasticArc](CubicHP/ElasticArc.lean)
prove these claims in both traversal orders.

To compare *different* detours, assign the final vertex of each edge
to the next one. Bound each strand by a box in $(x+y,y-x,z)$.
Vertical strands keep the first two entries fixed and extend downward.
Stairs keep height fixed and extend toward increasing difference.
Their sum stays in the root sum plus $[0,1]$, $[-1,0]$ or $[-1,1]$,
respectively. Excluding the returning root increases the minimum
radius by one. Lean checks that the boxes of different edges are
separated on at least one axis, and that all half-open sites lie in
the allowed region. Its $x\le0$ condition excludes the final $(1,1,0)$.
[ElasticTrace](CubicHP/ElasticTrace.lean) joins the edges by induction.

An interval with $n$ base edges and $k$ adjustable edges uses the same
$h=\lfloor(\Delta-n)/2\rfloor$ on each adjustable edge. The checked
clock identity $\Delta=n+2kh$ places the next mark exactly at its
specified time. All intervals here have $k=0$ or 1 and $\Delta\ge2$.
[ElasticClock](CubicHP/ElasticClock.lean) proves the mark positions and
duration. [ElasticProof](CubicHP/ElasticProof.lean) maps the listed
distinct index pairs into distinct time pairs. Both indices precede
the terminal and carry H. Strict increase with spacing at least two
excludes backbone edges. Adjacency is tested at their fixed sites.

[ElasticTime](CubicHP/ElasticTime.lean) compiles any fixed row from
polynomially accessible stamps. At each edge, compare the query time
with $2h+1$, evaluate a strand or subtract this length and continue.
Only the fixed number of skeleton edges matters for this recursion.
The time proof also covers arbitrary inputs outside the valid cases.

## Checks

Run `python3 -B elastic_rows.py` to regenerate in memory and compare.
[check_wide.py](check_wide.py) reads actual Lean paths and compares
them site by site with the original Python implementation. It also
recounts contacts and checks injectivity, unit steps and clearance,
with $x-1$, the endpoint and, for long exits, $v_0$ polar. All 1,002
paths matched across 24 branches, 65,462 sites and 6,076 required
contacts. [Audit](Audit.lean) requires all 18 certificates, the general
soundness theorem and the timing proof in `two_suffice`.

# From intervals to the linear HP score

[WeaveScore](CubicHP/WeaveScore.lean) proves the following conditional
geometric statement. Let \(n=8\ell\) be the number of markers on
**each** arm. Given marked times and legal local drawings with the
payments specified below, the mixed construction gives an actual
fold of the original word with
\[
  3n+\operatorname{earned}(x,y)+\operatorname{earned}(y,x)
       \le \mathrm{score}+547.
\]
The two earned quantities are the surviving gross tag credits from
[ARMS](ARMS.md). This fits the remaining allowance of 548. The
local hypotheses still need to be proved for the computed schedules.

## Which sites can a drawing occupy?

Write \(T=n/2-1\). The front arm traverses A then C′ and the back
arm traverses B then D, in its own direction. At rank i use row i
up to T and row \(n-1-i\) afterwards. The canonical center in row r
is \((r,r,0)\) on ascent and \((r,r,1)\) on descent. Exchange
\((x,y,z)\) with \((y+1,x,z)\) on B and C′.

[Weave](CubicHP/Weave.lean) assigns the following regions **before**
that exchange. Each interval includes its initial point and leaves
its endpoint to the next interval.

* A private ray has projection \((r,r)\), or the corner
  \((r,r+1)\) on ascent and \((r-1,r)\) on descent. The last
  marker on each track has no corner. Height is at most zero on
  ascent and at least one on descent.
* An active exterior has \(x+2\le y,\ x<T,\ y\ge1\). For the
  effective rank u after any displacement, the sum \(x+y\) lies in
  four consecutive integers starting at \(2u\) on ascent or
  \(2(n-2-u)\) on descent. Only a double can cross the height boundary.

Exchange takes the half-plane \(x\le y\) to \(x>y\) and is injective.
Private rays uniquely identify their rank on each track. They are
too close to the diagonal to meet an exterior. Exterior sums on the
same track are disjoint by the proved spacing of two effective ranks.
A meeting of the two opposing exteriors would require the ranks to
sum to a number in \([n-3,n-1]\). If a double is present this is
excluded by the simultaneous repair theorem. Otherwise heights separate
the two. This proof covers both directions and simultaneous shifts.

## From markers to two simple paths

[Ordinary](CubicHP/Ordinary.lean) transports a local drawing from
\((0,0,0)\) to \((1,1,0)\) by translation on ascent or by
\((x,y,z)\mapsto(r-y,r-x,1-z)\) on descent, then by the track
exchange. These maps preserve injection and adjacency. For an
ordinary interval of length \(2s+2\), go down s from the origin,
across to the corner column, up s and then to the endpoint. This
stays on the private rays. If the length exceeds two, the initial
site and the penultimate site are nonconsecutive neighbors. They
earn the direct credit when both are H.

[Bends](CubicHP/Bends.lean) implements the two turns in
[DIAGONAL](../DIAGONAL.md) for **every** even length at least eight.
The interior uses
\[
     (y>T,\ x\ge T)\quad\text{or}\quad(x>T+1,\ y\ge T).
\]
Both conditions exclude all marker regions after either orientation.
Inside this region the BD turn is distinguished from AC′ by
\(x>T+1\), or \(z=2\), or \((x,z)=(T,1)\). The bottom links of any
positive odd length go from x equal to one to x equal to zero
through negative y. Their heights are one and zero. At length one
the interior is empty. Lean checks every step and endpoint.

[Stitch](CubicHP/Stitch.lean) counts the subsequent marker times
already reached at time t and uses this as the interval index.
It proves that the lookup agrees with **both** drawings at a join.
A repeated point would force equality of the interval indices by
region separation, and then equality of the times by local simplicity.
A turn interior can coincide only with a point of the same turn.
The two arms are disjoint.

## Closure and score

[Belt](CubicHP/Belt.lean) concatenates the first arm, the high link,
the reversed second arm and the low link. The last point equals the
first. All points before the last are distinct. For period
\(P=|w|+2+|w|\bmod2\) and starting timestamp \(a\le 2P\),
[Unroll](CubicHP/Unroll.lean) sends residue i to time
\((2P-a+i)\bmod P\). This preserves steps including wraparound.
Its inverse on the used times is \(t\mapsto(a+t)\bmod P\).

A certified pair of cycle times \(i<j\) must have \(i+1<j\) and
\(j+1<i+P\). The inverse timestamps must be H's of the original
word, excluding all padding. Thus neither order after the cut can
give consecutive residues. Mapping the actual scored pairs to their
sorted cycle times covers every certified edge. This proves the
score lower bound directly for the linear model.

[Bridges](CubicHP/Bridges.lean) uses all front ranks except
\(0,n/2,n-1\). For each i the back ranks \(i,i-1,n-1-i\) are
distinct neighboring centers. None is a possible terminal dummy.
Monotonicity of the times and the two positive link lengths exclude
consecutive edges in both directions. This gives \(3(n-3)\) pairs.

[Winnings](CubicHP/Winnings.lean) adds finite sets of certified edges
on successive intervals. Their shared endpoint cannot by itself be
an edge. Each arm may fall short of its gross credits by at most
269, a sufficient budget chosen for the local proof. Reversing an
arm preserves its edge count. Each within-arm edge has both times
on that arm, while each bridge has exactly one on each arm. The
total loss is at most \(9+2\cdot269=547\).

## Scope and regression

This step reduces the mixed obligations to
[MixedDrawings](CubicHP/WeaveScore.lean). The subsequent
[timestamp proof](TIMES.md) supplies the actual marker times and
witnesses and reduces the remaining geometry to the specialized
branches. The separate circular construction is still needed.

Run `python3 -B check_weave.py` after building. The executable lookup,
coordinates and cut matched Python on 228 ordinary cycles with 44,418
sites. The test includes every rotation of a shortest cycle at both
padding lengths. It checks 8,316 bridges and 3,982 direct pairs,
and rechecks all 12,066 pairs whose two endpoints survive padding
removal. This regression does not test specialized branch drawings.

## Polynomial time

[Plot](CubicHP/Plot.lean) proves a general conversion. Given a total
polynomial-time position query agreeing with a legal fold on all
indices of the word, compute consecutive differences for the
\(\max(|w|-1,0)\) steps. Comparisons on the three signed coordinates
give the prescribed three bits per step. For each ordered pair of
H indices, test whether the second exceeds the first by at least
two and whether the difference is one of the six directions. Lean
checks that the two sums give exactly the score. Both procedures
use the checked polynomial stack-machine operations. No score or
fold witness has to be read from the input.

[BendTime](CubicHP/BendTime.lean) implements the coordinate changes,
ordinary intervals, turns and links with signed unary arithmetic and
comparisons. [WeaveTime](CubicHP/WeaveTime.lean) compiles the rank
lookup by counting crossed times, local time subtraction, selection
of a turn or local drawing, arm reversal and rotation to the unpadded
word. Below the cutoff the mixed solver may use a straight line.
The final portfolio's exact solver covers those inputs.

The remaining machine interfaces in `MixedInputs` are the two
marker-time and drawing queries, number of markers, link lengths and
starting time, all as polynomial-time functions of the original word.
These queries can use any total extension outside their required
ranges. The compilation theorem does not assume the global solver
or its score runs in polynomial time.

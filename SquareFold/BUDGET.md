# A second incidence test for 10/29

**S137 theorem.** For every finite linear HP word on the
ordinary square lattice with four neighbors and both ends free,
[solve.best](solve.py) deterministically constructs a self-avoiding
unit-step walk in polynomial time. Its score \(V\), the number
of adjacent nonconsecutive H pairs, satisfies
\[
                        V\ge\frac{10}{29}\operatorname{OPT}.
\]
This is **34.482758…% with no additive loss**. It improves
[S136](REACH.md) by \(1/4292\) and closes \(8/29\) of the gap
between one third and three eighths. This proof is computer-assisted.
Three eighths remains open for general words.

## 1. Reducing the comparisons

Let \(m\le M\) be the two counts of H sites by index parity,
\(n=m+[M>m]\), \(U=m+n+1\) and \(v=\operatorname{OPT}\).
Every contact uses one side on each parity. Each internal H
has at most two available sides and each H end at most three.
When the counts tie, at least one parity has at most one H end.
Thus \(v\le U\).

Use [S110](PREFIX_SHARDS.md) through \(v=53\). Otherwise \(m\ge26\).
For capacities where the solver stays unchanged, unless three
eighths already holds, S110, S136 and the ordinary selection
bounds of [S99](SHORT_RUNS.md) and [S111](INVENTORY.md) imply
\[
\begin{split}
 V\ge B(U,v)=\max\{&20,\ \lceil 51v/148\rceil,\
    \lfloor(9U-1)/26\rfloor,\\
 &\lceil (34622U-105332)/100000\rceil,\
    \lceil (34813U-160000)/100000\rceil\}.
\end{split}
\]
The use of \(U\) in the last term matters. By S111 Section 1
the ordinary selection proves this stronger form, while an
early three-eighths success or sufficient surplus already gives
the result. The ordinary search precedes the [final solver
step](concentration.py), which can only increase the score.

For \(U\ge485\) the last term suffices by substitution and slope.
[The unit calculation](check_budget_counts.py) tries all
\(54\le v\le U<485\) with \(29B(U,v)<10v\). There are 19 possible
optima. At the following 33 capacities the largest requested
score is \(W=\lceil10U/29\rceil\).

| Capacities \(U\) | Required scores \(W\) in order |
|---|---|
| 148, 149, 150, 177, 178, 179 | 52, 52, 52, 62, 62, 62 |
| 206, 207, 208, 235, 236, 264, 265 | 72, 72, 72, 82, 82, 92, 92 |
| 293, 294, 296, 297, 322, 323 | 102, 102, 103, 103, 112, 112 |
| 325, 326, 351, 352, 354, 355 | 113, 113, 122, 122, 123, 123 |
| 380, 383, 409, 412, 438, 441, 444, 467 | 132, 133, 142, 143, 152, 153, 154, 162 |

[The independent replay](replay_budget_counts.py) starts with
a failing achieved score \(s\). Since \(29s<10U\) and
\(34813U\le100000s+160000\), we have \(9577s<1600000\).
Try \(20\le s\le167\), impose \(10\lfloor148s/51\rfloor>29s\)
and take all integers \(U\) with
\[
 29s/10 < U\le \min\left\{\frac{26(s+1)}9,\
 \frac{100000s+105332}{34622},\ \frac{100000s+160000}{34813}\right\}.
\]
Requesting \(s+1\) yields the same table.

## 2. Algorithm

Give these requests priority. Accept any current score sufficient
for \(10/29\) against the actual degree bound. Otherwise use the
[S133 linear construction](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities).
Keep the first \(m,n\) H sites on the two parities, replacing
unselected H sites by P without changing any indices. Try the
S105 and S106 insertion searches, S83 nested search and S94
with explicit request \((n,W)\), including the S85 interval
search as needed. Take the best walk, allowing a stop at \(W\).
Restoring H sites cannot lower its score.

The fixed-center candidates apply throughout since \(73\le m\le233\).
The S99 early-return condition cannot skip a request, since
\(26W\ge9U\) and \(100000(W-1)\ge34622U-105332\), checked
on every row. These searches are polynomial. At the listed
capacities the comparison below proves the request directly,
without relying on a replaced solver step.

## 3. Reapplying the incidence test

Suppose the searches give at most \(t=W-1\). Use [S132 Section
5](RETAIN.md#5-the-exhaustive-comparison) with the linear tests
of S133 and the preliminary tables of S134 through directed count
42. For clarity, let \(N,L\) be the selected parity counts,
\(x,y\) the numbers of spacing-two doubles, ordered so that the
unit counts satisfy \(a=N-x\ge b=L-y\). Write \(u\) for the
number of selected HH backbone edges. Put
\[
 K=(2t+1)(a+b)+2u-NL-2ab,\qquad
 \delta=(a+b-(N-2x)(L-2y))_+ .
\]
Enumerate both double counts, \(0\le u\le\min(N+2y,L+2x)\),
and splits \(q_1+q_2=u\) into the two directions. Apply the
S133 preliminary tests, omitting directed and flag bounds at a
tie. Both calculations check \(a>b\) and \(u<m\) before using
the positive isolated totals \(E_0=N-u,\ F_0=L-u\).

Let \(G\) be the larger symmetric credit of the two readings.
Bound the sizes of isolated runs by the single-run and two-block
arguments, including [S132 (5)](RETAIN.md). Let \(Z_0\) be the
minimum sum of pairwise minima of run lengths for totals
\(E_0,F_0\) with those caps. Concentrating each side up to its
cap minimizes this sum by S132. The actual totals can only be
larger. By S132 (6) we must have
\[
 2u-10\le G\le H=\min\{K,\lfloor(3K-\delta)/2\rfloor-3Z_0\}.
\]
The preliminary incidence bound used only
\(Z_0\ge\min(E_0,F_0)=m-u\). Reapply that test at \(H\) before
forming detailed profiles. This is valid because **both**
directional credits are bounded by \(H\).

Specifically, let \(p\) be the S127 lower bound on the sum of
the two incidences. Given \(q_i,x,H\), find the greatest incidence
allowed by the preliminary credit table and the quadratic bound
\(7q_i^2\le16(H+2q_i)\). Beyond the table use \(q_i\) as the
incidence upper bound if the quadratic bound passes. A missing
direction or a sum of maxima less than \(p\) excludes failure.
Equivalently try every split \(j,p-j\) within the directed
counts and require that the minimum credit for incidence **at
least** the assigned share is at most \(H\) on both sides.
Feasibility for a given share implies feasibility for all smaller
shares. These two forms are implemented separately.

For surviving splits use S132 step 4 to bound the isolated totals
\(E,F\), omitted isolated sites and marked credit \(G_0\).
At those totals tighten the caps as in S132 step 4 and
recompute the minimum \(Z_1\) of the sum of pairwise minima.
A necessary condition for failure remains
\[
                         6Z_1+2G_0+\delta\le3K.
\]
Both enumerations eliminate all cases by this point. In
particular the later tests involving the number of represented
runs and the slot bounds are never needed on these 33 requests.
This contradiction proves the theorem.

## 4. Reproducibility and scope of the checks

The calculations use separate preliminary and detailed programs
as described in [S133 Section 3](EXTENDED.md#3-independent-verification-and-reproducibility).
One enumerates marked units and overlaps. The other counts
incident edge classes. They also compute \(Z_0,Z_1\) differently.
The first fills the two caps using quotient and remainder. The
second counts the parts of height at least \(i\) on each side
and sums the products over positive levels \(i\).

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 1,276,837,506 | 2,552,071,964 |
| Pairs of double counts | 155,611 | 204,779 |
| Cases entering the detailed calculation | 2,500 | 5,077 |
| Detailed parameter tuples | 585 | 585 |
| Largest detailed directed count | 31 | 31 |
| Detailed profiles before pruning | 36,175,769,636 | 36,175,769,636 |
| Unresolved | 0 | 0 |

Each calculation checks the preliminary table against its Python
version through 14. No detailed tuple has directed count at most
seven, so the optional Python check of small detailed tuples is
unused in this extension. The two detailed enumerations are
independent of each other.

[The walk audit](audit_budget.py) checks 201 solver steps, 33
direct requests, 33 nested drawings and four full solver runs.
All 271 walks have distinct vertices and unit steps. Counting
nonconsecutive H pairs directly from their indices gave 45,194
contacts. This exercises the implementation. The reductions
and exhaustive comparisons above prove the guarantee for all
strings. External review and formal verification are pending.

~~~sh
# S137. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_budget_counts.py
python3 replay_budget_counts.py
python3 audit_budget.py
~~~

# A single possible exception at 34.5 percent

**S140 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, let \(v=\operatorname{OPT}\). The
polynomial-time deterministic algorithm [solve.best](solve.py)
returns a self-avoiding unit-step walk with both ends free. Its
score \(V\) counts H pairs that are adjacent and nonconsecutive.
It satisfies
\[
   V\ge \frac{69}{200}v\qquad\text{if }v\ne58 .
\]
In fact, any failure at 58 requires \(V=20\), a smaller parity
count \(m\) of 28 or 29, and the capacity \(U\) defined below
in \(\{58,59,60\}\). This is a necessary condition. No such
failure is known. The universal bound [S137](BUDGET.md) of
\(10/29\) remains valid. These bounds have no additive loss.
The unrestricted three-eighths problem remains open.

## 1. Which scores must improve

Write \(m\le M\) for the H counts on the two index parities,
\(n=m+[M>m]\), and \(U=m+n+1\). Since every contact uses both
parities and each internal H has at most two available sides with
one more for each H end, \(v\le U\). At a tie in counts at least
one parity has at most one end.

Use [S139](MIXED_GAPS.md) through \(v=115\), apart from 58.
At 58 a score of 20 follows from S137, and 21 suffices.
From \(U=61\) on, [S99](SHORT_RUNS.md) gives at least 21 or
three eighths is already achieved. Thus only \(58\le U\le60\)
needs further consideration for that optimum. All new comparisons
below are at \(U\ge116\) and prove the required scores directly,
also covering smaller optima at any of those capacities.

For \(v\ge116\), unless three eighths holds, S137 and the ordinary
selection bounds of S99 and [S111](INVENTORY.md) give at
unchanged capacities
\[
\begin{split}
 V\ge B(U,v)=\max\{&\lceil10v/29\rceil,\
      \lfloor(9U-1)/26\rfloor,\\
   &\lceil(34622U-105332)/100000\rceil,\
    \lceil(34813U-160000)/100000\rceil\}.
\end{split}
\]
As detailed in S137, the last term is against \(U\) when the
ordinary selection is used. The surplus alternatives and early
stopping already give three eighths. At \(U\ge512\) that term
suffices even without rounding, by substitution and slope.

The [unit calculation](check_except_counts.py) enumerates
\(116\le v\le U<512\) with \(200B(U,v)<69v\). There are
26 possible optima at 49 capacities. For each the largest
requested score is \(W=\lceil69U/200\rceil\).

| Capacities \(U\) | Required scores \(W\) in order |
|---|---|
| 116, 117, 118, 145, 146, 147, 174 | 41, 41, 41, 51, 51, 51, 61 |
| 175, 176, 203, 204, 205, 229, 230 | 61, 61, 71, 71, 71, 80, 80 |
| 231, 232, 233, 234, 258, 259, 260 | 80, 81, 81, 81, 90, 90, 90 |
| 261, 262, 287, 288, 290, 291, 316 | 91, 91, 100, 100, 101, 101, 110 |
| 317, 319, 320, 345, 346, 348, 349 | 110, 111, 111, 120, 120, 121, 121 |
| 374, 375, 377, 378, 403, 406, 429 | 130, 130, 131, 131, 140, 141, 149 |
| 432, 435, 458, 461, 464, 487, 490 | 150, 151, 159, 160, 161, 169, 170 |

The [edge replay](replay_except_counts.py) starts at a failing
score \(s\). We have \(s\ge40\) by S137, \(200s<69U\) and
\(34813U\le100000s+160000\), so \(62600s<11040000\),
giving \(s\le176\). Require \(69\lfloor29s/10\rfloor>200s\)
and try all \(U\ge116\) with
\[
 \frac{200s}{69}<U\le
 \min\left\{\frac{26(s+1)}9,\
       \frac{100000s+105332}{34622},\
       \frac{100000s+160000}{34813}\right\}.
\]
Requesting \(s+1\) yields the same table.

## 2. Constructing the walk and testing failure

Give these requests priority in [the solver](concentration.py).
Accept the current solution if sufficient for \(69/200\) against
the actual degree bound. Otherwise keep the first \(m,n\) H
sites on their respective parities, replacing unselected H sites
by P and preserving all indices. Use the linear S133 procedure
with the S105 and S106 insertion searches, S83 nested matching
and S94 with request \((n,W)\) including S85 when needed.
Choose the best walk, allowing a stop at \(W\). Restoring the
other H sites can only increase its score or leave it unchanged.
All these operations are polynomial. We have \(57\le m\le244\),
within the fixed-center range. On every row the unit calculation
checks \(26W\ge9U\) and \(100000(W-1)\ge34622U-105332\)
so the S99 early return cannot skip the searches.

Suppose all candidates give at most \(t=W-1\). Apply
[S137 Section 3](BUDGET.md#3-reapplying-the-incidence-test)
with the table above. In its notation, name the selected counts
\(N,L\), with \(x,y\) spacing-two doubles, so the unit counts
obey \(a=N-x\ge b=L-y\). Enumerate these counts and
\(0\le u\le\min(N+2y,L+2x)\) selected HH edges. Write
\[
 K=(2t+1)(a+b)+2u-NL-2ab,\qquad
 \delta=(a+b-(N-2x)(L-2y))_+ .
\]
Use the preliminary table through directed count 42 and
the quadratic bound at all counts. At a tie omit the directed
and flag tests. Both calculations verify \(a>b,\ u<m\)
before applying the run caps at totals \(N-u,L-u\), and
repeat the incidence test using the resulting minimum sum
of pairwise minima.

Apply [S132 step 4](RETAIN.md#5-the-exhaustive-comparison)
to compute \(E,F\), the isolated totals, a bound \(d\)
on omitted isolated X sites, and credit \(G_0\). As in
[S133 Section 2](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities),
use S109's slot and two-run bounds and S132 (1) on the numbers
\(P,Q\) of represented runs. With \(h=\lceil W/2\rceil\),
\(j=\min(b,y+4h-2W)\), require \(P\le h-1+d+b-j\)
if \(j\ge h\) by the alternating test. For each possible
largest X part and \(P,Q\), minimize the sum \(Z\) of pairwise
minima of the isolated counts under those caps by concentration.
Failure requires
\[
                  2Z+2PQ+\delta\le K,\qquad
                  2Z-PQ+G_0\le K .
\]
The edge replay first uses \(Z\ge PQ+\min(E-P,F-Q)\) as
proved in [S139](MIXED_GAPS.md). The mixed token and cycle
lemmas specific to small requests are unused here.

For fixed \(P\ge1\), the resulting lower bound on the first
left side increases with \(Q\), since a unit increase adds \(4P\)
and loses at most two. This justifies the early break in the replay.

## 3. Independent verification

The checks use the distinct programs of [S133](EXTENDED.md).
The first groups marked units by overlap. The second starts
from incidence types of the directed edges. The first tries
the smaller directed count first and the replay tries both
orders. As in S137, they use the two different forms of the
incidence comparison. They also bound the two largest runs by
a formula and an enumeration, respectively. The preliminary
tables agree with their respective Python implementations
through directed count 14. Detailed results with directed
count at most seven are compared to Python as well.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 1,276,837,506 | 2,552,071,964 |
| Pairs of double counts | 230,253 | 301,660 |
| Cases entering the detailed comparison | 6,553 | 14,272 |
| Detailed parameter tuples | 1,467 | 1,467 |
| Largest detailed directed count | 34 | 34 |
| Detailed profiles before pruning | 100,076,797,989 | 100,076,797,989 |
| Tuples compared with Python | 25 | 25 |
| Distinct final run tests | 10,344 | 86,968 |
| Unresolved | 0 | 0 |

Both calculations exclude failure on all 49 rows. This proves
the theorem by the reductions in Section 1.

[The walk audit](audit_except.py) checks 297 solver steps, 49
direct requests, 49 nested drawings and four full solver runs.
All 399 walks are injective with unit steps. Direct index-pair
counting gave 65,696 contacts. This audit tests the implementation.
External review and formal verification are pending.

## 4. Reproduction

Run in SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_except_counts.py
python3 replay_except_counts.py
python3 audit_except.py
~~~

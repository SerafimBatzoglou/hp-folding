# Extending the marked-unit comparison to 21/61

**S133 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, [solve.best](solve.py) constructs
in deterministic polynomial time an injective unit-step walk with
both ends free. Its number \(V\) of adjacent nonconsecutive H pairs
satisfies
\[
                        V\ge\frac{21}{61}\operatorname{OPT}.
\]
This is **34.4262295…% without additive loss**. The gain over
[S132](RETAIN.md) is \(2/7625\). This computer-assisted proof
leaves the general three-eighths goal open.

The smallest possible obstruction to an improvement over \(43/125\)
at equality has optimum 125. We now guarantee 44 contacts at this
score. To reach \(21/61\) we also need to go from 32 to 33 contacts
at optimum 93. The strengthened two-block estimate, incidence counts
and represented-run bounds of S132 suffice in the new range.
We do not need a larger exhaustive enumeration of token circles.

## 1. Two reductions to 47 capacities

Let \(m\le M\) count H sites on the two index parities, let
\(n=m+[M>m]\), \(U=m+n+1\), and write \(v=\operatorname{OPT}\).
Each contact uses one available side on each parity. There are at
most two sides per internal H and three per H end. At tied counts
some parity has at most one end, so \(v\le U\) in all cases.

Use [S110](PREFIX_SHARDS.md) for \(v\le53\). For \(v\ge54\),
\(m\ge26\). On capacities where the solver stays unchanged, unless
three eighths already holds, S110, S132 and the ordinary selection
estimate of [S99](SHORT_RUNS.md) give
\[
 V\ge B(U,v)=\max\left\{20,\ \left\lceil43v/125\right\rceil,\
  \left\lfloor(9U-1)/26\right\rfloor,\
  \left\lceil(34622U-105332)/100000\right\rceil\right\}.
\]
At \(U=550\) the last term suffices even before rounding, and
its slope exceeds \(21/61\). The [first check](check_extended_counts.py)
retains \(54\le v\le U<550\) with \(61B(U,v)<21v\). There are 31
distinct possible optima at the following capacities. At each one
the request is \(W=\lceil21U/61\rceil\).

| Capacities \(U\) | Scores \(W\) in order |
|---|---|
| 93, 94, 95, 125, 126, 127 | 33, 33, 33, 44, 44, 44 |
| 154, 155, 156, 186, 187, 215, 216, 218, 219 | 54, 54, 54, 65, 65, 75, 75, 76, 76 |
| 247, 248, 250, 251, 276, 277, 279, 280 | 86, 86, 87, 87, 96, 96, 97, 97 |
| 308, 309, 311, 312, 337, 338, 340, 343 | 107, 107, 108, 108, 117, 117, 118, 119 |
| 369, 372, 375, 398, 401, 404, 430, 433, 436 | 128, 129, 130, 138, 139, 140, 149, 150, 151 |
| 459, 462, 465, 468, 491, 494, 520 | 159, 160, 161, 162, 170, 171, 180 |

The [independent replay](replay_extended_counts.py) uses
\(9/26-1/529\ge21/61\). A failing score \(s\) must have \(U<529\),
so \(20\le s<182\). Its largest possible optimum under S132 is
at most \(\lfloor125s/43\rfloor\). Keep
\(61s<21\lfloor125s/43\rfloor\) and try \(61s/21<U<529\)
with \(9U\le26(s+1)\) and \(34622U\le100000s+105332\).
Requesting \(s+1\) yields exactly the same table.

## 2. Algorithm and proof at the listed capacities

[The solver step](concentration.py) gives these requests priority.
Accept an existing solution meeting \(21/61\) against the actual
degree upper bound. Otherwise keep the first \(m,n\) sites by
parity as in [S132 Section 1](RETAIN.md#1-reduction-and-algorithm).
Treat every unselected H as P and preserve all positions.
Use [S105](INSERTS.md) and [S106](FIVE.md) insertions,
[S83](SWING.md) nested matching and [S94](INNER_TURN.md)
with explicit request \((n,W)\), including the S85 interval search
when necessary. Take the best score on restoring the H sites, with
stopping allowed at \(W\). No score can decrease on restoration.

In this table \(46\le m\le259\). Therefore with an explicit request
[matched_edges.candidate](matched_edges.py) uses the fixed spaced
centers throughout its range \(m<320\). The symmetric comparison
is made in both readings. When one unit count is strictly larger,
both directed comparisons are included. The additional candidates
at \(m\ge256\) can only help. The [S99](SHORT_RUNS.md) early-return
test in the solver step cannot skip any of these requests since
\(26W\ge9U\) and \(100000(W-1)\ge34622U-105332\), as verified by
the first check. These polynomial operations prove the request
directly without depending on the score of a superseded step.

Suppose all relevant scores are at most \(t=W-1\). Apply
[S132 Section 5](RETAIN.md#5-the-exhaustive-comparison), with
the table above and these precise ranges.

1. Let \(N,L\) be the selected counts ordered to give
   \(a=N-x\ge b=L-y\) units, with \(x,y\) spacing-two doubles
   on the respective sides. Use \(k=2b-L\), backbone adjacency
   count \(u\), and
   \[
   K=(2t+1)(a+b)+2u-NL-2ab,\qquad
   \delta=(a+b-(N-2x)k)_+ .
   \]
   Enumerate all double counts and all \(u\) as in S132. Use
   the preliminary incidence tables through directed count **35**,
   and the quadratic bound at every count. Omit the directed and
   flag tests at a tie. Both calculations find that only
   \(a>b,\ u<m\) reach the next stage.
2. Apply S132's run caps, including (5) there. The detailed
   [S127](LIFT.md) profile calculations reach directed count 29.
   In the notation of S132 Section 5, require \(p\le L-F\) and
   include \(\lceil(u-L+F)/2\rceil\) in the lower bound \(D\)
   on omitted nonisolated X sites. Use \(d=x-D\ge0\).
3. For the relaxed totals \(E,F\), test the slot and pair bounds
   of [S109](SLOTS.md). Impose S132 (1) on the represented run
   counts \(P,Q\). Put \(h=\lceil W/2\rceil\),
   \(j=\min(b,y+4h-2W)\). When \(j\ge h\) require
   \(P\le h-1+d+b-j\) by the alternating sequence test.
   All requests exceed 23, so the small-circle tests and the
   retention corollary specific to \(W=23\) are unused.
4. Minimize the sum \(Z\) of pairwise minima of run counts of
   isolated sites under the resulting caps, with the largest X
   part and the part counts fixed. Require both
   \(2Z+2PQ+\delta\le K\) and \(2Z-PQ+G_0\le K\), where \(G_0\)
   is the combined lower credit of S132. The relaxation and the
   concentration step are justified there for every choice of
   totals. No case survives, contradicting failure.

## 3. Independent verification and reproducibility

The two checks use the distinct implementations described in
[S132 Section 6](RETAIN.md#6-computations-and-reproducibility).
One enumerates marked units and overlap counts, the other incident
edge classes. One uses the explicit two-block split bound and the
other checks possible placements of doubles in the end blocks.
The former enumerates only the smaller directed count first and
uses stronger dominance pruning. The replay tries both orders of
the directed counts and keeps separate the missed-incidence counts.
For efficiency it caches the scalar product for fixed totals and
caps, and computes the alternating allowance once per inventory.
All calculations use integers. The preliminary tables are checked
against Python through directed count 14, and every detailed key
through seven is checked separately against Python.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 293,486,306 | 586,371,226 |
| Pairs of double counts | 241,762 | 308,512 |
| Cases entering the detailed calculation | 8,229 | 21,574 |
| Detailed parameter tuples | 1,910 | 1,910 |
| Largest detailed directed count | 29 | 29 |
| Detailed profiles before pruning | 49,932,074,083 | 49,932,074,083 |
| Parameter tuples checked against Python | 163 | 163 |
| Distinct final run tests | 2,028 | 7,550 |
| Unresolved | 0 | 0 |

[The audit](audit_extended.py) compares all 16,206 common incidence
bounds through 35. Across the 47 requests it checks 285 solver
steps, 47 direct requests, 47 nested drawings and four full solver
runs. Each of the 383 checks tests vertex uniqueness, all unit steps
and the score counted directly from nonconsecutive index pairs.
The audit exercises code paths. The reduction and exhaustive counts
give the proof for arbitrary words. External review and formal
verification remain pending.

Run in SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
# S133. The 47 requests and both independent comparisons are in EXTENDED.md.
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_extended_counts.py
python3 replay_extended_counts.py
python3 audit_extended.py
~~~

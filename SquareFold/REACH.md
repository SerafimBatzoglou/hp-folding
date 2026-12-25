# Linear comparisons up to 51/148

**S136 theorem.** On the ordinary four-neighbor square lattice,
[solve.best](solve.py) constructs an injective unit-step walk
for any finite linear HP string in deterministic polynomial time.
Both ends are free. Its number \(V\) of adjacent nonconsecutive
H pairs satisfies
\[
                     V\ \ge\ \frac{51}{148}\operatorname{OPT}.
\]
This is **34.459459…% with no additive loss**, an increase of
\(1/17612\) over [S135](GAPS.md). It closes \(10/37\) of the
gap from one third to three eighths. The full three-eighths
question remains open. The proof is computer-assisted.

## 1. The nineteen requests

Write \(m\le M\) for the two counts of H sites by index parity,
\(n=m+[M>m]\), \(U=m+n+1\), \(v=\operatorname{OPT}\).
Each contact uses one side at each parity. At most two sides per
internal H and three per H end are available. At equal H counts
some parity has at most one end, so \(v\le U\) in all cases.

Use [S110](PREFIX_SHARDS.md) for \(v\le53\). Otherwise \(m\ge26\).
On capacities where the solver stays unchanged, unless three
eighths already holds, S110, S135 and the ordinary comparison
in [S99](SHORT_RUNS.md) give
\[
 V\ge B(U,v)=\max\left\{20,\ \lceil41v/119\rceil,\
 \lfloor(9U-1)/26\rfloor,\
 \lceil(34622U-105332)/100000\rceil\right\}.
\]
The last term suffices at \(U=650\) even without rounding and
has larger slope than \(51/148\). The [unit calculation](check_reach_counts.py)
retains \(54\le v\le U<650\) with \(148B(U,v)<51v\). The
twelve possible optima give the following nineteen capacities,
each with largest request \(W=\lceil51U/148\rceil\).

| Capacities \(U\) | Required scores \(W\) in order |
|---|---|
| 119, 120, 121, 238, 239 | 42, 42, 42, 83, 83 |
| 267, 268, 357, 358, 386, 387 | 93, 93, 124, 124, 134, 134 |
| 415, 416, 476, 505, 534 | 144, 144, 165, 175, 185 |
| 563, 595, 624 | 195, 206, 216 |

The [edge calculation](replay_reach_counts.py) starts with
\(9/26-1/642\ge51/148\). A failure at score \(s\) has \(U<642\)
and \(20\le s<221\). Impose \(51\min(U,\lfloor119s/41\rfloor)>148s\),
\(9U\le26(s+1)\) and \(34622U\le100000s+105332\). Asking for
\(s+1\) gives exactly the same table.

## 2. The algorithm and the comparison

[The solver](concentration.py) accepts a score sufficient for
the fraction against the actual degree upper bound. At each
of the nineteen capacities otherwise keep the first \(m,n\)
H sites on their respective parities. Regard any others as P
but draw every residue. Use the S105 and S106 insertions, S83
nested matching and S94 with request \((n,W)\), including the
S85 interval search if needed. Take the best walk and allow
stopping at \(W\). Restoring H cannot lower the score.
These are polynomial operations. Here \(59\le m\le311<320\),
so the requested search includes the fixed-center candidates.
The early-return test of S99 cannot skip a request, since
\(26W\ge9U\) and \(100000(W-1)\ge34622U-105332\). As in S133,
the extra paired plans for \(m\ge256\) can only help.

Use [S133 Section 2](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities)
with this table and preliminary directed counts through 42.
In particular we can use a linear comparison at 119 regardless
of H endpoints. There are no small-circle or opening tests on
these nineteen rows. We do not use a lower bound from any
solver step they replace.

To specify the comparison, write \(t=W-1\). Let \(N,L\) be
the selected parity counts, \(x,y\) the numbers of doubles,
ordered to give \(a=N-x\ge b=L-y\) units. Let \(k=2b-L\),
and \(u\) count selected backbone HH edges. Enumerate both
double counts and \(0\le u\le\min(N+2y,L+2x)\). Put
\[
 K=(2t+1)(a+b)+2u-NL-2ab,\qquad
 \delta=(a+b-(N-2x)k)_+.
\]
Apply the incidence, spaced-center, quadratic and flag tests,
omitting the directed and flag comparisons at a tie. Both checks
verify \(a>b,\ u<m\) before the detailed calculation. Apply
the single-run and two-block bounds including [S132 (5)](RETAIN.md).
For each split of \(u\), use S132 step 4 for the lower bounds
\(E,F\) on isolated counts, upper bound \(d\) on omitted isolated
X sites and joint lower bound \(G_0\) on marked credit. Use
S109's slot and two-run tests, S132 (1) on the represented run
counts \(P,Q\), and the S133 alternating test. By concentration
minimize \(Z\), the sum of pairwise minima of isolated counts
in those runs, fixing the largest X part and the numbers of
parts. Failure requires
\[
                   2Z+2PQ+\delta\le K,\qquad
                   2Z-PQ+G_0\le K.
\]

Neither enumeration leaves a possible failure. This proves
the request at each listed capacity and completes the proof.

## 3. Independent checks

The two calculations use the S133 unit and incident-edge
enumerations. They share the preliminary incidence bounds
through directed count 42 with [S134](RING.md). Each recomputes
its own table, comparing with Python through 14. Every detailed
tuple through seven is also checked against Python. The second
enumeration considers both orientations of the split of \(u\).
It reaches one extra tuple in the detailed calculation.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 1,276,837,506 | 2,552,071,964 |
| Pairs of double counts | 143,787 | 190,729 |
| Cases entering the detailed calculation | 3,630 | 10,970 |
| Detailed parameter tuples | 748 | 749 |
| Largest detailed directed count | 31 | 31 |
| Detailed profiles before pruning | 49,740,038,954 | 50,665,601,732 |
| Detailed tuples compared with Python | 73 | 73 |
| Unresolved | 0 | 0 |

[The walk audit](audit_reach.py) checked 111 solver steps,
19 direct requests, 19 nested drawings and four full solver
runs. The 153 walks passed the distinct-vertex and unit-step
tests. Counting nonconsecutive H pairs by their original indices
gave 31,564 contacts.
This tests the implementation. The proof for arbitrary strings
uses the reductions and exhaustive comparisons above. External
review and formal verification are pending.

Run with assertions enabled.

~~~sh
# S136. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_reach_counts.py
python3 replay_reach_counts.py
python3 audit_reach.py
~~~

# Thirteen thirty-eighths for every square HP word

**S127 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, [solve.best](solve.py) constructs in
deterministic polynomial time an injective unit-step fold with free
ends and score
\[
                       V\ge\frac{13}{38}\operatorname{OPT}.
\]
The score counts adjacent H pairs at nonconsecutive indices. This is
**34.210526…% without additive loss**, an increase of \(1/836\) over
[15/44](ROUNDING.md). The proof is computer-assisted. The unrestricted
three-eighths goal remains open.

The improvement uses the order of isolated H sites relative to pairs
of H sites on the opposite parity. The earlier rounding proof bounded
the size of one run at a time. Here the two largest runs must also
fit around the same set of pairs. This is precisely the restriction
developed for smaller sizes in [S109](SLOTS.md). We apply it to a
larger finite range, with the full numbers of available doubles
and singletons in each direction. No enumeration of unbounded words
is needed.

## 1. Reduction to 36 capacities

Write \(v=\operatorname{OPT}\), \(m\le M\) for the H counts by index
parity, \(n=m+[M>m]\) and \(U=m+n+1\). Every contact uses one site
of each parity. An H has at most two free sides plus one if it is
an endpoint. When counts tie at least one parity has at most one
endpoint. Thus \(v\le U\).

For \(v\le53\) use [S110](PREFIX_SHARDS.md). For \(v\ge54\),
\(m\ge26\). Unless three eighths already holds by an early return
or the surplus comparison, the previously proved guarantees give
\[
 B(U,v)=\max\left\{
 20,\ \left\lceil\frac{15v}{44}\right\rceil,\
 \left\lfloor\frac{9U-1}{26}\right\rfloor,\
 \left\lceil\frac{34622U-105332}{100000}\right\rceil
 \right\}.
\]
Use S110, [S113](ROUNDING.md) and the ordinary-selection bound of
[S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs).
We use this previous bound only where the solver step stays unchanged.

For \(U\ge260\) the last term suffices by substitution and its
larger slope. Enumerate \(54\le v\le U<260\), retaining pairs with
\(38B(U,v)<13v\). The table gives the **largest** request at each
remaining capacity. Each equals \(\lceil13U/38\rceil\).

| Capacities \(U\) | Required score, in order |
|---|---|
| 79, 80, 82, 83, 85, 86, 88, 89 | 28, 28, 29, 29, 30, 30, 31, 31 |
| 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 132 | 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46 |
| 155, 156, 158, 161, 164, 167, 170, 173, 176 | 54, 54, 55, 56, 57, 58, 59, 60, 61 |
| 193, 196, 199, 202, 205, 208 | 67, 68, 69, 70, 71, 72 |
| 231, 234 | 80, 81 |

The [replay](replay_lift.py) obtains the table independently.
For \(U\ge247\) the first ordinary bound divided by \(U\) is at
least \(9/26-1/247=13/38\). Otherwise a failing integer score
\(s\) must satisfy \(20\le s<85\). Its largest possible optimum is
\(\min(U,\lfloor44s/15\rfloor)\), which must exceed \(38s/13\).
The two ordinary bounds give \(9U\le26(s+1)\) and
\(34622U\le100000s+105332\). Taking the greatest remaining \(s+1\)
at each \(U\) gives exactly the same table.

## 2. Algorithm at the listed capacities

If the current score suffices for \(13/38\) against the actual
degree bound, keep it. Otherwise let \(t+1\) be the table request.
[The solver](concentration.py) takes all \(m\) H sites of the smaller
parity and the first \(n\) of the larger, breaking ties arbitrarily.
Temporarily replace other H's by P, preserving every position. Use

* [S105](INSERTS.md) isolated insertions and [S106](FIVE.md)
  marked insertions,
* the [S83](SWING.md) nested matching with two-step units, and
* [S94](INNER_TURN.md) symmetric and directed comparisons with
  request \((n,t+1)\), including the S85 interval search if needed.

Take the best score on the original word and permit stopping at
\(t+1\). Every walk for the selected word is legal on the original
and restoring H sites cannot decrease its score. These operations are
polynomial. The special cycle test previously used at 83 is unnecessary
here. At all 36 capacities we prove the request directly without
assuming any lower bound from a superseded solver step.

## 3. Finite comparison

Suppose all these candidates score at most \(t\). Apply
[S109 Sections 2–5](SLOTS.md) with the above requests in place
of its six small requests. We spell out the ranges and the tests
needed for the change in scale.

Group each parity at spacing two on the even padded circle into
doubles and a first singleton in each odd cluster. Write \(N,L\)
for the two H counts in an order giving \(a=N-x\ge b=L-y\)
units, where \(x,y\) count doubles and \(k=L-2y\) counts Y
singletons. Let \(u\) count selected HH backbone edges. Let \(G\)
be the larger symmetric extra credit from the two readings of S94.
Define
\[
 J=NL+2ab-(2t+1)(a+b),\qquad K=2u-J,\qquad
 \delta=(a+b-(N-2x)k)_+ .
\]
For the positive isolated-site counts \(e_i,f_j\) in runs of a
single parity in the cyclic H list, let \(P,Q\) be the numbers of
parts and \(Z=\sum_{i,j}\min(e_i,f_j)\). By
[S107 (4)](CONCENTRATION.md#3-minimizing-the-insertion-contribution),
failure requires
\[
\begin{aligned}
 2u-10\le G\le K,\qquad 2Z+2PQ+\delta&\le K,\\
 2Z-PQ+G&\le K,\qquad 6Z+2G+\delta\le3K .                          \tag{1}
\end{aligned}
\]

1. Enumerate the two double counts from zero through half the
   corresponding site count rounded down. Require \(J\le10\).
   Use \(0\le u\le\min(N+2y,L+2x)\). Apply the incidence, quadratic,
   spaced-center and flag tests of [S107 Section 5](CONCENTRATION.md#5-finite-proof-and-replication).
   At \(a=b\) omit the two directed bounds and the flag test as in
   S109. Use no cycle test. Initially \(Z\ge(m-u)_+\).
2. Split \(u\) into directed counts \(q,u-q\). In each direction
   require room for \(7q^2/16-2q\) and, through 22, the stronger
   [S94](INNER_TURN.md) table with the [S99](SHORT_RUNS.md)
   incidence bound. The two directions together must support the
   required number of incidences with spaced X centers. Every
   survivor has \(a>b,\ u<m\), so both isolated totals are positive.
3. Bound each isolated count by the single-run tests of S107 and
   the whole-unit tests of [S108](BLOCKS.md) and S109. For totals
   \(N-u,L-u\), minimize \(Z\) under these caps by filling parts to
   capacity first. This is the S107 concentration lemma. Use the
   last inequality of (1) to cap each credit. In the detailed
   enumeration below, each directed count is at most 24.
4. For each directed count enumerate the marked-unit profiles of
   S109, keeping the actual limits \(x,k,y\). In particular use the
   additional singleton credit of S109 (3) and the unmarked Y
   double credit of S108 (3). A profile supplies a lower credit
   \(g_i\), incidence capacity \(v_i\) and long first marks
   \(l_{X,i},l_{Y,i}\). Combine the two readings only if the
   incidence capacities suffice together. For the two directed
   counts \(q_i\) put
   \[
   \begin{aligned}
      D&=\max_i(q_i-v_i),\qquad G_0=\max(2u-10,g_1,g_2),\\
      E&=N-\lfloor(u+l_{Y,1}+l_{Y,2})/2\rfloor,\\
      F&=L-\lfloor(u+l_{X,1}+l_{X,2})/2\rfloor .
   \end{aligned}
   \]
   Use \(G\ge G_0\) and isolated totals at least \(E,F\) by
   [S106](FIVE.md). At most \(d=x-D\) isolated X sites are outside
   the spaced centers by S108 (2). When \(2y>t\) this bounds each
   X part by \(\lfloor(t+d)/2\rfloor\). Retest the last inequality
   of (1) with the new totals and caps.
5. For the survivors, use the order of isolated centers relative
   to Y doubles. With \(b_0=\lfloor t/2\rfloor\), if \(y>b_0\)
   the slot intervals of S109 (1) bound a single X part and
   any two distinct X parts satisfy
   \[
    e_i+e_j\le d+\max\{b_0,2b_0-\lceil y/2\rceil,2(2b_0-y)\}.
   \]
   Fix the largest part and both numbers of parts. Cap every
   remaining X part by the smaller of that largest part and this
   pair bound minus it, when applicable. Start the remaining parts
   at one and fill to the caps in order on each parity. This
   minimizes \(Z\) by S107. Check both inequalities containing
   \(PQ\) in (1). Lowering totals and allowing the numbers of
   parts to change, or replacing a profile by one with smaller
   credit and larger capacities, is safe by S109 Section 5.

No profile passes all tests. This contradicts failure and proves
the theorem.

## 4. Independent calculations and reproduction

The [forward check](check_lift.py) calls [the S109 unit-first
comparison](check_slots.py). It considers the two possible orders
of site counts, tries the smaller directed count first, and uses
the slot prefix recurrence. [Its C++ enumerator](lift_units.cpp)
implements the marked-unit loops of the original Python function
in S109. It chooses the fully marked and singly marked units first,
then the overlaps and long-entry counts. It discards dominated
triples by scanning the three capacities in descending order.

The [independent check](replay_lift.py) calls [the S109 edge-first
replay](replay_slots.py). It enumerates the double counts before
ordering the arms and checks both orders of directed counts.
[Its C++ enumerator](lift_edges.cpp) partitions directed edges by
overlap and incidence type first, and chooses short-entry counts.
It keeps each missed-incidence count separate and sorts by increasing
credit. It uses no table generated by the forward calculation.
The replay tests interval lengths directly and bounds prefix sums
by relaxation. For the final run calculation it obtains \(Z\)
by summing the product of the numbers of parts reaching each level.

Both C++ programs use integer arithmetic. The detailed parameters
are \(q,x,k,y\). Only their profile calculations are accelerated.
Each driver also compares the entire retained output with its own
original Python enumerator on every requested key with \(q\le7\).
The counts below describe the two separate runs.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Pairs of double counts tried | 41,229 | 52,567 |
| Cases reaching detailed profiles | 4,390 | 10,470 |
| Distinct detailed parameter tuples | 1,423 | 1,423 |
| Largest directed count used there | 24 | 24 |
| Detailed profiles evaluated before pruning | 2,754,341,523 | 2,754,341,523 |
| Parameter tuples compared to original Python | 182 | 182 |
| Distinct final run tests | 217 | 341 |
| Unresolved | 0 | 0 |

The forward calculation skips unit counts with \(a<b\) in the
chosen order and removes dominated capacities more aggressively.
The differing intermediate counts are expected. Neither proof
requires the two searches to follow the same branches.

[The walk audit](audit_lift.py) checks 222 selected-word steps,
36 direct requests, 13 nested matching drawings and two full solver
calls. For all 273 walks it checks distinct vertices, unit steps
and scores by nonconsecutive index pairs. These are implementation
tests. Exhaustiveness comes from the two finite comparisons above.
Both prior S109 calculations and the S109 and S113 walk audits
also passed after integration. External review and formal verification
are pending.

Run in SquareFold with assertions enabled.

```sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_lift.py
python3 replay_lift.py
python3 audit_lift.py
```

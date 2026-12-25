# Twelve thirty-fifths by allowing a second singleton

**S129 theorem.** On every finite linear HP string in the ordinary
four-neighbor square lattice, [solve.best](solve.py) constructs in
polynomial time an injective unit-step walk with free ends and
\[
                  V\ \ge\ \frac{12}{35}\operatorname{OPT}.
\]
Only nonconsecutive adjacent H pairs score. This gives **34.285714…%
with no additive loss**. The improvement over [S128](CENTER_CIRCLES.md)
is \(1/2555\). This computer-assisted proof leaves the general
three-eighths question open.

## 1. Why the earlier circle comparison extends

The threshold of 26 contacts at \(U=73\) was the first obstruction.
Requiring 26 instead of 27 allows a second singleton in a critical
list of 19 opposite units. The only new price calculation is that
turning a double into a singleton costs at most two half contacts,
even opposite a double. Thus we can use the entire S128 circle
lemma, including the substitutions at exceptional orders.

In detail, use the notation and grouping in
[S128 Sections 2–4](CENTER_CIRCLES.md#2-counting-the-available-centers).
For this step the two selected parity counts \(N,L\) are each
36 or 37. Call the color with more units X, breaking ties arbitrarily.
Both unit counts \(a=N-x\ge b=L-y\) are at least 18, with \(x,y\)
the double counts. Use the same fixed spaced X centers. Write \(E,F\)
for the relaxed lower bounds on numbers of isolated X and Y sites
and \(d=x-D\) for the upper bound on isolated X sites outside
the centers. As before \(D>x\) is impossible. At least \(T=E-d\)
isolated X centers are available.

* **One run.** Apply (1) of S128 with threshold 52 half contacts.
  With 18 or more units in one isolated list we can match 18
  opposite units for at least 54. For fewer units we require
  \(3c+j+p+(j+p-c)_+\le51\) with \(c\) units including \(j\)
  doubles, and \(p\) the smaller of \(c\) and the opposite double
  count. On X use \(j\le x\), strengthened to \(j\le d\) when
  available. On Y use \(j\le y\).
* **Large circles.** When \(T\ge21,\ y\ge16\), choose 21 centers
  and 18 Y units. When \(T\ge20,\ y\ge17,\ b\ge19\), choose
  20 centers and 19 Y units. Prefer Y doubles. In either case
  S128 gives 14 matches with at most two singleton Y's, sufficient
  for at least 54 half contacts. The check on \(b\) is needed
  since there may be just 18 units.
* **All 19 Y units.** Suppose \(b=19\) and \(17\le y\le18\).
  At \(T=18\) the same 14 matches would suffice, so failure
  implies the S128 bound \(P\le8+d\) on the number of X runs
  represented by the \(E\) sites. At \(T=19\) only the two
  exceptional orders (2) of S128 can remain. In a gap of type
  XYX containing a nonisolated Y site, use the same extra X,
  deleting the middle Y unit and forming the prescribed singleton
  or double. For the numerical calculation first label only one
  of the singleton Y's as single and all others as doubles.
  S128 supplies a matching of weight at least 54 for those labels.
  Restore the actual labels. At most one matched unit changes
  from size 2 to size 1. Its partner has size \(i\le2\), so
  the price \(2+ij\) falls by at most 2. The argument uses
  temporary labels only to select the matching. The actual
  grouping and spacing are precisely those of the legal S128
  replacement, and the [S83](SWING.md) drawing uses actual sites.
  It earns at least \(\lfloor52/2\rfloor=26\). Thus failure
  forces at least five distinct isolated Y runs, giving
  \(Q\ge\min(5,F)\) as in S128.

These restrictions use the same favorable choice of \(E,F\) sites
and the same monotone profile relaxation as S128. No assumption
on H endpoints or on how close optimum comes to the degree bound
is used in the comparisons.

## 2. Which capacities require the comparison

Let \(m\le M\) be the two H counts by index parity, \(n=m+[M>m]\),
\(U=m+n+1\) and \(v=\operatorname{OPT}\). The degree bound gives
\(v\le U\). Through \(v=53\) use [S110](PREFIX_SHARDS.md). Otherwise
\(m\ge26\). As in S128, unless three eighths already holds, the
previous results S99, S110 and S128 give
\[
 B=\max\{20,\lceil25v/73\rceil,\lfloor(9U-1)/26\rfloor,
                   \lceil(34622U-105332)/100000\rceil\}.
\]
The last term suffices at \(U\ge320\) by substitution and slope.
For \(54\le v\le U<320\), retain \(35B<12v\). The table lists
every remaining \(U\) with its request \(\lceil12U/35\rceil\).

| Capacity | Contacts required |
|---|---:|
| 73, 74, 75 | 26 |
| 108, 109 | 38 |
| 143, 144 | 50 |
| 146, 147 | 51 |
| 178, 179 | 62 |
| 181, 182 | 63 |
| 213, 216, 219 | 74, 75, 76 respectively |
| 248, 251, 254 | 86, 87, 88 respectively |
| 283, 286 | 98, 99 respectively |

As a separate derivation, \(9/26-1/304\ge12/35\).
Below 304, any failing score \(s\) is between 20 and 103.
Retain \(12\min(U,\lfloor73s/25\rfloor)>35s,\ 9U\le26(s+1)\)
and \(34622U\le100000s+105332\). Taking the largest \(s+1\)
per capacity gives exactly the table.

## 3. Algorithm and verification

Only use the previous guarantee outside the table. At a listed
capacity, [concentration.improve](concentration.py) may keep the
current walk if it meets \(12/35\) against the degree upper bound.
Otherwise mask excess H's as P, retaining the first \(m,n\) H's
of the respective parities without deleting positions. Use the
polynomial drawings in [S127 Section 2](LIFT.md), including the
nested matching and the marked and directed constructions. Stop
on reaching the requested score. Restoring H sites cannot lose
contacts. Prove the request directly on the selected word by
[S127 Section 3](LIFT.md), adding Section 1 above only at capacities
73, 74 and 75. Use the coarse tables through 22 and the quadratic
estimate for larger directional counts as in S128. All comparisons
are offline. The solver does not enumerate profiles or need \(v\).

[The unit calculation](check_slack_counts.py) and
[the edge calculation](replay_slack_counts.py) gave the following
results with assertions and undefined-behavior checks enabled
for the C++ profile generators. Their enumerations relax different
constraints, so the raw counts need not coincide.

| Check | Unit first | Edge first |
|---|---:|---:|
| Capacities | 21 | 21 |
| Profile queries after caching | 1,121 | 1,122 |
| Largest directed count | 28 | 28 |
| Detailed profiles | 10,252,698,783 | 10,270,387,628 |
| Queries also checked by the original Python generators | 148 | 148 |
| Unresolved | 0 | 0 |

[The drawing audit](audit_slack.py) includes
\(11\binom{19}{2}\cdot3=5,643\) two-singleton substitutions on
the two exceptional orders. The smallest returned matching weight
on those drawings was 53. It checks each walk both before and after
restoring the deleted sites. There are another 168 walks across
the 21 requests, including 123 selected-word solver steps, 21
direct requests, 21 nested matching drawings and three full solver
runs. The audit checks distinct vertices, unit steps and contact
counts from index pairs. The numerical proof uses the lower bound
52 and the S128 circle lemma, independent of those example walks.
External review and formal verification are pending.

## Reproduction

Run in SquareFold with Python assertions enabled. For the underlying
circle enumeration see [S128](CENTER_CIRCLES.md).

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_slack_counts.py
python3 replay_slack_counts.py
python3 audit_slack.py
~~~

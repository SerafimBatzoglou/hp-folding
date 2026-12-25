# Eleven thirty-seconds by recovering twelve pairs

**S131 theorem.** For every finite linear binary HP word on the
ordinary four-neighbor square lattice, the deterministic polynomial
algorithm [solve.best](solve.py) gives an injective unit-step fold
with both ends free and
\[
                        V\ge\frac{11}{32}\operatorname{OPT}.
\]
Only nonconsecutive adjacent H pairs score. This gives **34.375%
without additive loss**. The gain over [S130](BLOCKED_CENTERS.md)
is \(1/2144\). This computer-assisted result leaves the general
three-eighths question open.

At the critical optimum 67 we need 24 contacts. There are three
ways to get them by the [S83](SWING.md) drawing. Match 12 opposite
pairs with all partners doubles, 13 with at most four singleton
partners or 14 with at most eight singleton partners. We prove
a new sufficient condition for the first option and use S130 and
S128 for the others. To reach optimum 67 with equal parity
counts, both ends must be H. One construction also uses the
contact obtained by opening a cycle at these two H sites.

## 1. Twelve nested pairs

Use the centers and Y units of [S130 Section 1](BLOCKED_CENTERS.md).
The X centers have circular spacing at least four. They are free
if neither neighboring position is a retained Y site, and blocked
otherwise. A Y double consists of two H sites at spacing two,
grouped as in S130. Work throughout on the even circle padded
by four or five P's.

**Lemma.** If there are at least 28 centers and 15 Y doubles,
and at least 14 centers are free with respect to the 15 selected
doubles, then a legal fold earns at least 24 contacts.

**Proof.** Read all free centers and the 15 doubles as circular
tokens. Seek 12 nested opposite pairs. A deficient order has
fewer than 12 pairs. Use the [compatibility graph of S130](BLOCKED_CENTERS.md#1-the-compatibility-graph)
with \(h=12\). A blocked center can be used by dropping the one
or two units touching it. Distinct blocked centers touch disjoint
sites. If neither one nor two recoveries give 12 pairs, the
blocked centers must form a clique in the graph. The computations
below give the following bounds, counting orders up to rotation.

| Free centers | Deficient circles | Maximum clique size | At most this many centers in a failure |
|---:|---:|---:|---:|
| 14 | 24,593 | 13 | 27 |
| 15 | 1,912 | 10 | 25 |
| 16 | 125 | 5 | 21 |
| 17 | 3 | 4 | 21 |
| 18 | 0 | — | — |

For more free centers just take 18 of them. Each of the
12 recovered pairs earns four half contacts, as claimed.

### Verification of the table

Run the two independent procedures from [S130 Section 3](BLOCKED_CENTERS.md#3-two-independent-checks-of-the-table)
with `--twelve`. The first uses compositions of 14 and 15.
The same formula with 15,17 replaced by 14,15 gives
2,694,350 visits. The [run search](center_circles.cpp) leaves
25,128 rows before identifying rotations and testing all cuts.
[The interval computation](blocked_centers.cpp) checks all
starts at once, then inserts one X per possible position among
the Y tokens. At each size it bounds compatible sets by increasing
paths and tests full pairwise compatibility when that bound
would permit 28 or more total centers. There were 14,790,339
interval tests and nine path refinements with 850,570 search
nodes.

[The independent replay](replay_blocked_centers.cpp) uses X
weight 15 and Y weight \(-14\). Coprimality ensures exactly one
rotation with all proper nonempty prefix sums positive. It visits
\(\binom{29}{14}/29=2,674,440\) base orders. It tests every cut
against the reversed complement at common subsequence length
24, grows orders by insertion at every position, and computes
the maximum clique sizes by intersecting neighbor masks.
The 4,945,700 subsequence tests and 573,710 clique search nodes
give the same table.

## 2. The required capacities

Let \(m\le M\) be the H counts by index parity, \(n=m+[M>m]\),
\(U=m+n+1\) and \(v=\operatorname{OPT}\). The degree bound
gives \(v\le U\). For \(v\le53\) apply [S110](PREFIX_SHARDS.md)
at three eighths. Otherwise \(m\ge26\). Unless three eighths
already holds, combine [S99](SHORT_RUNS.md), S110 and S130
to obtain the prior guarantee
\[
 B=\max\{20,\lceil23v/67\rceil,\lfloor(9U-1)/26\rfloor,
                     \lceil(34622U-105332)/100000\rceil\}.
\]
The last term suffices at \(U\ge430\) by substitution and
slope. Retaining \(32B<11v\) for \(54\le v\le U<430\) leaves
31 possible optima and the following 46 capacities. The requests
are \(\lceil11U/32\rceil\).

| Capacities | Contacts requested in order |
|---|---|
| 67, 68, 69 | 24, 24, 24 |
| 99, 100, 101 | 35, 35, 35 |
| 131, 132, 134, 135 | 46, 46, 47, 47 |
| 163, 164, 166, 167 | 57, 57, 58, 58 |
| 195, 196, 198, 199, 201, 202 | 68, 68, 69, 69, 70, 70 |
| 227, 228, 230, 231, 233, 234 | 79, 79, 80, 80, 81, 81 |
| 259, 260, 262, 265, 268 | 90, 90, 91, 92, 93 |
| 291, 294, 297, 300 | 101, 102, 103, 104 |
| 323, 326, 329, 332, 335 | 112, 113, 114, 115, 116 |
| 355, 358, 361, 364, 387, 390 | 123, 124, 125, 126, 134, 135 |

A separate enumeration uses \(9/26-1/416=11/32\).
Below 416 a failing score \(s\) lies between 20 and 142.
Retain \(11\min(U,\lfloor67s/23\rfloor)>32s,\ 9U\le26(s+1)\)
and \(34622U\le100000s+105332\). Taking the largest \(s+1\)
per capacity reproduces the table.

## 3. Solver and endpoint condition

Keep the earlier proof outside the table. At a listed capacity,
[concentration.improve](concentration.py) may stop on meeting
the fraction against the actual degree bound. Otherwise use
the first \(m,n\) H's of the respective parities, masking other
H's as P without deleting positions. Try the polynomial S127
drawings, including S83 nested matching, isolated and marked
insertions and the directed and symmetric comparisons. Stop
when the request is met. Restoring H sites cannot lower the
score. The enumerations here are offline.

There is one additional case distinction at \(U=67\), where
\(m=M=33\). On the ordinary selection, S99 gives at least
\(\lfloor(9\cdot67-1)/26\rfloor=23\) unless we already have
three eighths. This suffices if \(v\le66\). In particular
the solver can return if the degree bound is below 67. To
reach 67, each parity needs a terminal H. Thus the word is even
in length with both ends H, and the solver also uses
[open_cycle.candidate](open_cycle.py) directly. On the all-H
word the two-row rectangle earns 32. Otherwise use
[S109 Section 1](SLOTS.md#1-what-to-prove) with \(m=33\)
and failed score at most 23.

Specifically, write \(x,y\) for the padded double counts
and \(u\) for the number of backbone HH edges. The unpadded
cycle adds one such edge and can increase each double count
by at most one. Sort each possible pair of unpadded counts as
\(i\le j\le16\). Put \(p=(u+1-2i)_+\) and
\(H(r)=(r-i)_+(r-3)_+\). Failure requires at least one pair with
\[
 33^2+2(33-i)(33-j)-2(u+1)
     +H(\lfloor p/2\rfloor)+H(\lceil p/2\rceil)
       \le45(66-i-j).
\]
The coefficient is \(2\cdot23-1\), since opening the last edge
of the cycle adds one contact. This uses exactly the unmasked
word. No analogous assumption is used at 68 or 69.

## 4. Count comparison

Follow [S127 Section 3](LIFT.md) with the table in Section 2,
the endpoint rule in Section 3, the coarse bounds through
directed count 22 and the quadratic bound thereafter. Allow
directed counts through 32 in the detailed search. The following
changes to [S130 Section 5](BLOCKED_CENTERS.md#5-finite-comparisons)
apply **only at 67, 68, 69**. Each selected parity count is
33 or 34. Order the colors so the unit counts \(a=N-x\ge b=L-y\)
are decreasing, hence both at least 17. As there, use the
\(a\) fixed spaced X centers. Let \(E\) be the lower bound on
isolated X sites, \(d\) the upper bound on the number outside
the centers and \(T=E-d\). Exclude negative \(d\).

* In the one-run calculation require weight at most 47 in a
  failure. At least 16 units against 16 opposite units already
  give 48 half contacts, and for smaller lists the S128
  single-run inequality applies.
* At \(T\ge14,\ a\ge28,\ y\ge15\) select 15 Y doubles.
  There are at least \(T\) free centers. Use Section 1.
* At \(T\ge15,\ a\ge27,\ y\ge13\) select 17 Y units preferring
  doubles. The S130 graph table gives 13 nested pairs. That
  table ignores unit sizes, giving two places to every Y unit
  even when it is a singleton. Thus the same argument works
  with four singletons at a cost of at most four half contacts,
  giving \(52-4=48\).
* At \(T\ge21,\ b\ge18,\ y\ge10\) or \(T\ge20,\ b\ge19,\
  y\ge11\), choose 18 or 19 Y units respectively, preferring
  doubles. The [S128 circle lemma](CENTER_CIRCLES.md) gives
  14 nested pairs, worth at least \(56-8=48\) half contacts.
* For \(y\ge9\) take \(j=\min(b,y+4)\). The alternating
  subsequence argument of S130 now gives \(P\le12+d+b-j\)
  for the number of X runs represented by the \(E\) sites.
  Indeed, 13 alternating pairs would suffice even after losing
  four half contacts to singleton partners.

These comparisons all concern legal lists for the nested matching
optimizer. There is no need to solve a maximum clique problem as
part of the polynomial folding algorithm.

The [unit calculation](check_twelve_counts.py) and independent
[edge calculation](replay_twelve_counts.py) give the following
counts. They relax different constraints in their enumerations,
so the raw profile counts need not coincide.

| Check | Unit first | Edge first |
|---|---:|---:|
| Capacities | 46 | 46 |
| Cached profile queries | 2,364 | 2,366 |
| Largest directed count | 31 | 31 |
| Detailed profiles | 80,678,330,326 | 80,754,771,095 |
| Queries compared with the original Python generators | 243 | 243 |
| Unresolved | 0 | 0 |

## 5. Drawing audit

[The audit](audit_twelve.py) independently verifies distinct
vertices, unit steps and contact counts by index pairs. It made
851 walk checks.

* On 72 layouts with 28 centers and 15 doubles the initial token
  circle is deficient. On 48 a single recovery suffices. The
  other 24 require two in the test. On another 48 layouts with
  27 centers and 17 units, four of them singletons, all 48
  require two recoveries for the thirteen-pair test. Each
  resulting walk is checked both with the selected sites and
  on the full input, giving 240 checks.
* On 106 words with two terminal H's and 33 H's of each parity,
  check the cyclic construction and the integrated solver step
  separately. This includes the all-H rectangle. On other words
  compare the cyclic units in both directions with a separate
  cluster grouping and check the unpadded score inequality
  directly. At eight lengths test the full solver with the
  original ends and with a P added at either or both ends,
  crossing the degree threshold. Together these give 244 checks.
* The 46 requests give 270 solver steps, 46 direct requests,
  46 nested matching drawings and five full solver runs.

The audit exercises the implementation. The proof for arbitrary
words uses the graph and count comparisons. External review and
formal verification are pending.

## 6. Reproduction

Run from SquareFold with assertions enabled. The prior graph
and fourteen-pair results have separate checks in S130 and S128.

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined center_circles.cpp -o .scratch/centers131
.scratch/centers131 --twelve >.scratch/twelve.words 2>.scratch/twelve.log
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined blocked_centers.cpp -o .scratch/blocks131
.scratch/blocks131 --twelve <.scratch/twelve.words
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_blocked_centers.cpp -o .scratch/rblocks131
.scratch/rblocks131 --twelve
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_twelve_counts.py
python3 replay_twelve_counts.py
python3 audit_twelve.py
~~~

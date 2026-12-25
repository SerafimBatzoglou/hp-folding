# Marked turns on the original circle

**S134 theorem.** For every finite linear HP string on the ordinary
four-neighbor square lattice, [solve.best](solve.py) constructs an
injective unit-step walk with both ends free in deterministic
polynomial time. Its number \(V\) of adjacent nonconsecutive H pairs
satisfies
\[
                         V\ge\frac{31}{90}\operatorname{OPT}.
\]
This is **34.4444…% with no additive loss**, a gain of \(1/5490\)
over [S133](EXTENDED.md). This computer-assisted proof closes
\(4/15\) of the gap from one third to three eighths. The unrestricted
three-eighths goal remains open.

The first place we need a better answer is optimum 61. A score
of 21 used to suffice. We need 22. When both parities have 30 H
sites, an optimum of 61 forces the two ends to be H on opposite
parities. We can temporarily join them, use marked turns even
across the join, and open the cycle to score an extra contact.
We also try the earlier linear constructions. The proof compares
the two sets of possible failures using the same string.

## 1. Where to change the algorithm

Let \(m\le M\) count H sites by index parity, \(n=m+[M>m]\),
\(U=m+n+1\), and \(v=\operatorname{OPT}\). A contact uses an
available side at each parity. An internal H supplies at most two
and an H endpoint at most three. If the counts tie, some parity
has at most one endpoint. This proves \(v\le U\). The actual
degree bound also uses which endpoints are H.

For \(v\le53\) use [S110](PREFIX_SHARDS.md). Otherwise \(m\ge26\).
On unchanged capacities, unless three eighths already holds, S110,
S133 and the ordinary selection in [S99](SHORT_RUNS.md) give
\[
 V\ \ge\ B(U,v)=\max\left\{20,\left\lceil21v/61\right\rceil,
 \left\lfloor(9U-1)/26\right\rfloor,
 \left\lceil(34622U-105332)/100000\right\rceil\right\}.
\]
At \(U=600\) the last term suffices even before rounding, and
its slope exceeds \(31/90\). The [first check](check_ring_counts.py)
retains \(54\le v\le U<600\) with \(90B(U,v)<31v\). The 30 possible
optima require the following 46 capacities. At each capacity use
the largest remaining request \(W=\lceil31U/90\rceil\).

| Capacities \(U\) | Required contacts \(W\) in order |
|---|---|
| 61, 62, 63, 122, 123, 124 | 22, 22, 22, 43, 43, 43 |
| 151, 152, 153, 183, 184, 212, 213 | 53, 53, 53, 64, 64, 74, 74 |
| 241, 242, 244, 245, 273, 274 | 84, 84, 85, 85, 95, 95 |
| 302, 303, 305, 306, 331, 332, 334, 335 | 105, 105, 106, 106, 115, 115, 116, 116 |
| 363, 364, 366, 392, 395, 421, 424, 427 | 126, 126, 127, 136, 137, 146, 147, 148 |
| 453, 456, 482, 485, 488, 511, 514, 517 | 157, 158, 167, 168, 169, 177, 178, 179 |
| 543, 546, 572 | 188, 189, 198 |

Independently \(9/26-1/585=31/90\), so any failure of these old
bounds has \(U<585\) and score \(20\le s<202\). Its largest
possible optimum is \(\min(U,\lfloor61s/21\rfloor)\). The
[replay](replay_ring_counts.py) requires both this maximum to
exceed \(90s/31\) and \(9U\le26(s+1)\),
\(34622U\le100000s+105332\). Request \(s+1\). This recovers the table.

At a listed capacity, [concentration.improve](concentration.py)
keeps a score sufficient against the actual degree bound. At
\(U=61\) we have \(m=M=30\). If the actual degree bound is at
most 60, the ordinary S99 bound already gives 21 and this suffices.
Otherwise the original word has even length and two H ends.
Try the two cycle constructions below.

For every request still needed use the linear constructions of
[S133 Section 2](EXTENDED.md). Select the first \(m,n\) H sites
on their respective parities, regarding the others as P without
changing any index. Try the S105 and S106 insertion searches,
S83 nested matching, then S94 with explicit request \((n,W)\)
including S85 when needed. Take the best score and allow stopping
at \(W\). Restoring H sites cannot reduce the score. The early
S99 test does not skip these requests since \(26W\ge9U\) and
\(100000(W-1)\ge34622U-105332\). Here \(30\le m\le285<320\),
so the requested search includes the fixed centers throughout.
All procedures are polynomial. We prove the requests directly
without assuming the guarantee of any replaced step.

## 2. Two comparisons on the original circle

For this section \(U=61\), \(m=30\), and the two ends are H on
opposite parities. At length 60 use two adjacent rows of 30 read
in opposite directions, giving 29 contacts. Otherwise both
parities have a missing H. Work modulo the original word length.
A simple cycle through all the sites in word order becomes a
legal linear walk on dropping its closing edge. The two endpoints
are now a nonconsecutive H pair. We gain exactly one contact.
If we fail to get 22 then both cycle scores are at most 20.

Let \(x,y\) be the double counts on the two parities in the
ordinary construction padded with P's. Each parity is partitioned
into maximal clusters of H sites at spacing two, then into doubles
with one singleton first in each odd cluster. Use \(u\) for the
number of HH backbone edges in the linear string. Removing the
padding adds exactly one edge, giving \(u'=u+1\). On each parity,
only the first and last clusters can merge. Joining clusters of
lengths \(i,j\) adds
\(\lfloor(i+j)/2\rfloor-\lfloor i/2\rfloor-\lfloor j/2\rfloor\)
doubles, either zero or one. Hence sort one of \(x,x+1\) and one
of \(y,y+1\) as \(r\le s\le15\). Put
\[
 a'=m-r,\quad b'=m-s,\qquad
 K'=41(a'+b')-m^2-2a'b'+2u'.
\]
We allow every such choice and may reorder the parities anew.
The two readings start X forward and Y backward, then reverse
both. They have the same double counts.

**First comparison.** Use [S102](OPEN_CYCLE.md) on the original
circle. Selecting alternate sites starting with the first X in
each cluster gives centers spaced at least four. Hence at most
\(m\) edges can touch them, while the \(r\) omitted X sites touch
at most \(2r\). Thus \(u'\le m+2r\). Write
\[
 p=(u'-2r)_+,\quad H(j)=(j-r)_+(j-3)_+,\qquad
 \delta'=\big(a'+b'-(m-2r)(m-2s)\big)_+ .
\]
Failure requires
\[
       K'\ \ge\ \delta'+H(\lfloor p/2\rfloor)+H(\lceil p/2\rceil).       \tag{1}
\]
Indeed the S102 bonuses over the two readings give the two
\(H\) terms after averaging. We save \(\delta'\) half contacts
per reading in the rounding estimate. Each unit pair occurs
once across the cuts. Basic prices are 3, 4 and 6, with 3 only
for two singletons. All bonuses and cap deductions are even
in half contacts, and deleting an overlap removes a pair with
a double. Only cuts containing a singleton pair can lose a half
contact. There are at most \((m-2r)(m-2s)\) such cuts among
\(a'+b'\), which proves the saving. The right side of the S102
bound before rounding up for the cycle is therefore at least
\[
 \frac{m^2+2a'b'-2u'-(a'+b')+\delta'
            +H(\lfloor p/2\rfloor)+H(\lceil p/2\rceil)}
      {2(a'+b')}.
\]
Comparing with 20 proves (1).

**Second comparison.** Use [S94](INNER_TURN.md) on the same
unpadded circle. Use its own rounding loss of \(a'+b'\) and
its own credits, without adding any from (1). For a directed
count \(q\) of Y-to-X edges let \(g(q,r)\) be the maximum of
\(\lceil 7q^2/16-2q\rceil\) and the minimum credit in the S94
incidence table with at most \(r\) marked X doubles and no
lower bound on incidences. Use just the quadratic term above
the table limit 42. S94 (1) applied to each reading implies
that for some \(0\le q\le u'\)
\[
               \max\{g(q,r),g(u'-q,r)\}\le K'.                         \tag{2}
\]

Here are the checks for applying S94 without padding.

* Both parities have a break, so the first sites and incoming
  marks of the units are defined separately in either reading.
  As in S102, all advances, distances and overlap tests are
  circular. The [S91 drawing](MATCHED_EDGES.md), [S92 outer
  cap](OUTER_CAP.md) and S94 terminal transitions use only
  these advances, marks and the two closing arcs. In particular
  an outer arc of length at least five has room for the S92
  contact whenever its two required sites are H. The terminal
  advance keeps only the first sites of the overlapping units.
  A unit-length cap is charged to its circular backbone edge.
  The outer and inner caps cannot use the same edge. The
  S94 allowance of two for a cut consisting only of an overlap
  is harmless in an upper comparison with 20.
* The marked-edge incidence counts and distance-one and
  distance-three exceptions in S94 use neighbors and cyclic
  order. The refinement following S94 (5) uses a break in a
  chain of predecessor pairs. In its notation, when
  \(h=f=g>0\) and \(A=B=c=d=0\), every first-marked unit lies
  in a fully marked overlapping pair with representatives
  \(j,j+1\). The four sites \(j-1,j,j+1,j+2\) are H. A
  distance-three exception at \(j\) requires a pair starting at
  \(j-4\). If all \(h\) starts were exceptions, iterating this
  predecessor would cover the entire circle by four-site H
  blocks, contradicting the missing H. Thus there are at most
  \(h-1\) exceptions, exactly the refinement used in the table.
* [The implementation](open_cycle.py) computes the two unit
  lists modulo the original length. For the neighbor queries
  of [tagged_plans](matched_edges.py) it includes copies of the
  membership sets shifted by one period each way. No copied
  site is drawn. The ordinary joined drawing routine closes
  both arcs on the original word. Opening it gives the extra
  contact in either reading.

Consequently any failure at 61 must admit a **single** pair
\(r,s\) satisfying both (1) and (2), as well as the linear
tests below. We do not need the two scores to be achieved by
the same drawing.

## 3. The linear tests and the last case at 61

Assume failure with \(t=W-1\). Use
[S133 Section 2](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities)
and [S132 Section 5](RETAIN.md#5-the-exhaustive-comparison) with
the following parameters. In the ordinary padded construction
let \(N,L\) be the selected counts ordered so that \(a=N-x\ge
b=L-y\), with \(x,y\) the corresponding double counts. Put
\(k=2b-L\) and
\[
 K=(2t+1)(a+b)+2u-NL-2ab,\qquad
 \delta=(a+b-(N-2x)k)_+ .
\]

1. Enumerate the double counts and \(0\le u\le\min(N+2y,L+2x)\).
   At 61 also impose Section 2 above. Use the preliminary
   incidence table through directed count 42 and the quadratic
   bound at every count. Omit the directed and flag comparisons
   at \(a=b\). Both calculations verify that only \(a>b,\ u<m\)
   reach the detailed comparison.
2. Use the S127 run restrictions and the S132 two-block bound
   (5) when applicable. For each split \(u=q_1+q_2\), use the
   S127 detailed profiles as in S132 step 4. In that notation
   \(E,F\) bound the two isolated totals from below, \(d\)
   bounds the isolated X sites outside the fixed centers from
   above, and \(T=\max(E-d,a-L+F)\) is a lower bound on free
   centers. Require \(p\le L-F\) for the linear incidence lower
   bound \(p\). Include \(\lceil(u-L+F)/2\rceil\) in the lower
   bound on omitted nonisolated X sites.
3. **At 61 only**, exclude
   \[
                   T\ge13,\quad a\ge24,\quad b\ge16,\quad y\ge12.
   \]
   Retain sixteen Y units, preferring doubles. Free centers
   stay free. The order and clique calculation of
   [S132 Section 3](RETAIN.md#3-thirteen-free-centers-and-sixteen-partners)
   guarantees twelve nested pairs, possibly after freeing one
   or two centers by dropping whole units. This part of the
   calculation is independent of which units are singletons.
   The [replacement proof](BLOCKED_CENTERS.md#1-the-compatibility-graph)
   allows two places even on a singleton. There are at most
   **four** singleton partners now, and no new ones are created
   by dropping units. Hence [S83](SWING.md) supplies at least
   \(\lfloor(4\cdot12-4)/2\rfloor=22\) contacts. This removes
   every detailed profile pair still under consideration at 61
   in the first calculation.
4. Use S133 step 3 on the remaining cases, including the
   alternating test with \(h=\lceil W/2\rceil\) and
   \(j=\min(b,y+4h-2W)\). For \(j\ge h\) require
   \(P\le h-1+d+b-j\), where \(P,Q\) are the numbers of X,Y
   runs represented by the chosen isolated sites. Impose S132
   (1) on these numbers. As in S133, minimize the sum \(Z\)
   of pairwise minima of run counts and require both
   \(2Z+2PQ+\delta\le K\) and \(2Z-PQ+G_0\le K\), using
   the combined credit lower bound \(G_0\) of S132 step 4.

The only use here of the small-circle tables of S128–132 is the
sixteen-unit test in step 3. In particular the two neighboring
requests at 62 and 63 use neither this test nor a cycle argument.

## 4. Verification and reproducibility

The two integer calculations leave **no unresolved cases**. This
contradicts the supposed failure in Section 3 and proves the
theorem. The [unit calculation](check_slots.py) sorts the directed
counts, uses the midpoint in (1) and tests the minimum credit in
(2). The [edge calculation](replay_slots.py) tries each directed
split, minimizes the singleton bonus over center allocations and
checks whether the incidence budget is feasible in each reading.
They reuse the separate C++ counts and Python comparisons of
[S132 Section 6](RETAIN.md#6-computations-and-reproducibility).

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 1,276,837,506 | 2,552,071,964 |
| Pairs of double counts | 270,048 | 351,224 |
| Cases entering the detailed calculation | 8,916 | 21,303 |
| Detailed parameter tuples | 2,132 | 2,135 |
| Largest detailed directed count | 31 | 31 |
| Detailed profiles before pruning | 68,441,601,550 | 69,450,609,264 |
| Parameter tuples checked against Python | 254 | 254 |
| Distinct final run tests | 1,297 | 4,671 |
| Unresolved | 0 | 0 |

The counts need not coincide. The unit calculation orders site
counts after enumerating the two possible parity assignments.
The replay follows the solver's tie rule, tries both orders of
directed counts and keeps separate missed-incidence classes.
It also tests the end blocks by enumerating double placements.
Both calculations cover the 46 requests. The preliminary tables
agree on all 27,434 incidence bounds through directed count 42.

[The walk audit](audit_ring.py) checks 951 circles, including
all 806 balanced H-ended words of even length through 14 with
at least four H sites per parity. It reconstructs the circular
groups independently, including 1,435 doubles crossing the
original join. It tests the predecessor argument on 247 instances
and checks the two score inequalities from the observed marks.
The all-H rectangles are checked separately. All 9,847 marked
plans on the short nonconstant words are drawn and scored.
The audit includes 145 solver steps at capacity 61 and 40
endpoint tests. Over the whole table it also checks 276 solver
steps, 46 direct requests, 46 nested drawings and four full
solver runs. All 11,355 checks of distinct vertices, unit steps
and contact counts by index pairs passed. These tests exercise
the implementation. The exhaustive inequalities establish the
result for arbitrary words. External review and formal verification
are pending.

Run in SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_ring_counts.py
python3 replay_ring_counts.py
python3 audit_ring.py
~~~

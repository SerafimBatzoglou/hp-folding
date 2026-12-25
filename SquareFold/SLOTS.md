# Using the order of isolated centers and opposite doubles

**S109 theorem.** On the ordinary four-neighbor square lattice, the
deterministic polynomial algorithm [solve.best](solve.py) gives
\[
             V\ge \frac{19}{56}\,\mathrm{OPT}
\]
for every finite linear HP string. Both ends are free, vertices are
distinct, each step is a unit step and only nonconsecutive adjacent
H pairs score. There is no additive loss.

The stronger \(V\ge17\,\mathrm{OPT}/50\) holds unless **all** of the
following are true.

* The odd and even index parities have 27 and 28 H sites in some order.
* Both ends are H on the parity with 27 H sites.
* The optimum is 56 and all available contact positions on every H
  are occupied in every optimum fold.

This is a necessary condition for failure. No counterexample is known.
The proof is computer-assisted and uses [S108](BLOCKS.md). The general
three-eighths question remains open.

## 1. What to prove

Let \(m\le M\) be the two H counts and \(U=2m+1+[M>m]\).
Each contact uses one side at each parity. The bound obtained from
two sides per H plus one for each H end, taking the smaller of the two
parity totals, is at most \(U\).

By S108 a failure of \(17/50\) needs \(m\le31\) and optimum 56, 59 or
62. At \(U=58,61,64\), the ordinary bound
\(\lfloor(9U-1)/26\rfloor\) of [S99](SHORT_RUNS.md) gives 20, 21, 22
respectively. The surplus alternative already gives three eighths.
In all other cases to be checked, [the solver](concentration.py)
uses the first \(m,n\) H sites of the two parities as in S108.
It evaluates the selection with all other H's treated as P, drawing
every residue. Restoring H's can only raise the score.

| \(U\) | \(m\) | Selected \(n\) | Required \(t+1\) |
|---:|---:|---:|---:|
| 56 | 27 | 29 if available | 20 |
| 57 | 28 | 28 | 20 |
| 59 | 29 | 29 | 21 |
| 60 | 29 | 30 | 21 |
| 62 | 30 | 31 | 22 |
| 63 | 31 | 31 | 22 |

As in S108 the candidates are the S105 and S106 insertions, S83
nested matching and S94 constructions including the S85 interval
search when needed. At 59 also use the cycle below. All are polynomial.
An early exit once the fraction holds against the degree bound or
at an exact solution suffices. Assume failure, so all relevant
candidates score at most \(t\).

At \(U=59\), S99 gives at least 20 on the ordinary selection. A failure
requires optimum 59, hence one H end of each parity. The length is
even. Use [S102](OPEN_CYCLE.md) on the unpadded cycle and the ordinary
selection on the padded circle. The all-H rectangle suffices directly.
In other cases each parity has a missing H. If the padded double counts
are \(x,y\), the unpadded counts are in \(\{x,x+1\},\{y,y+1\}\) by
[S107 Section 4](CONCENTRATION.md#4-combining-a-cycle-with-the-padded-word).
The unpadded HH edge count is **exactly \(u+1\)** where \(u\) is the
padded count. Sort each possible pair as \(i\le j\le\lfloor m/2\rfloor\).
Write \(p=(u+1-2i)_+\) and \(H(v)=(v-i)_+(v-3)_+\). S102 requires
\[
 m^2+2(m-i)(m-j)-2(u+1)+H(\lfloor p/2\rfloor)+H(\lceil p/2\rceil)
       \le (2t-1)(2m-i-j)
\]
for some pair. We only use this test at 59.

Once the table holds, a remaining failure requires \(m=27,M=28\),
optimum 56. Both ends must be H on the smaller parity, which then
has capacity 56. The other parity also has capacity 56, proving the
saturation assertion. [S108](BLOCKS.md) gives
\(\lceil21\cdot56/62\rceil=19\) here, proving the uniform fraction.

## 2. A restriction on the order of two kinds of units

Keep S108's notation. On the selected word padded with four or five
P's, X,Y have \(N,L\) sites, \(x,y\) doubles and \(a=N-x\ge b=L-y\)
units respectively. Doubles use sites at spacing two. Leave a singleton
first in an odd cluster. Write \(k=L-2y\). Use the fixed X centers
at alternate sites from the start of each forward cluster. Among these
take only the isolated centers, those having no immediate H neighbor.

Write \(E,F\) for the isolated site counts on X,Y. In the circular
list of H sites a run is a maximal block of one parity. Denote the
positive isolated counts per run by \(e_i,f_j\). An upper bound on
the **total** number of isolated X sites omitted from the fixed centers
is \(d=x-D\), using [S108 (2)](BLOCKS.md#2-two-blocks-of-x-units).
Thus the total \(T\) of isolated centers is at least \(E-d\).
If \(r_i\) of them lie in a particular X run then \(e_i\le r_i+d\).
Likewise \(e_i+e_j\le r_i+r_j+d\) for distinct runs.

Set \(h=\lfloor t/2\rfloor+1\), \(b_0=h-1\). We only need the next
arguments when \(y\ge h\). Each center can face one Y double for
two contacts by [S83](SWING.md#1-the-drawing-theorem). Centers are
spaced at least four. They cannot lie between the two members of a
Y double, nor next to a member. The selected units in any of the
nested lists below meet the S83 grouping and separation requirements.
In particular a failure forbids \(h\) such matches. Each \(r_i\le b_0\).

**Interval restriction.** Start just after a chosen X run containing
\(r\) isolated centers. List the \(y\) doubles in order and put all the
other isolated centers into slots \(0,\ldots,y\) according to how many
doubles precede them. Let \(s\) count centers in an interval of slots
\([i,j]\), and set \(l=i,\ w=y-j\). Then each of
\[
 \min(s,l+w),\quad\min(s+r,\max(l,w)),\quad
 \min(r,l)+\min(s,w),\quad\min(r,w)+\min(s,l)                    \tag{1}
\]
is at most \(b_0\).

Indeed, omitting unused sites, these groups are in cyclic order
\(X^r,Y^l,X^s,Y^w\), with Y here counting doubles. In the first
two comparisons match one group to the complementary arc in reverse.
For the third take \(Y^l,X^s\) forward against \(X^r,Y^w\)
backwards from the boundary after \(X^r\). This gives the two
contributions \(\min(r,l),\min(s,w)\). Starting before \(X^r\)
gives \(\min(r,w),\min(s,l)\). Skip any excess in each group.
If a group is empty the same argument uses just the remaining matches.

Let \(B_{ij}\) be the largest \(s\) allowed by (1), using infinity
when there is no restriction. For instance if \(l+w\ge h\), use
\(b_0\) as an upper bound. If \(\max(l,w)\ge h\), also use
\(b_0-r\). If \(\min(r,l)+w\ge h\), use \(b_0-\min(r,l)\) and
similarly for the other order. Set
\[
  D_0'=0,\qquad D_{j+1}'=\min_{0\le i\le j}(D_i'+B_{ij}).
\]
These are upper bounds on successive prefix sums of slot populations,
by adding the indicated interval to the prefix before it. Consequently
\(r+D_{y+1}'\ge E-d\) is necessary. Use the largest permitted \(r\)
plus \(d\) as a bound on one \(e_i\), retaining S108's bound too.
For \(y=14,h=11\), at \(r=7,8,9,10\) the respective total bounds
\(r+D_{y+1}'\) are \(19,17,16,15\).

**Two X runs.** Suppose two runs have center counts \(r\ge s\).
The Y doubles split into \(l\ge w\) on the two intervening arcs.
Again the two groups can match together against either arc, or
separately with larger against larger. Thus
\[
 \min(r+s,l)\le b_0,\qquad \min(r,l)+\min(s,w)\le b_0 .
\]
If \(r+s>b_0\) then \(l\le b_0\) and \(w\ge y-b_0\). If \(r\ge l\)
then \(s<w\) and \(r+s\le2b_0-l\). If \(r<l\), necessarily \(s\ge w\)
and \(r+s\le2(b_0-w)\). Therefore any two distinct X runs satisfy
\[
 e_i+e_j\le d+\max\{b_0,\ 2b_0-\lceil y/2\rceil,\ 2(2b_0-y)\}.    \tag{2}
\]

## 3. Two refinements of the whole-unit lemma

Keep S108 Section 2 and its \(H=\lceil(2(t+1)+k+2)/4\rceil\).
Use \(t+1\ge3x\) throughout this section. The aim is an upper
bound on the number of isolated Y sites in a single run.

* If \(a\ge2H\) and \(a-2H+1>x\), choose a division between
  blocks where the intervening X gap is at least four. Indeed, of
  the \(a-2H+1\) possible divisions at most \(x\) can have gap two.
  Each such gap enters a different double, since a singleton would
  start its cluster. There is no overlap between enlarged intervals,
  improving S108 (1) by one to \(2t-L-x\).
* Suppose \(H<a<2H\), put \(c=a-H,\ \Delta=2H-a\), and require
  \[
                4c+\lceil(x-\Delta)/2\rceil\ge 2(t+1)+k+2 .
  \]
  Order X units starting after the specified isolated Y sites as in
  S108. The first and last \(c\) units are disjoint. They leave
  only \(\Delta\) units between them, so at least one end block of
  \(c\) units has \(b'\ge\lceil(x-\Delta)/2\rceil\) doubles. Use
  it and the remaining \(H\) units as the two blocks. If there are
  at least \(c\) outside Y units facing the smaller block, pair all
  \(c\) of its X units. The price is at least \(4c-(k+2)+b'\),
  since changing an X from single to double adds at least one.
  This is enough. With fewer outside units S108's other argument
  is unchanged. Hence the bound \(2t-L-x+1\) holds in this case too.

## 4. Counting singleton bonuses in the product

For one reading use the notation of [S94](INNER_TURN.md#2-how-the-two-marks-constrain-each-other)
for the directional HH count \(q\). The X marked unit classes are
\(f,c,i,A\), respectively fully marked, first-only with short entry,
second-only, and first-only with long entry including singletons.
Use \(g,d',j,B\) for Y. Let \(n_X,n_Y\) be the actual long-entry
fully marked counts. Put \(R=q-f,\ S=q-g,\ T_X=R-i,\ T_Y=S-j\).
Here \(z\) counts second-second edges and \(h'\) pairs of mixed
edges in one overlap. Define
\[
 \begin{split}
 \sigma_X&=\max(R-x,g+j-z-h'),\\
 \sigma_Y&=\max(S-y,f+i-z-h'),\\
 C&=fg+A T_Y+(f+c)B+n_Xd'+c n_Y .
 \end{split}
\]
The \(\sigma\)'s lower bound the respective numbers of marked
singletons. At most \(x,y\) marked units can be doubles on each
side, and unpaired mixed edges require distinct singletons on
their first-site side by S94 (4).

For the part of \(G\) paid by pairs marked on both sides, an
additional lower bound is
\[
     RS-cj-d'i+C+\sigma_Xj+\sigma_Yi-2(R+S)+2z .                 \tag{3}
\]
Indeed over the complete product reserve one for every marked pair
except a short first-only against a second-only. The S94 count \(C\)
reserves second credits among first-marked pairs. A marked singleton
against any second-only unit also earns two by S91, giving the next
two terms on disjoint pairs. At most \(R+S\) opening pairs can lose
at most two each. For an overlap use the S94 net credit. Distance one
always covers the reserved amount. The \(z\) distance-three overlaps
contain two marked second sites. The reservation there is at most
one unless both units are fully marked, when it is two. The net credit
is respectively three or four, leaving at least two extra per overlap.
Take the maximum of (3) and S94 (6) before adding S108 (3) for
unmarked Y doubles. The losses at insertions are still treated
exactly as in S107, using the actual bonus table.

## 5. Finite comparison

Use [S107 Section 5](CONCENTRATION.md#5-finite-proof-and-replication)
with the six rows in Section 1, and the S108 improvements. The only
cycle test is the one in Section 1. At \(a=b\) skip the two directed
incidence tests and the flag test. The symmetric and spaced-center
bounds apply to either naming by [S91 Section 2](MATCHED_EDGES.md#2-earlier-comparisons-on-the-same-selection).
After the initial tests all surviving cases have \(a>b,\ u<m\)
and both directional counts at most 14. Use the initial S107
tables up through 22 as before.

Use Section 3 in the initial run bounds. In the detailed profiles
include (3) and take \(d=x-\max(q_1-v_1,q_2-v_2)\), where the
\(v_i\) bound incidences in S108. Combine the two readings and
apply Section 2, minimizing \(Z=\sum_{i,j}\min(e_i,f_j)\) as follows.

Enumerate the largest X part \(r\) subject to the bounds including
(1). For fixed \(r\) the remaining parts are at most \(r\), and at
most the right side of (2) minus \(r\) when that test is active.
Try all positive part counts. The S107 concentration lemma fills
the remaining X parts under this common bound and all Y parts
under theirs. Keep both inequalities of S107 (4). These tests also
work on relaxed lower totals \(E,F\). Deleting isolated sites
can only relax (2) and the two sums in S107 (4). For (1) the
upper bound on a single part is determined using the **largest**
\(r_i\) permitted by the lower total \(E-d\). It can only increase
when \(E\) decreases or \(d\) increases. Thus the profile dominance
reductions remain safe. No case survives.

[The forward calculation](check_slots.py) uses the slot prefix
recurrence, the formula (2) and the two extreme block sizes.
[The replay](replay_slots.py) derives the same product from the
edge counts, tests each possible size of a second group in (1)
and relaxes interval constraints including monotone prefixes.
It enumerates the two center counts and both intervening double
counts directly, and checks all allocations of doubles between
the two short end blocks. It computes minima by level counts.

| Calculation | Forward | Replay |
|---|---:|---:|
| Inventories | 1,125 | 1,412 |
| Initial profiles | 8,016,588 | 15,978,665 |
| Comparisons reaching detailed profiles | 1,320 | 2,497 |
| Detailed profiles generated | 38,596,212 | 38,596,212 |
| Distinct final run comparisons | 696 | 2,100 |
| Unresolved | 0 | 0 |

Run in SquareFold with assertions enabled.

~~~sh
python3 check_slots.py
python3 replay_slots.py
python3 audit_slots.py
~~~

[The audit](audit_slots.py) tests 816 slot bounds and 7,993 physical
words with both parities, including every such word through length 12.
It checks 15,986 products, 56,711 slot intervals and 490 whole-block
drawings against the S83 search. It exercises the added solver step
on 48 inputs and the full solver on six. Overall it checks 1,189
walks by distinct vertices, unit steps and a recount of 14,689
contacts by index pairs. The earlier proofs remain dependencies.
External review and formal verification are pending.

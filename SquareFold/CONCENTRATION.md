# How the lengths of isolated parity runs improve square HP folding

**S107 theorem.** On every finite linear HP word the deterministic polynomial
algorithm [solve.best](solve.py) constructs a self-avoiding unit-step walk on
the ordinary square lattice, with both ends free, scoring
\[
                  V\ \ge\ \frac{23}{68}\,\mathrm{OPT}.
\]
The score counts adjacent H pairs at nonconsecutive indices. There is no
additive loss. If \(m\) is the smaller of the two H counts by index parity,
we have the stronger bound
\[
                V\ \ge\ \frac{17}{50}\,\mathrm{OPT}
                \qquad (m\ge34\ \text{or}\ \mathrm{OPT}\ge69).
\]
In fact, a failure of \(17/50\) requires
\(\mathrm{OPT}\in\{56,59,62,65,68\}\). These values are necessary conditions
only. Three eighths remains open for general words.

The proof is computer-assisted. Its key tradeoff is that spreading isolated
sites over many runs helps the insertions of [S105](INSERTS.md), while a
run containing many such sites has a direct drawing. The latter also works
on the parity with very few well-separated sites, by trying two different
blocks of centers on the opposite parity.

## 1. Scores needing a new calculation

Write \(M\) for the larger count, \(n=m+[M>m]\) and \(U=m+n+1\).
Every scored pair uses both parities. Counting the two free sides of each
H and the extra one at each H end gives
\[
   \mathrm{OPT}\le U_*=\min_{p=0,1}(2h_p+d_p)\le U ,
\]
where \(h_p,d_p\) count H sites and H ends on parity \(p\).
Use [S99](SHORT_RUNS.md) at \(m\ge78\) for \(17/50\). For \(m<34\)
we have \(\mathrm{OPT}\le68\). For integers \(0\le v\le68\),
\(68\lceil35v/104\rceil\ge23v\), so [S106](FIVE.md) suffices.
For \(v\le50\) we already have \(3/8\) by [S103](TARGET_COUNTS.md).
At \(51\le v\le68\), necessarily \(m\ge25\). S103 supplies 19 contacts
on a selection of 24 of each parity, unless three eighths is already
attained. Testing \(50\max(19,\lceil35v/104\rceil)<17v\) leaves
exactly the five values in the theorem.

It remains to prove \(17/50\) for \(34\le m\le77\). Suppose it fails.
The solver cannot have stopped with an exact solution or three eighths
of the degree bound. By [S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs)
the ordinary comparison gives
\[
 W(U)=\max\left(\left\lfloor\frac{9U-1}{26}\right\rfloor,
       \left\lceil\frac{34622U-105332}{100000}\right\rceil\right)
      \ \le\ V\ \le\ t=\left\lfloor\frac{17U-1}{50}\right\rfloor .
\]
The S99 surplus alternative already gives three eighths. Of
\(69\le U\le156\), the following 28 values have \(W(U)\le t\).

~~~
69 71 72 74 75 77 78 80 83 86 89 92 95 98
101 103 104 106 109 112 115 118 121 124 127 130 153 156
~~~

[The additional solver step](concentration.py) selects the first \(m\)
minority and \(n\) majority H sites, treating all other H's as P. All
positions stay in the drawing. Restoring H's cannot decrease its score.
On this selection take the S105 and S106 insertion candidates and
the S94 constructions with the explicit request for \(t+1\), including
the S85 directed interval search if needed. We also include S83's
nested matching at \(U=74,80,86,106\) and S102's opening construction
under the conditions in Section 4 below. We can stop as soon as \(t+1\)
is reached or the degree bound gives the required fraction. Thus in
a failure all the relevant candidates score at most \(t\). These are
a constant number of polynomial procedures. The finite calculations
below are proof checks, independent of the input.

## 2. Three drawings limiting a single run

Use the selected word. Append four or five P's to form an even circle.
In each parity separately, group maximal clusters at spacing two into
doubles with a singleton first if odd, as in [S94](INNER_TURN.md).
Use names X,Y with site counts \(N,L\), double counts \(x,y\), and
unit counts \(a=N-x\ge b=L-y\). Put \(k=2b-L\), the number of Y
singletons. The counts are independent of reading direction. Fix the
\(a\) X centers obtained by taking alternate sites from the start of
each forward cluster. They have circular spacing at least four.

A run is a maximal block of one parity in the circular list of selected
H sites. A selected H is isolated if neither immediate neighbor is
a selected H. Let \(e,f\) be upper bounds on the number of isolated
sites in any one X or Y run, initially \(N,L\). Set
\(h=\lfloor t/2\rfloor+1\). The following restrictions are used only
at the four capacities where the solver includes S83.

**A run of X.** If \(y\ge h\), take
\[
                        e\le\lfloor(t+x)/2\rfloor .                 \tag{1}
\]
In a run with \(r>0\) isolated X sites, group just those sites into
singles and doubles. The number \(d\) of doubles is at most \(x\),
since a cluster of length \(j\) admits at most \(\lfloor j/2\rfloor\)
disjoint adjacent pairs at spacing two. All Y doubles lie on the
complementary arc of the span of these isolated X sites inside the
run. No Y double can straddle an isolated X, and the boundaries are
at least three steps from the nearest Y. Match the X units to Y doubles
in reverse order. The two sets have no consecutive selected sites
between them, and each arm satisfies the cluster condition of
[S83](SWING.md#1-the-drawing-theorem). If there are at least \(h\)
X units, use \(h\) of them for at least \(2h\) contacts. Otherwise
use all \(r-d\) for \(2(r-2d)+3d=2r-d\ge2r-x\). Failure implies (1).

**A run of Y, counting doubles.** If \(a\ge2h+3\), take
\[
                       f\le4(h-1)-2y+k .                            \tag{2}
\]
Consider a run with \(r>0\) isolated Y sites. List the X centers in
order starting after the run. Choose two blocks of \(h\) consecutive
centers, leaving at least one unused center before, between and after
the blocks. For each block use the interval from its first to last
center enlarged by one step at both ends. Call a Y double blocked
if either site lies in the enlarged interval. All unblocked doubles
lie entirely in the complementary arc and are at least three steps
from the boundary centers. If \(h\) of them are unblocked, match them
in reverse order to the block for \(2h\) contacts by
[S85](UNIT_SWITCH.md#2-the-directed-drawing-lemma). All center advances
are at least four, partner advances at least two, and neither cap is
a backbone edge. The S85 interval search includes this list.

Thus each block must block at least \(y-h+1\) doubles. The two sets of
blocked doubles are disjoint, since the end centers of consecutive
blocks are separated by at least eight steps in either gap. Every
double containing an isolated Y from the specified run is unblocked
for both blocks. Indeed in either direction that site is at least
three steps from the first intervening center and at least seven from
a used center. Its mate is only two steps away. There are at most
\(2(h-1)-y\) doubles unblocked for both, and at most \(k\) singletons,
which proves (2).

**A run of Y, counting sites.** Put
\(H=\lceil(t+1+k+2)/2\rceil\). If \(a\ge2H\), take
\[
                              f\le2t-L .                           \tag{3}
\]
Choose two disjoint blocks of \(H\) centers in the same order, now
without any required unused centers. Count individual Y sites outside
each enlarged interval. The intervals are disjoint by spacing four.
Every isolated Y site in the run lies outside both. Hence the two
outside counts sum to at least \(L+r\).

Each outside arc has at most \(k+2\) singletons upon restricting the
original units, since each boundary can split at most one double.
Indeed doubles occupy disjoint intervals of length two on the Y parity.
If the outside count is at least \(t+1\), prefer doubles. When enough
doubles are available, take \(\lceil(t+1)/2\rceil\) of them. Otherwise
take all \(d\) available doubles and \(s=t+1-2d\le k+2\) singles.
These need \(d+s=(t+1+s)/2\le H\) centers. Order the chosen partners
along the arc and use as many centers from the block in reverse order.
The same S85 drawing gives at least \(t+1\) contacts. Thus both outside
counts are at most \(t\), proving (3).

## 3. Minimizing the insertion contribution

Now let \(E,F\) count all isolated X,Y sites. In the \(P,Q\) runs
containing them write their positive counts as \(e_i,f_j\), and put
\(Z=\sum_{i,j}\min(e_i,f_j)\). Write \(u\) for the number of selected
HH backbone edges, and put
\[
 J=NL+2ab-(2t+1)(a+b),\qquad K=2u-J,\qquad
 \delta=(a+b-(N-2x)k)_+.
\]
Let \(G\) be the larger of the S94 extra credits on the two readings.
By [S106 (2) and (3)](FIVE.md#1-two-products-on-the-same-cuts), weakening
the product subtracted in (3) there to \(PQ\), failure requires
\[
     2Z+2PQ+\delta\le K,\qquad 2Z-PQ+G\le K,\qquad
     6Z+2G+\delta\le3K.                                           \tag{4}
\]
The third inequality adds the first to twice the second. Also \(G\le K\)
and \(G\ge2u-10\). This last bound is on the maximum over readings.

**Minimization lemma.** With totals \(E,F\), bounds \(e,f\) on the entries
and no run counts fixed, the minimum \(Z\) is obtained by taking full
parts and at most one remainder in each list. If the numbers \(P,Q\)
of positive parts are fixed, start each part at one and fill parts in
order to their bound until the excess is exhausted.

Indeed, fixing the Y list, the marginal gain from raising an X part
from \(l-1\) to \(l\) is the number of Y parts at least \(l\), a
nonincreasing function of \(l\). Moving one from a smaller part to
an equal or larger one cannot increase the sum. Allow parts to reach
zero in the unrestricted case. Apply the argument to both lists in
turn. For unrestricted counts the resulting formula with
\(E=Ae+r,\ F=Bf+s,\ 0\le r<e,\ 0\le s<f\) is
\[
 Z_{\min}=AB\min(e,f)+A\min(e,s)+B\min(r,f)+\min(r,s).
\]
A nonpositive bound is impossible for a positive total. In the replay,
the dot product of the two lists of counts of parts at least \(l\)
gives the same minimum, with or without fixing \(P,Q\).

When only lower bounds on \(E,F\) are available, it suffices to test
those totals, allowing the positive run counts to change. Delete
excess sites one at a time. Each pair of nonempty runs contributes
\(2\min(e_i,f_j)+2\) and \(2\min(e_i,f_j)-1\) to the two variable
terms of (4), both positive. Both sums can only decrease, even if
the last site in a run is deleted. This explains why the profile
reductions in the calculation below are safe.

## 4. Combining a cycle with the padded word

At \(U=71,77,83,103\) we have \(m=M,\ W(U)=t,\ 50t\ge17(U-1)\).
Thus a failure requires \(\mathrm{OPT}=U\). In particular the length
is even and both ends are H, one on each parity. Use the unpadded
opening of [S102](OPEN_CYCLE.md) as well as the padded comparisons.
The all-H rectangle there already gives \(m-1\ge t+1\).

Otherwise each parity has a break in its circle of sites at spacing
two. Removing the padding adds at most one spacing-two link per
parity. Merging two clusters can raise the sum of their half-lengths
rounded down by zero or one. Thus the unpadded double counts are
\(x\) or \(x+1\) and \(y\) or \(y+1\). Sort them as \(i\le j\)
and put \(a'=m-i,\ b'=m-j\). By the second calculation of
[S102 Section 3](OPEN_CYCLE.md#3-four-integer-comparisons), if
\[
 m^2+2a'b'+2\min_{0\le v\le a'}
       ((v-i)_+(v-3)_+-2(v+i))>(2t-1)(a'+b')
\]
the opened walk reaches \(t+1\). Discard a padded inventory if this
holds for every allowed unpadded choice. The replay uses S102's
first calculation, trying every cyclic HH edge count \(0,\ldots,m+2i\)
for each allowed pair. No assumption about the ends is used at the
other 24 values of \(U\).

## 5. Finite proof and replication

Here is the complete reduction to the integer tests. The detailed
profiles and earlier geometric comparisons are those of
[S106 Section 3](FIVE.md#3-finite-exclusion), with the following
ranges and relaxations.

1. For each of the 28 capacities set \(m=\lfloor(U-1)/2\rfloor\),
   \(n=\lfloor U/2\rfloor\). Enumerate all possible double counts
   from zero to half the respective site count, rounded down.
   Use \(a\ge b\), require \(J\le10\), and use Section 4. All cases
   passing \(J\le10\) have \(a>b\). For \(0\le u\le\min(N+2y,L+2x)\)
   use [S94 Section 3](INNER_TURN.md#3-finite-comparison), including
   its quadratic bound on \(u\), its two incident-center bounds
   using \(D,Q\), the bonus from spaced centers, and the S93 flag
   test. Keep the smallest possible incident count \(p\), since
   higher counts can only tighten the remaining tests.

2. Each parity has at least \((m-u)_+\) isolated sites. Since \(Z\)
   is at least the smaller total, require
   \[
       2u-10\le G\le C=\min(K,\lfloor(3K-\delta)/2\rfloor-3(m-u)_+).
   \]
   Split \(u\) into directed counts \(q,u-q\). In each direction
   use the S94 lower bound \(7q^2/16-2q\). Through \(q=22\) also
   use S94 (6) conditional on the number of X doubles and incident
   edges, with the stronger incidence restriction of S99. The two
   directions together must accommodate at least \(p\) incidences.
   The only survivors have \(U\in\{74,80,86,106\}, u<m\) and both
   directed counts at most 17. Thus both isolated totals are positive.

3. Apply Section 2 to obtain \(e,f\). In (4) first use the unrestricted
   minimum for totals \(N-u,L-u\). For each direction use S106's
   detailed profile with the actual long entries. Keep its lower
   bound \(g\) on that direction's credit, upper bound \(v\) on
   incidences and counts \(l_X,l_Y\) of long first marks. The
   remaining gap data of S106 can be dropped by (4). For two such
   rows require \(v_1+v_2\ge p\). By [S106 (4)](FIVE.md#2-mapping-the-two-readings-back-to-the-same-h-sites)
   use the integer lower totals
   \[
      E=N-\lfloor(u+l_{Y,1}+l_{Y,2})/2\rfloor,\qquad
      F=L-\lfloor(u+l_{X,1}+l_{X,2})/2\rfloor .
   \]
   These are exact for physical rows. A row with smaller or equal
   cost and larger or equal \(v,l_X,l_Y\) makes a failure easier
   by Section 3, and can replace a dominated row. We allow odd
   numerators after this replacement.

4. Put \(G_0=\max(2u-10,g_1,g_2)\). Test the last inequality of (4)
   at \(G_0\) and the unrestricted minimum of \(Z\). If it passes,
   enumerate \(1\le P\le E,\ 1\le Q\le F\) with \(Pe\ge E,\ Qf\ge F\)
   and test the first two inequalities at \(G_0\) with the minimum
   for those run counts. No case survives. This proves the theorem.

[The forward computation](check_concentration.py) starts with marked
unit classes, uses symmetry between readings, and stores the smallest
cost for each triple of lower requirements on \(v,l_X,l_Y\). It
maximizes the permitted credit over the feasible run counts.
[The replay](replay_concentration.py) starts with HH edge types,
tries both orders of readings, splits the minimum incident count
first, and keeps undominated long counts by scanning in order of
cost. It checks both run inequalities directly by level counts.
For tied site counts the forward computation identifies the two
assignments of site counts. The replay loops over labeled double
counts even when the sites tie.

| Calculation | Forward | Replay |
|---|---:|---:|
| Inventories | 15,218 | 19,406 |
| Initial profiles through 22 | 8,016,588 | 15,978,665 |
| Comparisons reaching detailed profiles | 441 | 720 |
| Distinct final run tests | 9 | 11 |
| Unresolved | 0 | 0 |

Run in SquareFold with assertions enabled.

~~~sh
python3 check_concentration.py
python3 replay_concentration.py
python3 audit_concentration.py
~~~

[The physical and arithmetic audit](audit_concentration.py) compares
the minima to 190,969 pairs of integer partitions. It checks the run
bounds against the two interval searches on 7,961 words with both
parities, including all such words through length 12 and 200
structured examples. It also exercises the solver step 56 times,
the explicit S94 request at all 28 capacities, and the full solver
at 71 and 74. In total it checks 1,040 walks by lengths, distinct
vertices, unit steps and an independent count of 8,566 contacts
by index pairs. These tests supplement the proof. S106 and its
dependencies remain necessary. External review and formal verification
of this result are pending.

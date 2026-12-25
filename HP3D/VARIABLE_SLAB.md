# Odd column counts and a strip comparison

**Stage 221.** For a linear HP string on the twelve-neighbor FCC
lattice, let \(h>0\) count H's. Record a 0 at each HH step
and a 1 at every positive gap between successive H's. Let
\(g,r,\ell\) count the ones, maximal groups of ones, and gaps
of at least two P's. Let \(y\) count **overlapping 101** in the
flags, equivalently internal maximal H runs of size two.

**Theorem.** The polynomial-time algorithm
[variable_slab.solve](variable_slab.py) earns at least **3/4**
of the maximum number of noncovalent H-H contacts at every
length if
\[
  1000g\le180h,\qquad 1000r\le43h,\qquad
  1000\ell\ge135h,\qquad 2y\ge r .                              \tag{1}
\]
There is no restriction on the largest H run, the order of
the groups or the P tails. Section 5 gives two stronger tests.
The previous classes and the [74.655% all-string guarantee](CLUSTER_GAIN.md)
are preserved. The exact correction for bounded H count can
be impractical. The unrestricted 3/4 question remains open.

A long H run can now occupy an odd number of columns at any
of sixteen fixed parameter choices, with depths up to 20 per
face. This reduces the loss from rounding a run to fit the
slab. The other ingredient is the [long-run strip](RUN_STACKS.md).
Where the slab estimates lose too much on long runs the
strip gains contacts. We compare a fixed weighted mean against
the best walk. The actual algorithm chooses a single layout
for the entire chain.

## 1. Placements

Use the FCC coordinates with steps given by signed unit
vectors and differences of distinct unit vectors. Use the two
faces, alternating rows and two sweep signs of
[TWO_SWEEPS Section 1](TWO_SWEEPS.md). For sign \(\sigma=\pm1\)
a column has sites \((x,[\sigma=1]+\sigma j,z)\) of level \(j\).
Its usual levels are \(0,\ldots,k-1\).

For a maximal H run of size \(m\) we may omit it for zero.
Otherwise choose \(n\ge2\) columns, \(q\) missing outer sites
(cuts), \(e\) inner holes, \(a\) rises and a bit \(c\) indicating
a first unused H. Put \(t=n/2\), which may be a half-integer.
Use the following menu.

* For even \(n\) take the [DIAGONAL_SLAB](DIAGONAL_SLAB.md)
  choices. At \(n=2\lfloor m/(2k)\rfloor\) take \(q=e=0\)
  and \(a=\min(n-2,m-kn)\). At \(n=2\lceil m/(2k)\rceil\)
  with \(D=kn-m>0\) take \(a=0\) and
  \(q=0\) or \(\min(n,D)\), \(e=D-q\le k-[q>0]\).
* If \(n=\lfloor m/k\rfloor\) is odd and at least three,
  take \(q=e=0,\ a=\min(n-3,m-kn)\).
* If \(n=\lceil m/k\rceil\) is odd and at least three,
  with \(D=kn-m>0\), take \(a=0\). For \(D\le n\)
  allow \(q=D,e=0\). For \(D>n,\ n\ge5\) allow
  \(q=n,e=D-n\). Also allow \(q=0,e=D\) for \(n\ge5\).

In each option \(c=[m>kn-q-e+a]\). The algorithm only
uses \(k\ge3\). It skips singletons. Restore all unused
letters with their actual labels on the connecting paths.

Use pairs of successive columns as tiles. For odd \(n\)
use one triple **last** when \(e=0\), **first** otherwise.
Cut the first \(q\) columns, except that for positive even
\(q<n\) transfer the last cut to the last column. Thus
the prefix of cuts has odd length whenever it ends inside
the run. Internal joins between tiles have equal endpoint
depths in a cut run. In the triple-first case either every
column is cut or none is. Inner holes always occur in the
last pair with equal depths. Use the partial-pair traversal
of [RIPPLE Section 2](RIPPLE.md), splitting the retained count
equally up to one and giving the extra site to the first
column exactly when the forward step can rise by one level.
This preserves both outer endpoints.

In a rising run only the joins between tiles receive rises.
There are \(n-2\) eligible columns for even \(n\), \(n-3\)
for odd \(n\). Give both columns of successive joins an
extra level, with one single rise for odd \(a\) on the side
allowing a diagonal. If it must be on the right of the first
join, do that one first and the double rises afterwards.
Otherwise put the double rises first and use the actual step
at the remaining join to decide its side. On straight rows
the raised columns are \(1,\ldots,a\) in zero-based order,
shifted by one when the row is odd and \(a\) is odd. These
are exactly the two lists of DIAGONAL_SLAB. A final triple
can acquire one extra site at the top of its first column.
Both external endpoints of a rising run stay at depth \(k\).

### Traversing the triples

Enter at the outer site of the first column and exit at the
outer site of the third. The possible depths, with minimum
\(b\ge2\), are
\[
 (b,b,b),\ (b,b+1,b+1),\ (b+1,b+1,b),\
 (b,b+1,b),\ (b+1,b,b).
\]
A forward footprint step permits level change zero or one
signed unit. On a straight row the two signs coincide. The
table gives paths for sign \(+1\), writing column then level.
For sign \(-1\) use the reversed depths and reverse the
traversal and column numbers. Include the reflection of
the last pattern when applying this rule.

|Depths|Path|
|---|---|
|222|01 00 11 10 20 21|
|233|01 00 10 20 21 11 12 22|
|332|02 01 12 11 00 10 20 21|
|232|01 12 11 00 10 20 21|
|322|02 01 00 11 10 20 21|
|223|01 00 11 10 20 21 22|
|333|02 01 00 10 20 21 11 12 22|
|344|02 01 00 10 20 21 11 22 12 13 23|
|443|03 02 13 12 01 00 10 20 21 11 22|
|343|02 13 12 01 00 10 20 21 11 22|
|433|03 02 01 00 10 20 21 11 12 22|
|334|02 01 00 10 20 21 11 12 22 23|

Every path uses a horizontal base edge. Raise the path two
levels. Replace that edge by descending one step, taking the
long way round the six-cycle
\(01,11,21,20,10,00,01\) between the corresponding columns
and ascending one step. This inserts all six sites and leaves
a horizontal base edge for induction. The program searches
the base cases and uses this induction. At a change of sign
go down the first column, across level zero and up the last.
Put the unused beads of the middle column on the outgoing
contour detour. There is at most one such triple per turn.
Even when followed by another tile in the run its exit and
the next entry have the same depth, so the extra letters fit.

### Crossings, tails and local words

Set aside two consecutive tiles nearest half the column count
as in [ODD_SLAB Section 2](ODD_SLAB.md). Use a straight walk
for fewer than four tiles. The remaining face lengths are
both \(N/2+O(1)\) where \(N=\sum n\), because each tile has
two or three columns. Put the entry column of the first
set-aside tile and exit column of the second at the crossing.
Each tile has enough letters even in a shortened pair. Determine
any incident single rise by the actual step as in RIPPLE.
Route the intervening letters on the two crossing rays and
use the usual outward contour at every other join. External
depths differ by at most one with a spare bead when unequal.
Within the run, equal depths or an actual rise diagonal suffice.
Every exterior column has at most one outer join and the two
faces have disjoint outward regions. This proves self-avoidance
for arbitrary positive lengths. Use straight extensions away
from the rows at the two ends.

For the optional local version set
\(W=1+\lfloor\sqrt{\lfloor h/(4k)\rfloor}\rfloor\),
\(l=\lfloor\sqrt W\rfloor\). Reserve \(W+10+\lfloor 2h/((k-1)l)\rfloor\)
letters at each end. Use widths \(l\) through \(W\). From the
positive endpoint continue in its row to abscissa \(-2\) or
\(w+1\) in the sweep direction, go to \(y=2\) if at 1, then
move opposite the sweep in height. This is the exit of RIPPLE.
The first tail goes with the sweep. Every active run has
\(m\ge kn-q-e\ge(k-1)(n-1)\ge(k-1)n/2\), even for a partial
last pair with all columns cut. Since \(N\le 2h/(k-1)\), the
height span of the occupied rows is at most \(1+\lfloor 2h/((k-1)l)\rfloor\)
and both reserves suffice. Invert centrally if necessary.
The first and last heights are now minimum and maximum.

## 2. The additive estimate

Define \(Q,A,C\) as the sums of \(q,a,c\), \(T=N/2\) and
\(u_i=\min(2,(e-2i)_+)\), \(U_i=\sum u_i\). Let \(F\)
count joins at which the preceding run leaves an H, the
entire connector is HP, and the next column has a cut.
Set \(H'=A+C\). For each active run set
\[
 B=(10k-3)t+1-8q+(q-1)_+-11e+(2e-3)_+
        +(2a-1)_++[q=n]-[q=0].
\]
The same width and offset averaging as in TWO_SWEEPS gives
a walk of score at least
\[
 \sum (B+a+c)+\tfrac12(C-F)+K/T-O_k(1+h^{3/4}),                  \tag{2}
\]
where
\[
 K=\max_{X=A,A+F}\left[
       (Q+X/4-H'/2)^2+\tfrac34(H')^2+\tfrac3{16}X^2
      \right]+U_0^2+\tfrac32\sum_{i\ge1} U_i^2 .
\]
Use zero for the quotient when \(T=0\).

Here are details justifying the change in tile counts in (2).

1. The complete two-face prism has \((12k-3)T\) edges up to
   perimeter and crossing errors. Both footprints are initial
   segments of the same row order with sizes \(T+O(1)\).
   Charge nine edges per cut and twelve per inner hole, returning
   the adjacent missing pairs within a cut interval and the
   \((2e-3)_+\) missing pairs within the last tile. At an
   external join return the two facing cut bits minus one, a
   lower bound for their product. With a split cut the lost
   consecutive pair is restored by the extra facing bit.
   These rules give \((q-1)_++[q=n]-[q=0]\) per run up to
   bounded end effects, including when \(q=n\) is odd.
   A regular rise has a vertical and a row diagonal edge, and
   successive rises share \((a-1)_+\) edges. Subtracting
   \(kn-q-e+a-1\) internal covalent pairs gives \(B\).
   This subtraction is valid even if the traversal of a triple
   uses a different set of covalent edges.
2. Give each rise and each first unused H its transverse diagonal
   to the usual outer level unless blocked. Every first unused H
   with a following active run is on a high site by
   [DIAGONAL_SLAB Section 2](DIAGONAL_SLAB.md). The last and
   penultimate columns both reach the usual outer level before
   raising. Except in the \(F\) cases, the new site stays above
   the last column and in odd rows has an additional diagonal
   to the preceding column at the usual outer level. This edge
   is noncovalent even if that column has a rise. The mean
   extra credit is \((C-F)/2\) up to end effects. Use the bias
   \(-1\) in twice the objective, with its sign reversed on
   odd rows, to take account of this directional credit.
3. The masks in **masks** are on *columns*. On straight rows
   the list of rises is as in Section 1. Each of the \(F\)
   connector sites switches to the next column on odd rows.
   Each of the \(A+F\) switching particles moves one column,
   using ordered matching for simultaneous rises. Each inner
   hole remains in the same pair, with the longer half of the
   hole list on the first column on even rows and the last
   column on odd rows. Nothing requires the global index of
   the first column of a pair to be even.
4. Thus the directed obstruction calculation of
   [TWO_SWEEPS Section 2](TWO_SWEEPS.md) applies on each face.
   It counts transverse cut and high pairs at index distance
   above one and charges a blockage only for a high site and
   a cut at the same abscissa in the directed neighboring row.
   For clarity, matching the two high lists as there gives
   reference marks \(p_i=x_i+y_i\) with \(x_i\) the
   parity-changing particles, and \(b_i=x_i/4+y_i/2\). We
   can count just the rises or include the \(F\) switches.
   With cut indicator \(q_i\) the pair coefficient is at least
   \[
   (q_i-b_i)(q_j-b_j)+\tfrac34p_ip_j+\tfrac3{16}x_ix_j .
   \]
   Summing the sliding windows yields the first three squares
   of \(K\) divided by \(T\). Indeed the two lists can be
   zero-padded to common length \(T+O(1)\) without changing
   any pair. The denominator changes the estimate by \(O_k(1)\).
   The equal-level hole lists and extra cross-level edges on
   one parity give the remaining squares by
   [INNER_SLAB Section 2](INNER_SLAB.md). That argument uses
   the index shift of an inner hole within its pair and applies
   also when the partial pair follows a triple.
5. The actual search uses both signs, widths from
   \(\lfloor\sqrt W\rfloor\) to \(W\) and all \(2w\) offsets.
   The smoothing and small-width losses in the cited estimates
   are \(O_k(1+W+T/W)\). The omitted end, turn, and crossing
   terms cost \(O_k(1+w+T/w)\). In particular each run has
   fewer than \(2k\) rises and at most one triple, and a
   shortcut drops at most \(k-1\) middle-column sites. Only
   boundedly many credited incidences are affected per turn
   for fixed \(k\). The masks omit crossing tiles and the last
   unused H if there is no following run. The selection rule
   of **two_sweeps.choose** takes any layout attaining \(K/T\)
   in the corrected pair count, or a maximizer. The call uses
   \(N\) in place of \(T\) and doubles the target to avoid
   half-integers. Together the errors are \(O_k(1+h^{3/4})\).
   Fewer than four tiles cost \(O_k(1)\) in the claimed price.

### Using the full high-site count

For a key \((k,L,P,S_0,S_1)\) let
\((\lambda,\mu,\nu_0,\nu_1)=(L,P,S_0,S_1)/64\). All entries
are nonnegative. We can relax the old sufficient condition
\(4L+15P\le256\) to **\(4L+3P\le256\)**. Indeed take \(X=A+F\).
Use \(z^2/T\ge2uz-u^2T\) in each square of (2), using the
same \(\mu\) separately for \(H'\) and \(X\). Replacing \(X\)
by \(H'\) in the linear terms then costs only
\[
 (\lambda/2+3\mu/8)(C-F)\le(C-F)/2 .
\]
The \(3(H')^2/4\) term already counts all high sites. Keeping
levels zero and one of the inner holes, the resulting price is
\[
 \begin{split}
 V={}&B+a+c+2\lambda(q-(a+c)/4)+\tfrac{15}8\mu(a+c)
          +2\nu_0u_0+3\nu_1u_1\\
     &-t(\lambda^2+\tfrac{15}{16}\mu^2+\nu_0^2+\tfrac32\nu_1^2).
 \end{split}                                                     \tag{3}
\]
Write \(V_j(m)\) for the maximum at key \(j\), including
omission. The exact integer in **decision** is \(131072V_j(m)\).
By (2) each key attains \(\sum_m V_j(m)-O_k(1+h^{3/4})\),
summing over maximal H runs with multiplicity. This statement
is uniform in all P lengths.

## 3. Coupling to the strip

Use the following weights \(w_j\), together with weight
\(s=112197\) on the second strip price of
[RUN_STACKS Section 1](RUN_STACKS.md). They sum to one million.

| \(k\) | \(L\) | \(P\) | \(S_0\) | \(S_1\) | Weight |
|---:|---:|---:|---:|---:|---:|
|3|11|2|3|0|298050|
|4|16|1|7|0|215030|
|5|12|2|8|3|74902|
|6|10|2|3|2|53669|
|7|10|5|6|4|55994|
|8|9|6|3|3|23661|
|9|11|9|4|4|30209|
|12|10|11|3|3|39939|
|15|33|4|1|1|2945|
|16|0|41|1|1|14076|
|17|4|42|1|1|23111|
|17|52|8|1|1|10514|
|17|53|8|1|1|1248|
|18|13|38|1|1|20748|
|18|38|18|1|1|746|
|20|28|30|2|1|22961|

Write \(p=4188750,\ b=7260270\). Put
\[
 f(z)=\max(0,84(z-143),104(z-151),114(z-159),
                   124(z-166),129(z-173),134(z-189)).
\]
The crucial inequality on a **single** run of length \(m\ge3\) is
\[
 \sum_j w_j V_j(m)+s f(m-1)/200 \ \ge\ p(m-1)-b.                 \tag{4}
\]
For \(3\le m\le3000\), multiply the difference by
\(200\cdot131072\). The minimum integer is 827340000 at 4.
The [independent evaluator](variable_slab_checks.py) rebuilds
each option from edge deletions and tangent values. This check
needs no floating point or optimization software.

For the tail, the even floor choice has \(n>m/k-2\), in
fact \(n\ge(m-2k+1)/k\). Its price is at least
\(d_j(m-2k+1)\) where
\[
 d_j=\frac{10k-3}{2k}
       -\frac{16L^2+15P^2+16S_0^2+24S_1^2}{131072k}.
\]
Indeed \(d_j>0\) and the net contribution of rises and spare
sites is nonnegative by (3). Use \(134(m-190)\) for the
strip. The resulting lower bound on the difference in (4)
has slope \(22773732920959/1169817600\) and value
\(4415988446536867/584908800\) at 3001, both positive.
This finishes the infinite check.

## 4. Eliminating the run lengths

The sums in (4) vanish at sizes one and two. Apply it only
at size at least three. The sum of \(m-1\) over all runs is
\(h-1-g\). The nonsingleton runs correspond to maximal runs of
zeros, numbering at most \(r+1\), and at least \(y\) are of
size two. Since \(b>p\), the total on the left is at least
\[
                p(h-1-g)-b(r+1)+(b-p)y.
\]
For the strip add its base term \(s(720h-75g-112r)/200\),
discarding the nonnegative positive-group gain. The largest
predicted whole-word score is at least this weighted mean.
Consequently the following estimate holds without restricting
the input, with a constant end cost absorbed in the error.
\[
 \begin{split}
 10^6 M={}&p(h-g)-br+(b-p)y+s(720h-75g-112r)/200,\\
 \mathrm{score}&\ge M-O(1+h^{3/4}).                             \tag{5}
 \end{split}
\]
Here the score is for the competition between the best
predicted slab and the strip before the optional early exits
of **fast**. The function **best**
chooses the key maximizing the sum in (3). The competition can
use the higher predicted score only, since all error bounds
are uniform. On a local word the same estimates hold after
reservation. A cut costs a bounded amount in any fixed
\(V_j\) because \(V_j(m)=d_jm+O_k(1)\), by the bounded
remainders of the menu. This also proves the required
stability for use on dyadic cores.

## 5. The test and the algorithm

Write \(B_*\) for the nonnegative allowance of
[RIDGE_SLOTS](RIDGE_SLOTS.md) and
\(D=20h-2g-3(r+\ell)-B_*\). Thus \(\mathrm{OPT}\le D/4+1\).
Let \(C\) be the larger of the two RUN_STACKS prices in
units of \(1/200\). The test **new_class** is
\[
 \max\left(M,\ \max_j\sum_m V_j(m),\ C/200\right)
                  \ \ge\ 3D/16+h/10^6 .                         \tag{6}
\]
The three predictions give 3/4 on positive tests for all
sufficiently large \(h\). For (1) use the \(k=13\) allowance
\(B_*\ge 3(69\ell-81r-12g)/6445\) and \(y\ge r/2\).
The lower bound on \(M-3D/16\) decreases in \(g,r\) and
increases in \(\ell\). At \(g/h=.18,\ r/h=.043,\ \ell/h=.135\)
the margin per H is
\[
       \frac{12938320293}{64450000000000}>.0002 .
\]
This proves (6) with slack.

The program tests the predicted winner on positive tests
from 512 H's on, using the slab when the strip requires more
H's. It can return early on certifying 3/4, otherwise keeping
the earlier algorithm as a competitor. The slab uses \(O(h)\)
layouts per key, each with at most linear work in chain length.
On any remaining failure of the required ratio, including
previous classes, **solve** runs the [SHELLS](SHELLS.md)
exact algorithm. The H count of these failures is bounded by
a constant independent of all P lengths, proving polynomial
time in the total length. The constant can be very large.
**fast** omits this last step.

## 6. Validation and an example

Run **python3 variable_slab_checks.py** with assertions enabled.
The checker tests the printed paths and 760 signed triple
traversals in cubic coordinates. It independently rebuilds
48,000 run prices, checks the affine tail, and verifies the
nonlinear-to-linear comparison on physical layouts. It audits
512 forced walks with 1,024 faces, including 7,371 turn tiles,
32,824 straight columns and 1,058 first-unused-H cases, then
128 automatic walks, 16 joined walks and 511 short exact optima.

For a reproducible family, take this multiset of nonsingleton
H runs per repetition.

|Size|2|3|4|5|8|11|135|147|153|155|165|172|177|188|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|Count|43|12|7|10|3|2|1|1|1|1|1|1|1|2|

Use these zero runs (sizes minus one) alternating with 70 groups
of four ones and 16 of five ones, with 270 long gaps per
repetition. Start with a 187-zero run, finish with a group
of ones, and remove one final short gap and its terminal H
over the entire word. Thus with \(j\) repetitions,
\((h,g,r,\ell,y)=(2000j,360j-1,86j,270j,43j)\).
Condition (1) holds. There are no zero runs longer than
187 or positive groups longer than five.

Per repetition the best of the 20 SLAB_MIX keys and the
16 keys here restricted to even column counts predicts
\(234054985/32768<7143\). The strip predictions also fall
below 7143. With odd columns allowed the prediction is
\(236382793/32768>7213\), at depth 17. These compare lower
estimates before boundary costs. They do not bound how well
the old walks can perform.

The independent check uses shuffled orders with fixed seed
221. These are the actual scores of the selected slab walk.

|H count|Contacts|Upper bound on optimum|
|---:|---:|---:|
|2,000|5,903|9,550|
|20,000|70,785|95,522|
|100,000|366,415|477,608|
|400,000|1,489,062|1,910,430|

The two larger examples also went through **solve** and
certified the desired ratio immediately. The first two show
why (5) alone is insufficient at finite size.

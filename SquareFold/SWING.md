# Nested matchings with two-step pairs on both arms

**S83.** Use the ordinary four-neighbor square lattice and a finite
linear HP word. Both ends are free. Only adjacent H sites at
nonconsecutive indices score. Write \(m\) for the smaller H count by
index parity. An H site is isolated here when neither immediate
neighbor is H. A missing neighbor at a free end counts as P.

**Theorem.** The polynomial algorithm [solve.best](solve.py) attains
the following guarantees, including the endpoints.

1. **Three eighths** of optimum if the larger parity contains at
   least \(\lceil6m/5\rceil+3\) isolated H's. There may be HH anywhere
   else. In particular, without HH it suffices to have this many H's
   on the larger parity.
2. **69/200** of optimum on every input without HH, with no size,
   order, spacing or balance hypothesis beyond the absence of HH.

There is no additive loss in either assertion. The general
three-eighths problem stays open. The proofs are computer-assisted.

The new ingredient is a construction realizing the weight of
**any nested matching of whole units on both arms**, with just
one rounding at the end. A unit is a singleton or two H's two
steps apart. This also supplies a sufficient condition for three
eighths on arbitrary words. The [S82](BILATERAL.md) result needed
a fixed orientation and lost up to two half units even before cap
costs. Allowing a second pending H on each arm lets us change
orientation and lose at most one half unit in total.

## 1. The drawing theorem

Pad by four or five P's to even length. Choose any H sites,
no two consecutive. Use index parities X and Y. Inside each
maximal cluster of selected sites spaced two steps apart, make
disjoint pairs, leaving a singleton anywhere possible if the size
is odd. Each cluster has only one parity, since nonconsecutiveness
rules out any intervening selected H. This gives a circle of units.

Match opposite units in nested order, so that from some cut the
matched units read \(i_1,\ldots,i_t,j_t,\ldots,j_1\), with pairs
\(i_k,j_k\). Each unit is used at most once. Assign charges
\[
 \begin{array}{c|cc}
  &\text{singleton}&\text{pair}\\\hline
  \text{singleton}&3&4\\
  \text{pair}&4&6
 \end{array}
\]
and let \(H\) be the sum. Then [swing.py](swing.py) constructs a
walk of the whole word of score at least \(\lfloor H/2\rfloor\).
In particular it is sufficient to reach \(2\lceil3U/8\rceil\)
for any valid upper bound \(U\) on the original optimum.

### Labels in one direction

Read both arms inward, the first forward and the second backward.
An orientation block is a maximal interval with X on the same
arm. A change gives an odd advance of at least three on **both**
arms. Inside a block, advances are even and at least two. On
each arm express a unit by the advance into its first site,
followed by two if it contains a second site. The four labels are
\[
        L=(4),\quad S=(4,2),\quad T=(2,2),\quad Z=(2).
\]
Here 4 means any even distance at least four. At an opening or
change take L or S with the initial advance replaced by the
opening convention or by an odd distance at least three.

Within each arm and block allow at most one singleton in each
cluster of sites spaced two apart. In particular S followed by
zero or more T's can precede Z. After L or Z, subsequent T's do
not authorize another Z. The property follows from the original
grouping because deleting whole units cannot merge two clusters
across a longer gap. It allows a cluster to be read in reverse
without moving the singleton. Reassigning that singleton could
change the total charge when both arms have pairs.

### Finite induction

A record consists of a contact interface, pending suffixes of
advances on the two arms, and a balance. The balance is a lower
bound on twice the score so far minus the sum of the charges
read, including all pending sites. Scores in different records
may use different drawings. Keep the four horizontal ray masks
and the two choices of low arm at a vertical interface from
[S82](BILATERAL.md#drawing-lemma-for-two-grouped-arms). Use the
same one- and two-partner openings, and exactly the same even
moves. Each move consumes nonempty prefixes on both arms.
The new center is the last consumed site on one arm. Its partners
on the other arm are the last consumed site and optionally any
earlier site in that prefix. Intermediate residues are drawn
at their actual spacings. All moves use only the specified free
regions. The outgoing promises and scores are those of
[S59](HOOK_PAIRS.md#interfaces-and-drawing-rules).

At a change, discard a record still waiting to make the first
move of the preceding block. This is recognized by an odd first
pending advance. In the other records pass over any pending sites
and reset the distances into the new block to lower bounds
\(3+2k\) on the respective arms, where \(k\) is the number passed
over there. Append a two-step advance for a pair. At a noninitial
unit in a block simply append the indicated gaps to each suffix.
For any advance beyond pending sites, sum all the traversed gaps.

For clarity, in a change move let the new center arm be the left
arm. Reflect the drawing if necessary. Let \(d,e\) be the odd
advances to the center and first partner and \(r'\) the even
advance to the second partner, zero for a single. Use the following
switches from S59 and [S69](SIDE.md#the-new-switch).

* From horizontal, an ordinary switch gives one contact with both
  rays clear or two ending vertical with the left arm low. With
  both incoming rays clear a square gives three for a single,
  ending horizontal with no promise. A double at \(d\ge5\)
  permits the horizontal double. Its partner ray is clear at
  \(r'=2\). With the incoming **right** ray clear, the S69 side
  move gives two, leaving the left ray clear and the right one
  also clear at \(r'=2\).
* From vertical, the old **right** site must be low. For a double
  use the low pivot, ending horizontal with a right ray when
  \(r'=2\). For \(e\ge5\) the tall switch also allows a single
  ending with both rays clear or a double ending vertical with
  the left site low.

In the code the mask is read relative to the old center for a
switch, so its two sides are exchanged before choosing the move.
The new low arm and horizontal ray masks are then stored relative
to the fixed traversal directions. Every claimed same-arm contact
spans at least three steps. Across arms, the opening and closing
arcs each have odd length at least three. No scored edge is
covalent, and the two caps incorporate every unused residue.
Deleting the padding preserves the contacts.

After an opening or any subsequent feed, subtract the charge,
then close under all allowed moves. A move adds twice its score
and decreases both pending lengths. Keep the maximum balance per
key and retain suffixes of length at most **two** after closure.
Thus at most four advances per arm occur during closure. At any
stopping point take a record with balance at least −1 and include
its unused sites in the closing cap. This suffices even if the
last orientation block has not started physically.

[The first checker](check_swing.py) removes balances below −16
and clips positive balances from above to \(2+(v\bmod2)\) if
smaller. Any weaker horizontal promise can use the same drawing.
For the same two cluster flags, omit a successor if it already
supplies every record of a retained state with at least its
balance. The retained state then applies to this input prefix,
and its continuations suffice. These operations only discard or
weaken witnesses. All openings, all legal letter pairs and every
possible switch are tested. Every reachable nonempty prefix has
a record with balance at least −1, proving the assertion for
arbitrary lengths.

| Program | States with root | Edges |
|---|---:|---:|
| [Solver move table](check_swing.py) | 410 | 6,748 |
| [Independent transitions](replay_swing.py) | 310 | 5,090 |

The second program imports only the independent S82 even moves.
It uses the physical left and right masks, explicit weakenings,
recursive closure and clipping to the interval from −12 to 1
by discarding below and truncating above. It uses only 5 as the
odd lower bound after any nonempty skip. It rechecks the entire
final set for closure and the stopping property.

### Optimizing without a supplied selection

The interval search compresses each P stretch to preserve its
parity and all distances up to two, as in [S71](discount.py).
The stored original indices recover the actual lengths. On the
even circle take all initial intervals leaving at least one
residue outside. Each end may skip a residue. Alternatively, take
opposite-parity H sites as the outermost marks, with the option
of taking another H exactly two steps inward on either side or
both. Require inner separation at least three. Recurse after the
last site of each unit and one intervening residue per arm.

At each boundary store one bit for whether its current two-step
cluster already has a singleton. A skip clears the bit. Without
a skip, a pair preserves it and a singleton requires it clear
and sets it. Any switch implies a skip on both arms. This tests
exactly the local condition above, even when the two arms are
allowed to choose their groups independently. Every fixed grouped
matching is included. There are four states per interval and
bounded branching. The score table uses nine successive widths,
and the stored decisions and total time are quadratic. The
drawing optimizer keeps actual sites in the pending suffixes and
uses the best score per key with backpointers.

For even length at least six and H ends, the code can additionally
use the unpadded circle. The two closing arcs still have length
at least three, so the edge joining the original ends is an
extra contact when the circle is opened. None of the arithmetic
below needs this improvement.

## 2. Two lower bounds on the optimum charge

Use \(a,b\) units of X and Y, with \(x,y\) doubles respectively.
The actual selected site counts are \(a+x,b+y\). Assume both colors
occur and let \(r\) be the number of circular runs per color. Write
\(H\) now for the **maximum** nested charge. A pair with double
indicators \(i,j\) pays \(3+i+j+ij\). Consequently the total over
the full X by Y product is
\[
                         W=3ab+xb+ya+xy .
\]

Use the [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle).
Any cyclic order-preserving matching of opposite units in two
opposite readings splits into two nested matchings of the original
circle. To recall the argument, interpolate between the matched
positions by a decreasing circle homeomorphism. Its decreasing lift
minus the identity drops by two per turn, giving two fixed points.
Neither is matched. The two arcs are exchanged, so the pairs starting
on each arc use distinct original units and are nested. The total
charge is therefore at most \(2H\).

### Full reflections and changes

Align the two readings at every one of the \(a+b\) relative shifts.
Keep all opposite columns. In every two adjacent columns XX then
YY, or YY then XX, pair the first column's unit in the first row
with the second column's unit in the other row. Consecutive changes
can share a column, using different rows. All pairs are ordered,
including a possible pair across the seam. Each direction of change
contributes \(r^2\) pairs over the shifts. Each extra pays at least
three, while all opposite columns together pay \(2W\). Hence
\[
                      (a+b)H\ \ge\ W+3r^2.                         \tag{1}
\]

### Using double centers in compressed readings

Assume \(a>b\). Put \(\ell=b-y,\ e=\min(x,b)\), and
\(Q=2a(3b+y)-4b^2+\ell^2\). The following strengthens the one-sided
estimate by counting how often the X units used are themselves
doubles.
\[
          2aH\ \ge\ Q+e^2+\max\{3b+y,\ (e-\ell)_+^2\}.             \tag{2}
\]

Use the [S61](SURPLUS.md) slots and the
[S77 prefix rule](BETWEEN_CENTERS.md#the-matching-inside-one-overlap).
In each reading cancel each Y against the latest uncanceled X,
starting after a minimum partial sum. Each remaining X has its
own plain slot. Each Y ends a marked slot including any X's
since the preceding slot. There are \(a\) slots. A maximal marked
run of length \(v\) contains \(v\) centers X and \(v\) partners Y.
Its first \(i\) slots contain at least \(i\) centers. Indeed no
cancellation can straddle an uncanceled X. Number partners by
their slot rank and centers by their ordinal within the run.

Name the rows V and U, with the longest V run no longer than the
longest U run. Align at each of the \(a\) shifts. In a singly
marked column pair the partner to the opposite plain center. For
a maximal overlap of \(h\) marked columns choose the row whose run
starts there, using V for ties. Use its **first \(h\) centers**
against the \(h\) partners of the other row. These centers are
available by the prefix property. The rule is order preserving.

First count only \(3+j\) on each pair, with \(j\) the Y double
indicator. From all possible partners on both copies, subtract
at most four at each double mark and rebate one where both
partners are singletons. Over all shifts this gives \(Q\).

In **each** row choose \(e\) double centers. Associate them
injectively to marked slots of their own row. A center in a
marked run gets the slot whose rank equals its ordinal. Plain
centers chosen get any still unassigned slots. Compare each
chosen V center with each chosen U center. If the assigned
ranks satisfy \(i\le j\), charge a use of the V center against
the partner of the assigned U slot. For a center in a run align
the two assigned slots. The V run starts later or at a tie, and
the overlap includes its first \(i\) slots. The prefix rule pairs
the center of ordinal \(i\) to precisely that partner. For a plain
center align its actual plain slot against the assigned U slot.
When \(i>j\) exchange the rows. These \(e^2\) uses are distinct
as labeled pairs of a center in one row and a partner in the
other. Each gives a further unit of charge. Moreover at least
\((e-\ell)_+\) chosen centers in each row have an assigned
double partner. Comparing two such centers gives another unit
in either orientation. This proves the second alternative in (2).

For the first alternative use the
[S61 end recoveries](SURPLUS.md#the-extra-pair). We spell out
why the extra \(e^2\) still applies. Wherever a V run of length
\(v\) starts facing the final \(h\) slots of a U run, with
\(1\le h\le v\), reserve the V run and its following plain
slot. These intervals are disjoint. In local columns \(1,\ldots,v+1\)

* use the ordinary first \(h\) V centers against the first \(h\)
  U partners there,
* match V partners \(h,\ldots,v\) to the first \(v-h+1\)
  U centers of columns \(h+1,\ldots,v+1\),
* if U has a mark in column \(v+1\), use it with the plain V
  center in that column.

The second interval starts plain, so there are enough centers.
The first \(v-h\) of them are exactly the ordinary centers for
columns \(h+1,\ldots,v\). Indeed this part consists of plain
slots and whole marked runs followed possibly by a marked prefix.
All ordinary centers therefore remain used, even though some
partners change. No outside overlap is split. This preserves
the \(e^2\) contribution from center uses alone.

Each reservation keeps both partners at column \(h\), restoring
at least three, or four if the V partner there is a double.
The number of reservations is \(\sum_{v,u}\min(v,u)\ge b\)
over the pairs of marked runs, since for each \(v\) the sum
over U is at least \(v\). Every V double partner can be the
one at \(h\) by aligning to a longest U run, restoring at least
\(y\) additional units in total. Summing and splitting the two
copies proves (2).

## 3. Three eighths from surplus isolated sites

The [small-count result](UNIVERSAL.md) covers \(m\le16\).
Take \(m\ge17\), keep all minority H's and choose
\(n=\lceil6m/5\rceil+3\) isolated majority H's. These sites are
nonconsecutive. Put \(g=\lceil(6m+6)/8\rceil\). The degree bound
\(\mathrm{OPT}\le2m+2\) suffices. We will prove \(H>2g-1\).

With just one run per color, match every unit of the smaller
unit count. The contribution from the constant three and the
doubles of that side alone is at least twice its site count,
hence at least \(2m\). Otherwise \(r\ge2\). We may take the
right side of (1) as \(W+12\). By checking the four residues
of \(m\), \(2g-1\le3m/2+2\).

Here is a finite verification over **all** remaining sizes by
quadratic inequalities. Normalize counts by \(m\). Use variables
\(z=1/m\), \(x,y\) for the normalized double counts in minority
and majority order. Set
\[
 N=6/5+(3+k/5)z,\quad k\in\{0,1,2,3,4\},\quad
 a=1-x,\quad b=N-y,\quad t=3+4z .
\]
The five choices include every rounding of \(6m/5\).
Use \(0\le z\le1/17,\ 0\le x\le1/2,\ 0\le y\le N/2\).
Now \(W=3ab+xb+ya+xy\) is also normalized. Test
\[
                    2(W+12z^2)>t(a+b) .                           \tag{3}
\]
Alternatively in either order of the colors require \(a>b,\ b\ge x\)
and set \(R=2a(3b+y)-4b^2+(b-y)^2+x^2-at\). Test
\[
      R+(3b+y)z>0
          \quad\text{or}\quad x-b+y\ge0,\quad R+(x-b+y)^2>0 .     \tag{4}
\]
Equations (3) and (4) are precisely sufficient by (1) and (2).
All inequalities are strict where needed to pass the integer target.

[check_swing_counts.py](check_swing_counts.py) bisects all three
coordinates when a box has not yet passed. After scaling the
coordinates, for a quadratic \(P\) on a box with half width \(h\)
use the minimum of its vertex values minus
\(h^2\sum_i\max(0,[X_i^2]P)\). Indeed multilinear interpolation
preserves mixed terms and replaces a square by its chord, which
exceeds the square by at most \(h^2\). The three square coefficients
are computed by exact central differences. The initial box has
coordinates \(x,y,17z\) from zero to one. It omits the right half
in \(x\) at the first split, retaining the boundary in the left half.
It omits boxes strictly beyond \(2y=N\) by a linear test.
[replay_swing_counts.py](replay_swing_counts.py) independently
takes all tensor Bernstein coefficients on boxes. On each axis
the coefficients of a quadratic are its two endpoint values
and twice the middle value minus half the sum of the endpoints.
The minimum coefficient bounds the polynomial below because the
Bernstein basis is nonnegative and sums to one. Both programs
clear denominators and fail on any unresolved final box.

| Check | Boxes visited for \(k=0,1,2,3,4\) | Unresolved |
|---|---|---:|
| Vertex interpolation | 3,193 / 1,009 / 673 / 489 / 385 | 0 |
| Bernstein coefficients | 2,185 / 641 / 433 / 273 / 201 | 0 |

This proves the first assertion, with no loss for any discarded
majority H or any free end.

## 4. All strings without HH

The [S16 theorem](UNIVERSAL.md) covers \(m\le16\).
The [three-run theorem](THREE_RUNS.md) covers \(r\le3\)
on the original H list. Assume \(m\ge17,\ r\ge4\) for the rest.

### The large sizes

Here we prove \(V\ge693m/1000-1/2\) for the new construction
alone at every positive \(m\) without HH. Select exactly \(m\)
H's of each color, and group. Write \(p=x/m,\ q=1/2-y/m\),
naming colors so \(x\le y\). Thus \(p,q\ge0,\ p+q\le1/2\).
By (1) we have \(H\ge2mF\). By (2) when \(x<y\) we have
\(H\ge2mG\), where
\[
 F=\frac{2-p+2q-2pq}{3-2p+2q},\qquad
 G=\frac34-\frac p4-\frac{pq}{1-p}.
\]
Indeed \(a=m-x,\ b=m-y\ge x\), and for \(G\) we kept just
\(Q+x^2\). The integer \(H\) loses at most one half contact in
taking \(\lfloor H/2\rfloor\).

If \(F<693/1000\), then
\[
               (386-2000q)p < 79-614q .
\]
At \(p=1/2-q\) the difference left minus right is
\(114-772q+2000q^2>0\). Thus \(x<y\), the coefficient of \(p\)
is positive and \(q<79/614<13/100\). It suffices to verify
\(G\ge693/1000\) at \(p=(79-614q)/(386-2000q)\), since \(G\)
is decreasing in \(p\). After multiplying
\((228-1000p)(1-p)-4000pq\) by \((386-2000q)^2\) at this
point we obtain
\[
  2765456-85955088q+1361028000q^2-4912000000q^3 .
\]
This is bounded below by the quadratic with the same constant and
linear terms and quadratic coefficient \(722468000\), using
\(q\le13/100\). The latter quadratic is positive by its negative
discriminant. This proves the large-size estimate. For \(m\ge397\)
it is at least \(69(2m+2)/200\).

### A gain from two facing runs

For the remaining sizes we need a stronger version of (1). Use
the full unit circle \(X^{a_1}Y^{b_1}\cdots X^{a_r}Y^{b_r}\),
where the exponents count units, regardless of type. Put
\[
 \begin{aligned}
 D(s,t)&=\max\{0,3t-\min(s,\lfloor(s+t)/2\rfloor)\},\\
 J(u,v)&=3\min(u,v)+\sum_{s=1}^{v-1}D(s,\min(u,v-s))
                       +\sum_{s=1}^{u-1}D(s,\min(v,u-s)).
 \end{aligned}
\]
Then
\[
     2(a+b)H\ge 2W+
       \sum_{i,j} J\big(\min(a_i,b_{j-1}),\min(b_i,a_j)\big).        \tag{5}
\]

Use the [S33 tiles](JUNCTIONS.md#exact-sum-of-the-improvements) on
the two copies. Cut the alignment at all boundaries between tiles,
each tile consisting of an X run followed by a Y run in the reading
direction. One piece has \(p'\) initial XX columns, \(s\) opposite
columns all of one orientation and \(q'\) final YY columns. One can
retain every unit of the opposite columns and add \(t=\min(p',q')\)
pairs by using extra X's at the beginning and Y's at the end.
Pair in order, choosing either orientation at \(s=0\).

Suppose \(h\) old pairs were both double. The constant three and
the two individual double indicators in the charge together gain
at least \(3t\). The joint indicator now scores at least
\((2h-s-t)_+\), since each side still has at least \(h\) doubles.
Its loss is at most \(\min(s,\lfloor(s+t)/2\rfloor)\). One may
also keep all the old pairs unchanged, proving gain \(D(s,t)\).

For two tiles \(X^{a_i}Y^{b_i}\) and \(X^{a_j}Y^{b_{j-1}}\)
let \(u,v\) be the minima in (5). At coinciding changes
\(t=\min(u,v)\). If the second change is \(s\ge1\) columns
later, then \(t=\min(u,v-s)\) when positive. If earlier,
\(t=\min(v,u-s)\) when positive. All these relative offsets
occur once over the shifts, counting the two pieces separately
if a circular overlap wraps. Summing gives (5).

### Reducing the finite test to counts

At \(17\le m\le396\) retain all minority sites and either
\(n=m\) majority sites for a tie or \(n=m+1\) when there is a
surplus. Keep at least one site per run, possible since \(r\le m\).
The units are contiguous within their own parity runs, so the
unit runs still number \(r\) per color. The original degree
bound is at most \(m+n+1\). For a tie one parity has at most one
H endpoint, and for a surplus we have allowed both endpoints on
the minority parity. Set \(g=\lceil69(m+n+1)/200\rceil\).

For each double count between zero and half the corresponding
site count, orient the units so \(a\ge b\). We need \(H>2g-1\).
First try (1) with \(r=4\) and (2) with only the \(3b+y\)
alternative. In every case left over, (1) suffices at \(r\ge6\).
For \(r=4,5\) still failing (1), use the following tests.

* **One run.** An X run of length \(l\) can match
  \(t=\min(l,b)\) of its units to any \(t\) Y units. The two
  sides can include at least \(u=\min(t,(l-a+x)_+)\) and
  \(v=\min(t,y)\) doubles respectively. This gives charge
  \(3t+u+v+(u+v-t)_+\). The expression is nondecreasing in
  \(l\), so we get a cap on each X run in a counterexample.
  Exchange the colors for the Y cap.
* **Two runs.** Keep all X units and only the two largest Y
  runs, totaling \(b'\). The resulting list has at most two
  runs per color. We can match at least
  \(f=\min(b',\lceil(a+2b')/4\rceil)\) pairs. Indeed for two
  runs write \(M\ge a/2,\ N\ge b'/2\) for the larger lengths.
  Either larger run can face all opposite units. Also one can
  match both large runs against each other and both smaller
  runs against each other, giving
  \(\min(M,N)+\min(a-M,b'-N)\). When \(M\ge N\), if neither
  this nor the first construction gets all \(b'\), their best
  is at least \(\max(M,N+a-M)\ge(a+b'/2)/2\).
  When \(M<N\) use \(\max(N,M+b'-N)\ge(b'+a/2)/2\).
  This proves the claim, with the one-run case immediate.
  Charge at least \(3f+(f-a+x)_++(f-b+y)_+\).
* **Truncated lengths.** Sort each list of run sizes and truncate
  each size to five. A sorted vector \(I\) represents total \(a\)
  with cap \(c\) exactly when its entries lie in
  \([1,\min(5,c)]\) and
  \(\sum I\le a\le\sum I+(c-5)\#\{i:I_i=5\}\).
  Use the analogous \(J'\) for \(b\). When the third largest Y
  entry is below five, all but the two largest sizes are known
  exactly. The two-run test then uses their complement for \(b'\).
* **Order-free tile sum.** Write
  \(f_0(l)=J(l,1)-3,\ h_0(l)=J(l,l)-3-2f_0(l)\), both zero at
  zero by convention. Their values for \(l=1,\ldots,5\) are
  \((0,2,4,5,6)\) and \((0,3,12,25,46)\). For \(u,v\le5\),
  \(J(u,v)\ge3+f_0(u)+f_0(v)+h_0(\min(u,v))\). This follows
  from the 25 substitutions, also checked in the replay.
  The formula for \(J\) is monotone, so truncation is valid.

To sum the last inequality, for \(k=1,\ldots,5\) let \(A_k,B_k\)
count the runs of length at least \(k\). Write \(\Delta\) for
the increment from the preceding integer. A lower bound for the
sum in (5) is
\[
  3r^2+\sum_{k=1}^5\left[
       2A_kB_k\Delta f_0(k)
       +(A_k+B_k-r)_+^2\Delta h_0(k)\right].                        \tag{6}
\]
Indeed each separate minimum reaches \(k\) on \(A_kB_k\)
ordered pairs. For both minima to reach \(k\), the first index
must have \(a_i,b_i\ge k\) and the second \(a_j,b_{j-1}\ge k\).
There are at least \((A_k+B_k-r)_+\) choices of each index.
The first checker evaluates this second term by pairing the
sorted lists in opposite order and taking the minima. The number
of these minima at least \(k\) is exactly the positive part above.
The replay counts each level directly.

Both programs checked **10,526,285** double-count inventories.
There were 375 residual cases including the run count. After the
one-run caps, 40,860 pairs of truncated lists passed the two-run
test and 31,072 the tile test. None remained. This proves the
second assertion.

## 5. Validation

Run from SquareFold with assertions enabled.

~~~sh
python3 check_swing.py
python3 replay_swing.py
python3 check_swing_counts.py
python3 replay_swing_counts.py
python3 audit_swing.py
python3 check_small.py 15
~~~

The last command uses the [exact walk tables](STATUS.md#reproduction).
[The audit](audit_swing.py) compared 2,380 interval optimizations
to nested enumeration at original indices. It checked 87,860 unit
circles against exact maximum charge, including every four-symbol
list through length eight containing both colors. It reconstructed
3,105 walks, checking all 38,780 claimed contacts by original
indices, including 3,661 orientation changes in the plans. Sixty
larger instances deliberately meet the surplus condition. The
combined solver again passed the 65,520 words at lengths four
through fifteen with worst ratio \(1/2\) among positive optima.
These checks supplement the finite proofs. External review and
formal verification have not been done.

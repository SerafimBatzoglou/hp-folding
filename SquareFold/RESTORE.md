# Keeping both H's at a center in the square HP problem

**S87.** On the ordinary four-neighbor square lattice a fold of a
linear word is an injective unit-step walk, with both ends free.
Only H's at adjacent sites and nonconsecutive indices score. Write
\(m\le M\) for the two counts of H's by index parity.

**Theorem.** The deterministic polynomial algorithm [solve.best](solve.py)
achieves
\[
                V\ \ge\ \frac{34297}{100000}\mathrm{OPT}
                          -\frac{37}{20}.
\]
It guarantees **34%** of optimum at \(m\ge284\), and **three eighths**
at \(M\ge\lceil253m/200\rceil+11\), both with no subtraction. HH
is allowed everywhere. These are sufficient conditions. The
unrestricted three-eighths problem remains open.

The improvement in the leading coefficient over [S86](LONG_ENTRY.md)
is small. The new ingredient is a way to keep sites on the center
arm even when HH would disrupt a direct use of two-site units.
A center that cannot be extended can instead allow an extra match
at the end of a run. We prove a quadratic lower bound on the
combined gain for every inventory. The proof uses finite computation.

## 1. A directed drawing with centers of size one or two

Pad the word with four or five P's to obtain an even circle. Use a
nested list of matches as in [S86](LONG_ENTRY.md#1-the-geometry),
read inward, forward on one arm and backward on the other. The
sites of distinct units are disjoint, and the units occur in the
order of the list on each arm. Match X centers against Y partners,
where X and Y are opposite index parities. Either arm can carry
X at each match. Both centers and partners can now be singles or
doubles, with internal advance exactly two in every double.

Let \(d,e\) be advances from the last site on the previous unit
of the same arm into the first site of the new X and Y units,
respectively. The ordinary charges in **thirds** of a contact are

| X size | Y size 1 | Y size 2 |
|---|---:|---:|
| 1 | 4 | 6 |
| 2 | 5 | 8 |

Allow all four at the opening. The allowable transitions are as follows.

* For an unchanged orientation use even advances, each at least
  four into a single and at least two into a double.
* When the roles interchange, use odd advances. Allow any positive
  \(d\), with \(e\ge5\) for a Y single or \(e\ge3\) for a Y double.
* Additionally at a switch allow two singles with \(e\ge3\)
  at reduced charge. Give three thirds for \(d=1\) and two thirds
  for \(d\ge3\). Call this an insertion.

If total charge is \(H\) and there are \(c\) caps of length one,
the algorithm draws the complete chain with score
\[
                              V\ge\lfloor H/3\rfloor-c.              \tag{1}
\]
An insertion that becomes the opening can be charged at its
reduced rate since an ordinary opening suffices there.

### Drawing certificate

Use the [S86 finite induction](LONG_ENTRY.md#finite-proof-of-1)
with the same paths, including the [S85 directed moves](UNIT_SWITCH.md#the-new-moves).
The input alphabet now contains nine unchanged-orientation labels,
eight ordinary switches and two insertions. For even advances use
2 exactly or 4 as a lower bound, and for odd advances use 1 exactly
or the stated lower bound of 3 or 5. At the opening use the first
two sites, one per arm, for one contact with both horizontal rays
free. On either arm with a double one can instead consume its
second site as well for two contacts, with the corresponding
horizontal or vertical opening. Any unconsumed second site has
pending advance 2.

For precision, a record consists of the interface, two pending
lists and the balance (three times the number of contacts so far
minus charge). A state lists alternative records and the side
carrying X. Feed the advances on both arms, subtracting the charge.
At a switch discard records with a leading odd pending advance.
Skip any remaining pending sites by adding their advances to the
incoming advances. With unchanged orientation simply concatenate.
Close under all moves of [unit_options](hook_pairs.py) taking
nonempty prefixes of both lists, adding three times each move's
gain. Either arm may be the local center. Use its last consumed
site, and on the other arm the last consumed site and optionally
one earlier site. Sums using long labels remain valid lower bounds
under any increase by two. In particular a move using an exact
one or two cannot arise from increasing a long label.

Retain at most one pending site per arm between labels. A drawing
with more free rays and no smaller balance witnesses any weaker
horizontal record with the same pending lists. A state witnessing
all records of an earlier state can use that state's continuations.
Every reachable state must have a balance of at least −2 in some
record, giving (1) by integrality and the cap argument of S85.
The actual [optimizer](swing.py) includes all these witnesses.

| Check | States with root | Edges |
|---|---:|---:|
| [Forward induction](check_restore.py) | 280 | 5,305 |
| [Independent table and final closure](replay_restore.py) | 42 | 783 |

The forward proof uses physical arm coordinates, drops balances
below −15 and clips positive balances to at most \(3+(v\bmod 3)\).
The replay reflects to center coordinates, works with the separate
S86 replay table, drops below −11, clips above 2 and verifies the
entire final set for closure. Both proofs include all four openings.

## 2. The two rows

Select \(N\) X's and \(L\) Y's in the original word. The sites may
be consecutive. In a reading, separately on each parity, partition
each cluster of sites two apart into doubles with a singleton first
if the cluster has odd size. Let \(x,y\) be the numbers of doubles,
\(a=N-x,\ b=L-y,\ k=2b-L\), and assume \(a\ge b>0\). Thus there
are \(k\) Y singles. Let \(u\) be the number of backbone edges
between selected sites. We prove
\[
\begin{aligned}
 T &=3(2aL-2b^2+k^2)+k(2a-L)-4a,\\
 6aV &\ge T-6u-3x+\tfrac23\min(x,b)^2 .                           \tag{2}
\end{aligned}
\]

Use two opposite readings of the circle. Group each independently
as above, so even the X centers may differ in the two rows. For now
represent each X unit by its **last** site. These representatives
have mutual distances at least four. Order all tokens in a row by
their last site. A center inside a Y double immediately precedes
that double. Start with \(a>b\).

Use the cancellation slots of [S86](LONG_ENTRY.md#2-grouping-separately-in-each-reading).
Cancel each Y token with the latest uncanceled X, starting after
a minimum of the partial sum with centers positive. Give each
surviving X a plain slot. Between survivors end a marked slot at
each partner, including all X representatives since the preceding
slot. There are \(a\) slots, \(b\) marked. Number a maximal run of
marked slots from one after the preceding plain slot, including
across the linear seam. Each run of length \(v\) contains exactly
\(v\) centers and at least \(i\) in its first \(i\) slots, because
no cancellation straddles a survivor. Associate its \(i\)-th
center with **ordinal** \(i\), even if it lies in an earlier slot.

Align the slots at all \(a\) shifts. A mark opposite a plain slot
is matched with that plain center. In every maximal interval of
double marks, the row whose run starts there supplies its first
centers against the opposite partners, in order. Use a fixed row
for priority at tied starts and try both priorities. Equivalently
the center at the smaller ordinal faces the greater rank, with
the plain rank taken as zero. More precisely, at ranks \(i,j>0\)
with \(i<j\) use center number \(i\) against partner number \(j\).
In a marked run centers are supplied only in an initial overlap.
The prefix property puts every used center in that overlap. The
partner in its physical slot and all earlier partners of that
same run are unused by that row.

These matches are ordered in both readings. As in S86 an X
representative cannot be used together in its row with a Y double
containing it or a partner one step after it. Nor can it be used
three steps before a Y singleton. In each case the two would be
consecutive tokens with X first, hence belong to the same marked
slot. For the three-step assertion a possible intervening partner
would end two steps before the singleton, contrary to grouping.
The spacing of X representatives rules out an intervening center.

### Restoring X sites

For every used X double restore the site two steps before its
representative unless a used Y on that same row ends one step
before the representative. This exception requires a plain center.
Indeed if a marked center is used, the immediately preceding Y,
when one step away, would end an earlier slot in the same marked
run. It is therefore unused. Call an X double on a plain slot
**blocked** if a partner ends one step before its representative,
whether or not that partner is retained. This partner ends a
marked run. Each run can have at most one blocked center just
after it. The term refers only to this possible conflict.

The resulting advances satisfy Section 1. An incoming even advance
to a restored X shortens by two from at least four, and an incoming
odd advance shortens by two from at least three. A center kept as
a single has the original spacing. The outgoing end of X never
changes. The singleton-first condition on Y ensures that incoming
even advances to Y singles are at least four.

### An extra match at a common end

Suppose a double-marked column ends a run on **both** rows.
Write V for the row supplying centers there, U for the other.
The V run is no longer than the U run, with priority deciding
equality. If V has a blocked center just after its run, do the
following.

* The old last match is the final V center against the final U
  partner. Both following slots are plain, hence unused.
* Match **just the last site** of the unused final V partner
  against **just the representative** of the next plain U
  center. This is the reduced-charge insertion in Section 1.

Indeed the V partner ends one step before the following plain
V representative, and the two consecutive V representatives are
at least four steps apart. Thus the advance on V to the inserted
Y is at least three. The U advance to X is at least one. If U
also has a blocked center there, this advance is one and we get
three thirds. Otherwise we get at least two thirds.

No later pair is displaced. On V a plain center is skipped, so
the next possible X representative is at least five steps beyond
the new Y, and a new Y singleton has its ordinary long entry.
On U we used a plain representative. A subsequent X starts at
least two steps later, at least four for a single. A subsequent
Y respects the original X-to-Y conditions because a plain center
cannot immediately precede a partner in token order. All these
insertions can coexist. Each uses its own double-marked column
and a following doubly plain column. No restored center in the
base list has to be shortened because of them.

## 3. Summing the restored contacts

Count in thirds and average the two priorities. In the base list
before restoring doubles, each row starts with \(3L+k\) partner
charge at every shift. The \(b^2\) double marks cost at most six
each and the \(k^2\) pairs of singles rebate two each. This gives
\(T+4a\) over the shifts before end costs. Any restoration adds
at least one third (two when the Y is a double).

To count restorations, tag each X double in a marked run by
its ordinal. Give each unblocked plain X double an arbitrary still
free marked rank in that row until either all have tags or all
ranks have tags. A rank includes the identity of its run, so tags
are injective. A tagged plain double actually faces every opposite
partner in some shift, with no obstruction, so it can be credited
for any subset of the comparisons valid at its tag. Separately
flag each run followed by a blocked center. A run can have both
tags and a flag. With \(B\) blocked centers in a row there are
\(\min(x-B,b)+B\ge\min(x,b)\) tags and flags together.

Consider one run from each row. Name the shorter run V, of
length \(v\), and the other U, of length \(v+d\), \(d\ge0\).
Let their tag counts be \(r,s\) and their flag indicators \(p,q\)
respectively. Over all shifts credit the following contributions
to this pair of runs.

1. Each V tag at rank \(i\) faces every U partner of rank \(j>i\)
   and at equality receives half credit by priority averaging.
   The least total occurs on the last \(r\) ranks, giving
   \(dr+r^2/2\). The reverse comparison gives
   \((s-d)_+^2/2\). This counts specific uses of a center against
   a partner. For an unblocked plain center align its own actual
   slot with that partner instead of aligning the tag.
2. When \(p=1\) align the plain V center after its run with each
   U partner of rank \(j>v\). The preceding column has V rank
   \(v\) and U rank \(j-1\). If V supplied the center there, its
   last Y was unused and this plain double is restored. This
   happens always for \(j>v+1\), and for half the priorities at
   \(j=v+1\). The contribution is at least \(p(d-1/2)_+\).
3. Align the two run ends. The insertion contributes at least
   \[
        I=\begin{cases}
           3 & p=q=1,\\
           p+q & d=0,\ pq=0,\\
           2p & d>0,\ pq=0 .
          \end{cases}
   \]
   At equal lengths and just one flag the supplying row has the
   flag in half the priorities.

The first two counts use disjoint classes of centers. The tag
count for any fixed center is against distinct partners, even
when a tagged rank coincides with a run end carrying a flag.
The third count is an extra pair in a column unused by the
first two. The three contributions therefore add without assigning
any restoration twice.

Their sum is at least \(2(r+p)(s+q)/3\). To check this at \(d=0\),
the case of no flags follows from \(r^2+s^2\ge2rs\). With one
flag take \(p=1\) by symmetry. Completing the square in \(r\)
leaves \(5s^2/18-2s/3+1>0\). With two flags the difference
is bounded below by \((r+s)^2/12-2(r+s)/3+7/3>0\).

For \(d\ge1\) put \(w=(s-d)_+\) and use \(s\le w+d\). After
subtracting the target, the coefficient of \(d\) in the resulting
lower bound is \((r+p)/3\), so set \(d=1\). Completing the square
in \(w\) yields
\[
 \tfrac12(w-2(r+p)/3)^2+
 \tfrac12r^2-\tfrac29(r+p)^2+
 (r+p)(1-2q)/3+p(3/2+q).
\]
For \(p=1\) the expression outside the square is at least
\((5r^2-14r+35)/18\) when \(r\ge1\), and is positive also at
\(r=0\). For \(p=0\) it is at least \(5r^2/18-r/3\).
At the sole problematic integer \(r=1\) the square contributes
at least \(1/18\) since \(w\) is an integer.

Summing over every pair of runs now gives at least
\(2\min(x,b)^2/3\) thirds gained. For \(a=b\) one can instead
use all \(a\) shifts of X centers from the first row against
Y units from the second. Before restorations \(a(3L+k)\)
exceeds or equals \(T+4a\) by \(2k(a-k)\). All doubles can be
restored before splitting, yielding at least \(xb\) extra thirds.

## 4. Splitting and paying the ends

After the restorations and insertions represent every used unit
by its **first** site in its actual arm order. The units of either
reading are disjoint and ordered. As in [S86](LONG_ENTRY.md#why-different-partitions-split-correctly),
interpolate the correspondence by a decreasing homeomorphism of
the physical circle. Its two fixed points split each alignment
into two nested lists, possibly empty. Equivalently, follow the
forward distance from the left representative to the right one.
Subtract each successive sum of inward advances of the two
representatives. Over a lap it decreases by two circle lengths
and can never be zero modulo the length, since paired sites have
opposite parities. Cut on crossing a multiple of the length. If
both crossings occur in one step, keep a single list.

Only the last match of a list can overlap on expansion. For
separation \(D\) of the last two first sites and total extension
\(t\), drop that pair if \(D\le t\). With one double this means
\(D=1\), with two doubles \(D=1,3\). There are respectively two
or three backbone adjacencies in this unit pair, so three thirds
per adjacency cover the entire lost charge. The remaining inner
distance, when present, is at least five because the two advances
to the dropped sites sum to at least four. Deduct three thirds
for each remaining unit cap. Each uses an adjacency of its matched
pair. The padding precludes charging a single edge twice in a list.

For each priority and supplying direction, any base center and
partner appear together at most once over the shifts, by the
ordinal rule or the actual plain slot. Both groupings are fixed
in each row, with possible shortening but no reassignment of
sites. Hence all base end costs together are at most \(6u\) thirds.

An insertion can lose at most three thirds. Write \(z_0\) for the
blocked V representative after that run. Its inserted Y is one
step before \(z_0\) on V. If adjacent to the inserted U center,
that U representative must be \(z_0\) or two steps before \(z_0\)
in V order. The first case is impossible. On U the same Y would
be one step **after** a plain center, forcing its cancellation.
In the second case the Y is immediately before the U center.
It must end its U unit, since a double containing that center
would cancel it. The U center belongs to a double because it has
the selected X at \(z_0\) two steps earlier in the U reading.
Thus **both** runs are flagged. Each such loss identifies the
same middle Y in both rows, hence a unique pair of run ends and
a unique shift. Each row has at most \(x\) flags. Even when
the supplying direction varies with the shift, these losses cost
at most \(3x\) thirds per priority.

Finally rounding in (1) costs at most two thirds on each of
\(2a\) lists per priority. Average over priorities and take the
best list. This proves (2). In particular, a sufficient test for
three eighths with no parity surplus is that the right side of (2)
strictly exceed \(6a(\lceil3U/8\rceil-1)\) for any upper bound
\(U\) on the original optimum.

## 5. Arithmetic for the theorem

Use [S16](UNIVERSAL.md) for \(m\le16\). In the ordinary comparison
keep \(m\) sites of the smaller parity and \(n=m+[M>m]\) of
the other. The degree upper bound \(U=m+n+1\) remains valid for
the original optimum. For the surplus assertion use instead
\(n=\lceil253m/200\rceil+11\) selected majority sites and the
upper bound \(2m+2\). Choose the names giving \(a\ge b\), using
the smaller site count for X at equality.

In addition to (2), use the [S85](UNIT_SWITCH.md#1-two-inequalities)
and [S86](LONG_ENTRY.md#3-from-the-counts-to-the-ratios) bounds.
Here \(u\le u_0=\min(L+2x,N+2y)\) since after thinning to spaced
centers each opposite site has at most one adjacent center and
each omitted center has at most two neighbors. The comparisons are
\[
\begin{aligned}
2(a+b)V &\ge NL+2ab-(a+b)-2u_0,                                   \tag{3}\\
2aV &\ge 2aL-2b^2+k^2-2L,\\
6aV &\ge T-6L .
\end{aligned}
\]
Equation (3) is symmetric and does not require \(a\ge b\).

For \(17\le m<128\), use all integral double counts up to half
the selected site counts, rounded down. Take the greatest of
the rounded-up bounds with \(u=u_0\). Check the stated additive
comparison against \(U\), or \(4V\ge3(m+1)\) for surplus. Also
check \(50V\ge17U\) for ordinary sizes \(284\le m\le310\).
Two separate calculations check 1,564,615 ordinary inventories
and 248,350 surplus inventories each.

### Elimination of the center count

Let \(m\ge128\). Normalize all counts by \(m\), put \(z=1/m\),
\(k=2b-L\) and write \(R\) for the comparison score divided by
\(m\). In the ordinary case use
\[
 N=1+iz,\quad L=1+jz,\quad
 R=34297(N+L+z)/100000-37z/20,\quad h=1/12
\]
with \((i,j)=(0,0),(1,0),(0,1)\).
In the surplus case name the majority X, set \(L=1,\ h=3/20\),
and use
\[
  253/200+11z\le N\le253/200+12z,\qquad R=3/4+z/2 .
\]
It suffices to beat this last comparison strictly, since any
integer below \(3(m+1)/4\) is at most \(3m/4+1/2\).

Suppose first \(a\ge b\). Replace the normalized squared term
\(\min(x,b)^2\) in (2) by its lower bound \(2hx-h^2\).
Indeed \(x^2\) dominates this tangent, and \(x\le N/2,\ b\ge1/2\)
give \(2hx-h^2\le hN<1/4\le b^2\). Use \(u\le L+2x\) in both
comparisons. Then (3) and (2), after normalization, beat the target
if respectively \(P-Da>0\) or \(Ea-F>0\), where
\[
\begin{aligned}
 P &= NL-(2L+4N)z-(2R+z)(L+k)/2,\\
 D &= 2R-3z-L-k,\\
 w &= 5z-4h/9,\\
 E &= 2L+2k/3-4z/3-2R+w,\\
 F &= (L+k)^2/2-k^2+kL/3+2Lz+wN+2h^2/9 .
\end{aligned}
\]
For surplus we may substitute the lower endpoint for \(N\) here,
keeping \(a\) fixed. This decreases \(P\) and increases \(F\),
since \(L>4z\) and \(w<0\) in that case.

On \(0\le k\le129/128,\ 0\le z\le1/128\), both certificates
verify the three strict inequalities
\[
                    E>0,\quad 2P-D(L+k)>0,\quad PE-DF>0 .          \tag{4}
\]
If \(D\le0\), the first comparison is positive already at
\(a=b\) and nondecreasing. If \(D>0\), use the positive linear
combination \(E(P-Da)+D(Ea-F)=PE-DF\).

In the surplus case when \(a<b\) only (3) is needed. For
\(D\ge0\) use \(P-Da\ge P-Db>0\). For \(D<0\) use \(a\ge N/2\)
with actual \(N\). At \(a=N/2\) the coefficient of \(b\) in
\(P-Da\) is \(N-3/2-2z<0\), so set \(b=1\). The resulting
condition \((5/4-3z)N>3/2+4z\) holds even at \(N=253/200\),
\(z=1/128\).

[First arithmetic proof](check_restore_counts.py) uses the tensor
cubic Bernstein transform described in [S86](LONG_ENTRY.md#3-from-the-counts-to-the-ratios).
It recursively divides rectangles until every Bernstein coefficient
of each polynomial in (4) is positive. The four searches visit
85, 189, 57 and 41 rectangles. [Independent arithmetic replay](replay_restore_counts.py)
works in \(b,z\), forms the two affine differences \(f,g\) directly
from the original tag bound with the tangent substitution, and
checks \(f(b)>0,\ g'>0,\ f(b)g'-g(b)f'>0\). These polynomials
have total degree at most three. Half of each pure second derivative
is affine and hence bounded above by its maximum at the corners
of the whole domain. Subtract the positive parts of those bounds
times the corresponding squared half-widths from the smallest
vertex value on each subrectangle. This bounds the polynomial
below by linear interpolation in one variable at a time. The
replay visits 185, 605, 161 and 97 rectangles. Both checks use
exact integers.

Finally for \(m\ge311\), \(U\ge623\), so the additive comparison
gives \(34297/100000-37/(20U)>17/50\). Together with the finite
cases this proves the theorem.

## 6. Construction and audit

[restore_centers.py](restore_centers.py) builds both rows by stack
cancellation. Starting at a minimum is enough for cancellation.
To compute ranks, rotate again to a surviving center, so a marked
run cannot be split at the seam. The regression word
`HHHHHHHPHPH` needs this distinction. Try all shifts and
both priorities, doing the restorations, insertions, split and
cap deductions directly. Keep the largest net charge and draw
that list using [swing.schedule](swing.py). The algorithm can
fall back to the symmetric cuts of S85 and the two directed
optimizers of S85 and S86. These optimizers cover the corresponding
plans on any selection. This takes quadratic time and space in
the H count plus linear input and output time. The combined solver
keeps all earlier algorithms and their guarantees.

[The audit](audit_restore.py) rebuilds ranks by literal cyclic
deletion, verifies distinct center and partner assignments and
checks the aggregate restoration and end-loss inequalities. It
checks cyclic orders and minimum advances on the split lists,
then draws selected plans and independently examines the walk and
the claimed contacts. It covers all inputs through length 11,
structured repeated words, dense random inputs, long P runs and
48 larger tests including the size thresholds.

| Check | Count |
|---|---:|
| Instances with both parities | 4,435 |
| Unequal-count alignments across priorities | 20,414 |
| Restored centers in those alignments | 78,680 |
| Insertions in those alignments | 4,819 |
| Drawings with physical edge checks | 8,753 |
| Noncovalent claims checked | 44,596 |

The combined solver passed all 65,520 words of lengths 4 through
15 against the exact tables, with worst positive-optimum ratio
1/2 in that finite test. External review and formal verification
of the new result remain pending.

Run from this directory with

```sh
python3 check_restore.py
python3 replay_restore.py
python3 check_restore_counts.py
python3 replay_restore_counts.py
python3 audit_restore.py
```

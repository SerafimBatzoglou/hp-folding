# Direction-dependent matching for pairs on one parity

**S119 theorem.** Consider a finite linear HP word on the ordinary
four-neighbor square lattice with both ends free. Select any H sites
with no two consecutive. Name the two index parities X and Y. A
cluster is a maximal chain of selected sites two index steps apart.
Suppose

* every X cluster has size one or two, and
* every Y cluster has even size.

Write \(z\) for the smaller selected count. For \(z\ge3\) the
polynomial algorithm [cluster_pairs.py](cluster_pairs.py) gives an
injective unit-step walk of the whole word with at least
\[
                         \left\lceil 3(z+1)/4\right\rceil
\]
nonconsecutive adjacent H pairs. It can maximize \(z\) over selections.

In particular [solve.best](solve.py) gives **three eighths of optimum
with no additive loss** if the word has no HH and the two cluster
conditions hold on the full list, in either orientation. There is
no bound on the number or lengths of runs of one parity, no extra
lower bound on gaps of odd length and no condition on how X pairs
are separated beyond maximal cluster size two. For example, X gaps
can alternate two and four indefinitely while Y clusters can mix
sizes two, four and much larger even numbers.

More generally let \(m\) be the smaller original parity count. Every
contact uses one H of each parity, with at most two contact slots per
H plus one per H end. Hence \(\mathrm{OPT}\le2m+2\), so a selection
with \(z=m\) suffices even in the presence of HH. One can also compare
the ceiling above directly against three eighths of the actual
degree bound. The small cases \(m\le25\) are covered by
[S110](PREFIX_SHARDS.md). The general problem remains open.

The matching argument below is analytic. The drawing lemma uses
two finite verifications. The key difference from [S63](SHARPEN.md)
is that a Y run **can have different numbers of tokens in the two
readings**. This lets us protect the last pair without protecting
the first one at the same time.

## 1. Selecting and labeling

Given X, process prefixes in increasing order, storing the largest
Y count for each attainable X count. At the last position skip it
or end with a selected unit. An X unit has one or two sites, a Y
unit has two. Two sites of a unit are H's at distance two. For
a unit starting at \(j\), use the prefix through \(j-3\) for X
and through \(j-2\) for Y, with an empty prefix before zero.
Consecutive X units therefore cannot join at distance two. The
partition into X clusters and successive pairs within Y clusters
shows that every legal selection is considered. Conversely every
transition preserves the conditions. Backtrack a maximum \(z\).

Take the first \(x=z\) selected X's and the first \(y=z+(z\bmod 2)\)
selected Y's. The latter truncation is between pairs. All omitted
sites are still drawn. Pad by four P's at even length and five at
odd length so the resulting circle is even. No two-step cluster
crosses the padding.

A run is a maximal interval of the cyclic list of retained H's
having one parity. A Y run can have many clusters. In each of the
two directions give a Y run the following prices.

1. In a cluster of size at least four give every successive pair
   one heavy token S worth four half contacts.
2. Give the **last cluster** of the run one S if its size is two.
   Also give an initial size-two cluster one S if it is the only
   size-two cluster of the run. Count a cluster satisfying both
   rules only once.
3. In every remaining size-two cluster give each site a light
   token L worth three half contacts.

Thus a Y run with cluster sizes \(2,2,4\) has two S and four L
in this direction, but three S and two L in reverse. The S in
step 2 at an initial cluster is useful for strict rounding in
Section 2. It is the only occasion when we need the extra
double move in Section 4.

Use the same underlying positions in both directions. In a run
having \(s\) heavy and \(\ell\) light tokens, place the \(s+\ell\)
labels on distinct positions in the run, leaving the other \(s\)
unavailable. Any order suffices. We use S then L then blanks in
forward position order for each array. Every X is a single center
in both arrays.

Match positions in order
\(i_1,\ldots,i_f,j_f,\ldots,j_1\) around the circle from some cut.
Use forward labels at the \(i\)'s, backward labels at the \(j\)'s.
Match only X to a token, earning its price. Let \(H\) denote the
maximum total price. A cyclic interval recurrence drops the first
or last position, or joins the two ends at their prescribed price
and continues inside. Take the best full-length interval. This
optimizes over both cuts and recovers the pairs in inward order.

## 2. The two readings may have different lengths after compression

We prove \(2H\ge3(x+1)\). Use subscripts \(V,U\) for the two
readings, in either order. Put
\[
              B_i=y-s_i,\qquad \ell_i=y-2s_i .
\]
Here \(s_i,\ell_i\) are totals over all Y runs in reading \(i\).
Each run contributes at least one S, since it either has a large
cluster or ends in a size-two cluster.

First suppose \(B_i<x\) for both readings. Apply the slot construction
of [S61](SURPLUS.md#the-two-readings) to each reading separately.
Mark X as an opening parenthesis and either partner type as a
closing parenthesis, ignoring blanks. Cut at a minimum of the
partial sum and cancel by a stack. Each leftover X is a plain slot.
Inside each intervening balanced word end a marked slot at each
partner, including the X's since the previous boundary. Both rows
have exactly **\(x\) slots**, even though their numbers of marks
may differ. Each marked run has one X per mark on average and at
least that many in every prefix.

Let \(v_a,u_b\) be the marked run lengths, naming V so that
\(\max v_a\le\max u_b\). Then with \(C=\sum_{a,b}\min(v_a,u_b)\),
\[
 \begin{split}
 2xH &\ge x\sum_{i=V,U}(4B_i-\ell_i)-4B_VB_U+\ell_V\ell_U
                      +3C+s_V,                                      \tag{1}\\
 C&\ge B_V .
 \end{split}
\]
The second inequality follows by taking just a longest U run in
each V summand. Here are details verifying (1) for unequal rows.

* Align the two rows in all \(x\) cyclic shifts. Pair a lone mark
  to the plain X across from it. On each maximal overlap of marked
  runs, use X's from the row whose marked run starts at the overlap
  against the other row's partners, breaking ties arbitrarily.
  The prefix property supplies the X's.
* Use the following [S61 recovery](SURPLUS.md#the-extra-pair)
  in preference to those rules. At the start of a V run of length
  \(t\), if U has exactly \(h\) marks left through its next run end
  with \(1\le h\le t\), reserve this V run and its next plain slot.
  In columns \(1,\ldots,h\) pair the first \(h\) V centers to the U
  partners. Match the V partners in columns \(h,\ldots,t\) to the
  first \(t-h+1\) U centers in columns \(h+1,\ldots,t+1\). There
  are enough since that interval starts plain. If U is marked at
  \(t+1\), use the final V plain center for it. Centers precede the
  partner in their slot, so the two uses of a column respect order.
  Reserved intervals are disjoint and do not cut an overlap.
  Both partners survive in column \(h\). Each pair of runs yields
  \(\min(v_a,u_b)\) recoveries over the shifts.
* Start from both rows' full prices. Deduct four per double mark,
  rebating one for two L's. These events number \(B_VB_U\) and
  \(\ell_V\ell_U\), respectively, over the shifts. At every
  recovery restore three, and restore a fourth whenever the V
  partner recovered is S. Each S at rank \(h\) in V can be so
  recovered by aligning its run start with the last \(h\) marks
  of a fixed longest U run. These are distinct shift-column events.
  This proves the claimed total for the cyclic two-copy matchings.
* For each shift interpolate the matched positions to a decreasing
  circle homeomorphism from forward to backward positions, as in
  [S33](JUNCTIONS.md#from-two-readings-to-one-circle). Its two fixed
  points cannot be matched because X and Y occupy disjoint physical
  positions. The map exchanges the two open arcs. Keep the pairs
  **whose forward positions** are in one arc, starting the inward
  order at the beginning of that arc. These are distinct nested
  pairs with forward labels on the first arm and backward labels on
  the second. The other arc works in precisely the same orientation
  by starting at the other cut. Thus each shift is worth at most
  \(2H\). No reversal of a token price is needed.

Expanding the first three terms of (1) gives
\[
                 6xy-3y^2+2(y-x)(s_V+s_U).
\]
The last two terms are at least \(3B_V+s_V=2y+\ell_V\).
For \(y=x+1\) we have \(s_i\ge2\) in the case under discussion.
Consequently \(2xH>3x^2+2x\). For \(y=x\) the same strict
inequality holds when \(\ell_V>0\). In either case integrality
gives \(2H\ge3x+3\).

If \(y=x\) and \(\ell_V=0\), every run has either no size-two
cluster or a unique one at one of its ends. The rule in Section 1
then gives only S in **both** directions, on identical positions.
By the strict [S63 cardinality bound](SHARPEN.md) with \(B=x/2\ge2\),
\[
                    2H=8F>8\left(B-\frac{B(B-1)}{2x}\right)=3x+2.
\]
Finally, \(B_i\ge x\) requires \(y=x+1\) and \(s_i=1\).
There is a single Y run, entirely of size-two clusters. Match
its \(x\) tokens to the \(x\) X's across the junction. This
finishes the proof in all cases.

## 3. Turning the prices into groups of actual sites

An orientation block is a maximal part of the inward sequence with
X on the same arm. A Y run used by the matching is read in just
one direction within one block. Indeed the adjacent matched sites
across either cut are of opposite colors, and within an arm every
change of orientation passes through X. Thus the chosen Y sites can
be reassigned anywhere within their run without changing the nested
order.

For a run read in the direction used, let \(q\) be its number of
matches. Take the first \(\min(q,s)\) heavy pairs, then supply
\(t=\max(0,q-s)\) further matches from the light clusters, two
at a time followed by one if necessary. Merge the choices in
physical reading order. Use the assigned X's in their original
inward order.

| Group | X sites | Y sites | Charge in half contacts |
|---|---:|---:|---:|
| A | 1 | one heavy pair | 4 |
| B | 1 | a light pair used once | 3 |
| C | 2 | a light pair used twice | 6 |

This earns \(3q+\min(q,s)\), at least the matched price. In
particular B can use both physical Y sites for its one center.
Write \(P\) for the total charge.

Here is the precise language used in the drawing check.

* On X the successive advances within an orientation block are
  two or even and at least four. Two advances of two cannot occur
  consecutively, including the internal X advance of C. Taking a
  subsequence cannot create a new two-step gap.
* Each Y pair has internal advance two. An ordinary entry gap is
  labeled 2 for two, 4 for any even gap at least four within a
  run, and 6 when passing to a different Y run. Label 6 promises
  an intervening X with both distances odd and at least three,
  since there are no consecutive selected sites.
* Entry 2 occurs only between A's. After A entered on 4 the next
  ordinary entry is 2 or 6. Indeed the A is either at the end of
  the run or starts a large cluster. In the latter case it has a
  second heavy pair, taken before any later group in that run if
  the run continues.
* After A entered on 6 the next group cannot be B entered on 4.
  If that A starts a large cluster, the preceding argument applies.
  A reserved last cluster ends the run. A reserved initial size-two
  cluster distinct from the last is the unique size-two cluster,
  so there are no B's there.
* At an orientation change both arms advance odd distances at
  least three. **After C the advance to the new X is at least
  five.** The old Y pair is light and hence cannot end the Y run.
  There is another Y before any X in that direction. This remains
  true even if the matching omitted that Y.

There are no further restrictions on how the X and Y gaps line up.

## 4. Drawing lemma

**Claim.** Every nonempty sequence in Section 3 can be drawn for
at least \(\lceil P/2\rceil\) contacts. In particular there is no
loss at an odd price.

We use the [S83 contact interfaces](SWING.md#1-the-drawing-theorem)
and the [S84 openings](REPACK.md#verification-of-the-drawing-lemma).
The drawings grow from a contact edge toward unused space. For a
horizontal edge the two bits record whether the two outgoing outer
rays are clear. For a vertical edge record which arm is low. All
already placed sites lie at or below the higher level, with the
two outer rays on the low side clear in the vertical case. The
ordinary moves are exactly those in S83. Each consumes nonempty
prefixes on both sides. The last consumed site on one side touches
the last consumed on the other, with the option of an earlier
partner in that prefix. The pending sites that a move passes over
are drawn at their actual spacings.

There is one additional source of contacts, the [S114 horizontal
rise](SPACED_GAP.md) with X advance \(d\ge4\), Y advance \(e\)
including a label 6 and both advances even. Orient X to the left.
There is an H at an odd step \(u\) of the Y path, with \(u,e-u\ge3\).
To see the precise rule even at \(d=4\), use these waypoints,
filling in all unit steps. Put \(t=(d-4)/2,\ a=(u-1)/2,\ b=(e-u-3)/2\).
\[
\begin{aligned}
 X:\ & (0,0),(0,1),(-t,1),(-t,2),(0,2),(0,4),\\
 Y:\ & (1,0),(1+a,0),(1+a,1),(1,1),(1,2),
                   (1+b,2),(1+b,3),(1,3),(1,4).
\end{aligned}
\]
When the Y ray is free this gives one extra contact at step \(u\)
against the old Y, ending with both rays clear. To avoid using the
old ray, replace \(u\) by \(e-u\) in the Y path, reverse the path
and reflect the height by \(j\mapsto4-j\). Now step \(u\) touches
the new Y. Only the X ray is promised. In either case the new
rung and the extra contact earn two. For a second Y partner two
steps farther use the latter path and append \((1,5),(0,5)\).
Both Y partners touch the new X at \((0,4)\), giving three
contacts in total and the vertical interface with X low. All
detours on a given arm use separate pairs of rows and the two
paths lie in disjoint half planes. The extra edge has index
distance at least three in its gap and uses a fresh interior site.

Here is the finite induction, including the tests needed to
reproduce it. A record stores the interface, two lists of pending
advances and a lower bound on twice the number of contacts so far
less the charge fed. A state contains a set of possible records,
the last group type (including the entry label for A), and whether
the most recent X advance was two. Different records can describe
different drawings.

1. Append a group and debit its charge. For an opening take the
   first site on each arm for one contact and both rays. Or use a
   first site against both sites on the other arm for two contacts,
   ending vertically with the singleton low or horizontally with
   only the double's ray guaranteed if its internal gap was two,
   neither ray otherwise. Keep the unused suffix on each side.
2. At a change discard any record that has yet to consume a site
   in the preceding block, detectable by an odd initial pending
   advance. Pass over remaining pending sites. Use the odd lower
   bound from Section 3 plus two per pending site on the respective
   arm. Exchange the roles of the arms. At any ordinary append
   concatenate the advances. No hook is promised across changes.
3. Try all allowed moves on nonempty prefixes, including stopping
   immediately. Sum advances through each chosen site. Label 2
   is exact. Labels 4 and 6 are lower bounds, and only the latter
   carries an intervening H. All ordinary threshold tests of S83
   remain valid for the actual spacings. Keep suffixes of length
   at most two per arm at the end of a group. Since a feed adds
   at most two sites per arm, four levels of moves suffice.
4. Within identical pending lists a horizontal mask with more
   rays can simulate any weaker one. Retain the higher balance
   at identical records. The forward check drops balances below
   \(-16\) and caps the rest at \(2+(v\bmod 2)\) for balance \(v\).
   Both changes only weaken the assertion. A state covers another
   if the last-group and short-gap information agrees and every
   record in the latter can be simulated with at least its balance.
   Coverage passes to successors by using the same moves, since
   extra rays can always be ignored.
5. Start at the empty sequence. After each legal addition verify
   that **some balance is nonnegative**. If the successor covers a
   state already retained, use that state as its lower bound.
   Otherwise retain the successor for exploration. This inductive
   set covers every finite length, including prefixes that stop
   at a change or with pending sites.

[check_cluster_pairs.py](check_cluster_pairs.py) uses X-relative
coordinates. It reaches **605 states including the root and 9,207
edges**. [replay_cluster_pairs.py](replay_cluster_pairs.py) uses
the independent S83 rule table, keeps the physical arms fixed and
uses recursive prefix enumeration. It records all weaker masks,
caps balances at one, drops them below \(-12\) and uses only five
as the odd lower bound when skipping any positive number of sites.
Its hook marker 8 denotes the same gap of at least six. The ordinary
move tests never distinguish six from eight. It explores 15,508
edges, then verifies all **10,764 edges of a 691-state closed set**
including the root. Neither check uses a bound on word length.

The production algorithm [swing.schedule](swing.py) uses the
actual unrounded lengths with [spaced_gap.moves](spaced_gap.py)
in its short mode. It keeps the best attainable score at identical
interfaces and physical pending positions. At a hook it may take
any H at the required odd offset, including the guaranteed one.
All moves used in the induction are available. The final U cap
draws all remaining residues, including any pending suffixes. Both
caps span odd distances of at least three by the opposite colors
and nonconsecutiveness. Removing the padding gives the desired
linear walk, keeping all certified contacts. The construction is
polynomial since each record has a constant number of indices
and the interval and selection tables are quadratic.

Combining the charge, matching and drawing bounds gives
\[
             V\ge\lceil P/2\rceil\ge\lceil H/2\rceil
                         \ge\left\lceil3(z+1)/4\right\rceil .
\]
The main solver compares actual scores. Its early rail return
already suffices by [S110](PREFIX_SHARDS.md), and a skipped
candidate with \(P\le2V\) cannot be needed for this bound.

## 5. Reproduction

Run from the SquareFold directory with assertions enabled.

~~~sh
python3 check_cluster_pairs.py
python3 replay_cluster_pairs.py
python3 audit_cluster_pairs.py
python3 check_spaced_gap.py
python3 replay_spaced_gap.py
python3 audit_spaced_gap.py
python3 check_repack.py
python3 replay_repack.py
~~~

The [audit](audit_cluster_pairs.py) compares selection to exhaustive
subsets for both choices of X on every binary word through length
11, totaling 8,190 selection optima. It checks 13,609 combinations
of run shape and matched quota, including every sequence of up to
six clusters of sizes 2, 4 and 6. A separate fixed-cut calculation
optimizing two disjoint linear subsequences agrees on 4,058 matching
optima. Cancellation by repeated removal of adjacent center-partner
pairs gives 2,499 direct checks of (1). Literal unit steps, distinct
vertices and scores by pairwise Manhattan distance pass for 4,490
drawings, including 243 with unequal heavy counts. Six additional
calls exercise the main solver. The S114 and S84 checks also pass.
These finite samples test the implementation. The two closures in
Section 4 and the inequalities in Section 2 prove the size-independent
guarantee.

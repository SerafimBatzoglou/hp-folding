# Unused centers at the ends of matched runs

**S122 theorem.** The three-eighths result of
[S121](MIXED_PARTNERS.md) holds after removing the entire
distance-five condition on light sites.

On the ordinary four-neighbor square lattice, take any finite
linear HP string. Select H sites with no two consecutive on the
chain. Call the index parities X and Y, in either order. A cluster
is a maximal list of selected sites at index spacing two, using
linear distances. Impose the following conditions.

1. X clusters have size at most two. Y clusters have size at least two.
2. Read the Y clusters cyclically. Whenever two successive size-two
   clusters have fewer than four **other Y sites** between them,
   mark both as light. Count the return interval to a sole size-two
   cluster too. All other Y sites are heavy.
3. Read the circular list of all selected sites. Each maximal stretch
   of heavy Y sites has even length. X sites and light Y sites both
   interrupt a stretch.

Let \(z\) be the smaller selected count. For \(z\ge3\),
[spare_partners.py](spare_partners.py) constructs an injective
unit-step walk of the whole string, with both ends free, scoring
at least
\[
                          \left\lceil 3(z+1)/4\right\rceil
\]
nonconsecutive adjacent H pairs. The selector maximizes \(z\) in
polynomial time. The new matching proof is analytic. It uses
the computer-assisted drawing theorems S121 and S84.

Write \(m\) for the smaller original parity count. Each contact
uses one H from each parity. There are at most two contact slots
per internal H and three per H end, so \(\mathrm{OPT}\le 2m+2\).
In particular [solve.best](solve.py) gives **three eighths of optimum
with no additive loss** if the entire H list qualifies. Even with HH
it suffices to attain \(z=m\). For \(m<3\) use [S110](PREFIX_SHARDS.md).
One can also compare the displayed score with the degree bound
from the actual ends.

This includes every full list allowed by [S119](CLUSTER_PAIRS.md).
It also allows odd Y clusters together with adjacent size-two clusters
and short gaps of three to X. For example repeat the following
alternation arbitrarily often, using gaps four within each run
between clusters, and three between runs.

| Parity | Cluster sizes in a run |
|---|---|
| X | 2, 1, 2, 2, 1, 2 |
| Y | 2, 3, 3, 2 |

There are ten sites on each side per repetition. In the circular
Y list the twos at run boundaries are consecutive and therefore light.
Their neighbors on X are allowed at distance three. This example
fails the full-list tests of S119, S120 and S121. Keep
[S120](DENSE_PARTNERS.md) for its odd stretches and separated
X triples. The general three-eighths problem remains open.

## 1. A property of the S61 matching

Use a circular word of \(A\) centers X and \(B\) partner tokens,
where \(A>B>0\). The partner types can be arbitrary. Take the two
readings in opposite directions, one as row V and one as row U.
Compress each to \(A\) slots as in [S61](SURPLUS.md).
A plain slot consists of one X. A marked slot consists of zero
or more X's followed by one partner. A marked run is a maximal
sequence of marked slots. It has as many X's as slots, and every
prefix of it has at least that many X's. This follows by cutting
at a minimum partial sum, then cancelling parentheses with X as
an opening symbol and partners as closing symbols. The uncancelled
centers give the plain slots. In particular **every interval
starting plain** has at least as many X's as slots.

Align the two compressed rows in any cyclic shift. Apply the S61
construction [surplus.plan](surplus.py), always taking **the earliest**
available centers in the intervals specified there.

**Lemma.** In either reading, suppose two consecutive used tokens
are a center \(c\) and then a partner \(p\). Suppose \(p\) is followed
immediately by \(k\) further partners before the next center in the
original token circle, in this reading. Then there are at least
\(k\) unused X's strictly between \(c\) and \(p\) on this copy.
This holds cyclically, including the join between the last emission
of the algorithm and its first.

**Proof.** The next \(k\) partners each occupy a marked slot with
no X in it. Thus, whenever the supply bound applies from a starting
slot through the slot containing \(p\), it also applies through
the following \(k\) slots, with **all** the X's occurring before
\(p\). We check the possible sources of \(c\).

* A center taken from a plain slot has the required property.
  The marked run containing the next used partner starts strictly
  after this plain slot. Its prefix through \(p\) and its \(k\)
  successors provides at least \(k+1\) centers.
* Outside the reserved intervals of S61, a maximal overlap of
  marked runs of length \(h\) takes the first \(h\) X's from a row
  whose marked run starts at the overlap. If \(c\) is the last
  of those centers, \(p\) is after the overlap. If still in the
  same marked run, we have at least \(h+1+k\) X's before \(p\)
  from the start of that run. If in a later run, use that run's
  prefix. An earlier one of the \(h\) centers cannot be the last
  used token before a partner, since the centers are consecutive
  in the emitted list.
* A reserved V run of length \(t\) starts at column 1 where U
  has \(h\) marks left in its current run, \(1\le h\le t\).
  In columns 1 through \(h\) the first \(h\) V centers supply
  the U partners. The **next** used V token is its partner at
  \(h\), the extra match. The V prefix through \(h+k\) provides
  at least \(h+k\) centers, proving the assertion even at this
  shared column.
* In the other direction the V partners at \(h,\ldots,t\)
  use the first \(t-h+1\) U centers in columns \(h+1,\ldots,t+1\).
  Column \(h+1\) in U is plain. If U is marked at \(t+1\),
  its partner there is used against the final V plain center.
  The U interval through \(t+1+k\) therefore supplies at least
  \(t-h+1+k\) centers before this partner. If U is plain at
  \(t+1\), a later partner belongs to a fresh marked run. The
  final V plain center, when used, is covered by the first case.

These cover every source of a center. Since the used tokens were
consecutive, every intervening X is unused in that row. ∎

## 2. From the two copies to a drawing order

For the selection in the theorem pair the sites in every heavy
stretch consecutively, giving one S token worth four half contacts
per pair. Give each light cluster two L tokens worth three each.
Each X supplies one center. A physical Y run is a maximal run of
Y in the selected circle, irrespective of weight.

The counting argument below can discard some X's and some complete
Y pairs. Record the position of each retained center and the physical
Y run of each retained partner. Apply the lemma on this thinned
circle. It is important that the two L's of a retained light pair
are consecutive in each reading.

For the chosen shift, list the two-copy pairs with the forward
position first. As in the [S33 cutting argument](JUNCTIONS.md),
choose a cut so that increasing forward positions have decreasing
backward positions. Such a cut exists by interpolating to an
orientation-reversing homeomorphism of the circle and cutting at
one of its fixed points. A matched endpoint cannot be fixed,
because the endpoints have different colors. Equivalently try
all token cuts. With positions measured from the cut, split
the pairs according as the first position is smaller or larger
than the second. Each part is a contiguous portion of the
two-copy list and forms a nested matching of distinct physical
tokens. Indeed all first positions in the smaller-first part
precede its second positions, and the reverse holds in the other
part. The same cyclic order works with a relocated cut.

**Reverse each part and swap its two arms.** Thus the first arm
again reads forward and the second backward. Keep the part of
larger price. An internal transition on either new arm from a
partner to a center now came from a center followed by a partner
in the lemma. This applies to **both** parts. No assertion about
the two new cuts is needed.

## 3. Why the distance-five requirement follows

Reassign the chosen matching exactly as in
[S121 Section 3](MIXED_PARTNERS.md#3-reassigning-an-entire-block),
using the full original selection. A block is a maximal interval
of the matching with X on the same arm. On its Y arm take the
span from the start of its first used physical Y run through the
end of its last used one. Include all Y sites in between. If there
are \(q\) matches, use the first \(\min(q,a)\) heavy pairs out of
the \(a\) available, then supply any additional matches from the
first light pairs. Each light pair supplies two matches (group C)
except that a last odd request uses a single match (group B).
Merge in physical reading order. The X sites remain exactly
those of the matching. The resulting price is at least the matched
price. The S121 argument for the within-block spacings is unchanged.

At a switch after C consider the old Y arm, which next supplies X.
If a Y site of the span remains beyond C, that site is between
the end of C and the new X. This already gives at least \(2+3=5\)
steps. Otherwise C is the last physical pair of the span.
All heavy pairs have been used because some light was needed.
All light pairs were used twice because the last one was used
twice. Thus the number of matches equals the **full token capacity**
of the span. No token there was discarded or skipped. In particular
the first token in the old, unreversed reading of this block is
a light token immediately followed by its mate.

In that unreversed reading the new X was the last used center
before this first light token. By the lemma at least one more X
lies strictly between. It also lies between the two actual sites
after reversal and reassignment, since the entire partner span
was used. Hence the required distance is again at least \(3+2=5\).
This proves the only spacing condition in the S121 drawing induction
that was previously supplied by an extra hypothesis on the word.
All other switches have the ordinary odd distances at least three.
Padding by four or five P's to even length preserves these tests.

## 4. Price, rounding and the two extreme cases

Take \(x=z\) centers and \(y/2=\lceil z/2\rceil\) full Y pairs,
preferring heavy pairs. Denote the number of heavy pairs kept by
\(s\) and put \(\ell=y-2s,\ B=s+\ell\). Within each type keep
the earliest tokens. Both tokens of a retained light cluster
are present. There are enough pairs since the full Y count is even.

First suppose \(0<s<y/2\) and \(B<x\). Use the reversed construction
with \(A=x\). Name the row with the shorter maximum marked run V.
For a shift let the total price before cutting be \(T\). The
[S61 recovery](SURPLUS.md) with the [S63 heavy bonus](SHARPEN.md)
gives, with \(v_i,u_j\) the marked run lengths,
\[
 \sum T\ \ge\ 2x(4B-\ell)-4B^2+\ell^2+3C+s,\qquad
 C=\sum_{i,j}\min(v_i,u_j)\ge B .
\]
Indeed each doubly marked column loses at most four, reduced to
three when both marks are L. A recovery restores both partners in
one column. Each pair of runs contributes \(\min(v_i,u_j)\) recoveries
over the shifts. Every S in V can occur at the recovered column
by aligning the start of its run with the appropriate suffix of
a longest U run. Thus at least \(s\) restorations earn four.
These counts use exactly the list of Section 1.

Maximize \(T\) before cutting and write \(H\) for the price of the
better reversed half. Then
\[
  2xH \ \ge\ \sum T\ \ge\
       3x^2-3(y-x)^2+4s(y-x)+2y+\ell
       \ >\ 3x^2+2x .
\]
For \(y=x\) use \(\ell>0\). For \(y=x+1\) use \(s\ge2\) from
\(B<x\). Thus \(2H\ge3(x+1)\) by integrality.

The following extremes use a maximum-cardinality nested matching
from [cluster_pairs.maximum](cluster_pairs.py) with identical prices
on the two readings.

* If \(s=y/2\), use only the retained heavy partners. No C group
  occurs, so S121 applies directly. By the strict S63 inequality,
  with \(b=y/2\ge2\), the cardinality \(F\) satisfies
  \[
       2H=8F>8b-4b(b-1)/x\ge3x+2.
  \]
  The final inequality follows by substituting \(y=x\) or \(x+1\).
* Otherwise if \(B\ge x\), use only light clusters, excluding the
  heavy sites even from reassignment. Either \(s=0\), giving at
  least \(x\) light tokens, or \(y=x+1,\ s=1\), giving at least
  \(x-1\) light tokens with \(x\) odd. In the first case S63 on
  \(x,x\) gives \(F>(x+1)/2\). In the second case S63 gives
  \(F>(x+1)/2-1/x\), hence \(F\ge(x+1)/2\) by integrality.
  Use B and C groups only. In [S84](REPACK.md) a B earns one
  point and a C earns two. The Y internal gap in C is two and its
  ordinary entry is at least four, so the S84 entry test always
  holds, including a short X entry. S84 gives
  \(\lceil 3F/2\rceil\) contacts without any exit restriction.

In every case the actual [scheduler](swing.py) and
[drawing](bilateral.py) produce at least
\(\lceil3(z+1)/4\rceil\) contacts. In the mixed case this follows
from \(\lceil H/2\rceil\) and Section 3. No approximation to the
optimum is used in deciding which shift wins.

## 5. Selection and runtime

Use [the S121 selector](mixed_partners.py) with
\(\texttt{short_exits=True}\). Its only changed transition replaces
the minimum gap four by three when either adjacent piece is light.
Two Y pieces still require even distance, hence at least four if
either is light. X and light now permit distance three. All other
piece and cyclic acceptance tests are unchanged. Thus the same
prefix induction and backtracking maximize \(z\). A previous
solver candidate can avoid this step if it already meets three
eighths of the degree bound or the bound for every possible \(z\).

The selector is quadratic. Each of \(x\) shifts takes linear time,
and we try all cuts only for a winning shift. The price tables in
the extreme cases are quadratic. Reassignment is polynomial and the
S83 scheduler has a bounded number of pending indices. The combined
algorithm retains the older candidates, including S121. Its early
rail case is covered by [S110](PREFIX_SHARDS.md).

## 6. Checks and scope

Run with Python assertions enabled in SquareFold.

~~~sh
python3 check_spare_partners.py
python3 audit_spare_partners.py
python3 check_mixed_partners.py
python3 replay_mixed_partners.py
python3 check_repack.py
python3 replay_repack.py
python3 audit_mixed_partners.py
~~~

[The token check](check_spare_partners.py) recomputes the distances
in the original token circle for every transition, independently
of the proof by emission cases. Over every binary circle written
as a string of lengths three through fifteen with more centers than
partners and at least one partner, it checked 262,792 shifts and
693,820 center-to-partner transitions. Of 196,566 positive
requirements, 89,299 were tight. Separate weighted checks exercised
both row choices and 43,742 shifts, checking the price sum, order
and reversal of both halves.

[The physical audit](audit_spare_partners.py) compared 2,208
selector optima with direct subset enumeration. It checked 628
walks for injectivity, unit lengths and actual noncovalent H contacts,
including 755 changes and 43 protected C exits. It also tested
four full solver calls. An early implementation reversed only
one half. This was caught by measuring the actual gaps and fixed
before these tests passed. The additional order test verifies
both halves against the emitted pairs.

The underlying S121 drawing inductions passed again on 7,818 and
27,740 edges, and S84 on 21,456 and 9,704 edges. The matching proof
itself does not rely on a finite word-length cutoff. External review
and formal verification are pending.

## 7. A local repair independent of the matching proof

The following five-contact drawing repairs the specific six-group
example recorded after S121. It is unnecessary for the theorem
above. The fixed spacings here are exact.

The sequence starts with C having internal X gap four. Change to
four heavy groups with X advances \(3,2,4,2\) and Y advances
\(3,2,2,2,2,2,2,2\). Change to C with X advances \(3,4\)
and Y advances \(3,2\). The first C and three heavy groups can earn
nine contacts and leave a vertical edge with X low, by the S83
rules. The S121 forward search on this particular six-group sequence
with both changes at three ends one contact short.

Translate the low X to \((0,0)\) and the high Y to \((0,1)\), with
both left rays free. Cover the remaining heavy group and final C
together. Each row below lists successive unit-step vertices,
including the old endpoint.

\[
\begin{aligned}
L={}&(0,0),(-1,0),(-1,1),(-2,1),(-2,2),(-1,2),(-1,3),(-1,4),\\
U={}&(0,1),(0,2),(0,3),(1,3),(2,3),(2,2),(3,2),(3,3),\\
    &\quad(3,4),(2,4),(1,4),(0,4).
\end{aligned}
\]

The paths are disjoint, use only the available sites and leave the
left ray at the new horizontal edge free. Index from zero. The new
contacts are \(L_2U_0,L_2L_5,U_2U_{11},U_4U_7,L_7U_{11}\).
The two same-arm contacts on U span nine and three steps, and the
one on L spans three. The cross-arm contacts are separated by the
two caps. The new total is fourteen. Run
[check_spare_join.py](check_spare_join.py) for the old search,
positions, score and interface check.

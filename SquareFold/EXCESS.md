# Two units of excess in the same-parity gaps

For a square HP word, let \(a\ge m\) be the counts of H sites of
the two index parities. Add two P's to an even-length word, three
to an odd-length word, and view the resulting chain as a circle.
In each parity list take the clockwise backbone distances between
successive H sites of that parity, including the seam. Other
residues between them do not matter. A gap is S at distance two,
L at any greater even distance. Its increment is \(-1\) for S,
\(+1\) for L. Say the lists pass at length \(h\) if **every
circular interval of at most \(h\) gaps in either list** sums
to at most two. This test is invariant under reversal.

**Theorem.** For \(m\ge2\), [solve.best](solve.py) achieves
\(3\,\mathrm{OPT}/8\) with both ends free and no additive loss
under either of these conditions.

1. There is no HH and the lists pass at length \(\lceil m/2\rceil\).
2. HH is allowed. Write \(u\) for the number of adjacent HH edges
   in the original chain, \(U\) for its [degree bound](SPARSE.md#parity-and-ends),
   \(G=\lceil3U/8\rceil\), and \(q=\lceil 2G/3\rceil\).
   The lists pass at length \(q-1\) and
   \[
                          (q-1)(a+m)+u<am.                         \tag{1}
   \]

The [small-count proof](UNIVERSAL.md) already covers \(m\le16\).
For \(m\ge17\), seven extra majority sites always suffice for (1).
Indeed \(q-1\le(m+1)/2\), \(u\le2m\), and
\(am-(m+1)(a+m)/2\) at \(a=m+7\) is \((5m-7)/2>2m\)
and increases with \(a\).

Part 1 includes every no-HH string in which **every H has another
H two steps away**, since there are then no successive long gaps
on either parity. It also allows isolated H's on both parities.
For instance one may have repeated LLSS in both gap lists.
The [five-gap condition](WINDOWS.md) implies the new interval
condition by partitioning into blocks of five and a remainder.
Alternating L and S already violates that five-gap condition on
lists of even size at least six. The present proof requires only
ordinary links and slides.

## An estimate on arbitrary opposing lists

Start at a horizontal rung with both rays free as in
[the strip drawing](STRIP.md#geometric-transitions). The two arms
have the same number \(t\) of subsequent even advances. Start
a counter at zero for each arm. At each position add its gap
increment and clip the result to the range zero through two.
If either counter would exceed two, pay **one** for the position,
even if both would overflow. Let \(D\) be the total payment.

There is a drawing consuming both lists exactly, earning \(V\)
additional contacts with
\[
                             2V\ge 3t-D.                           \tag{2}
\]
As usual all rungs here must be noncovalent. No condition on
the gaps is required. In each arm the recurrence before the first
overflow gives the largest nonnegative suffix sum, by induction.
Thus \(D=0\) when both lists pass the interval test for all their
subintervals. The test is sharp for this particular rule on two
prescribed lists in the following sense. Against three short gaps,
three long gaps cannot always pay five extra contacts using just
links and slides. A slide always spends both rays or keeps only
the short-side ray, and a mixed link cannot restore the other
once lost. No second slide is possible. This does not bound
unrestricted folds.

## An eleven-row induction

Use the four masks \(0,l,r,b\) for no promise, free left ray,
free right ray, and both rays. These describe the outer rays of
the row of the current rung, with the entire upper half-plane
empty. Entries of a vector in that order are **separate** lower
bounds on \(2V-3t+D\) for drawings achieving at least each mask.
The maximizing drawings may differ. A link or slide adds \(-1\)
or \(+1\) respectively to this balance, plus the overflow payment.

The [link and slide coordinates](STRIP.md#geometric-transitions)
give these mask updates.

* A link at LL restores both rays. Otherwise keep each free ray
  and add the rays of short sides.
* A slide right requires the right ray and, if the left gap
  is long, the left ray too. Only the right ray is retained,
  and only if the right gap is short. The left slide is its
  reflection.

For any output promise take the maximum over moves giving at
least that promise. We need the following six vectors and the
reflections of C and E, denoted by lower-case letters.

| Name | 0 | l | r | b |
|---|---:|---:|---:|---:|
| A | 0 | 0 | 0 | 0 |
| B | 1 | 1 | 1 | −1 |
| C | 1 | 1 | −1 | −1 |
| D | 2 | 0 | 0 | 0 |
| E | 0 | 0 | −2 | −2 |
| F | 1 | −1 | −1 | −1 |

In this table the letter D denotes a vector, distinct from the
payment count in (2). Start at counters 00 with A. Each entry
below is a vector dominated by the updated bounds. Update the
counters by the clipped rule separately. If the first counter
is larger than the second, reflect the entire row and exchange
SL with LS. Otherwise use the displayed row.

| Counters | Vector | SS | SL | LS | LL |
|---|---|---|---|---|---|
| 00 | A | B | C | c | F |
| 00 | B | A | D | D | A |
| 01 | C | A | E | D | A |
| 01 | D | A | E | c | A |
| 02 | E | C | E | F | A |
| 11 | A | B | E | e | F |
| 11 | F | A | E | e | A |
| 12 | A | C | E | c | A |
| 12 | C | C | E | A | A |
| 22 | A | F | A | A | A |
| 22 | F | A | C | c | A |

For example at 02 with E and SL the right counter overflows,
so a link keeps its balance. It preserves each promise and
hence supplies E again. At 00 with A and SL a right slide spends
both rays, a left slide keeps the left ray, and a link keeps both.
Their best guarantees give C. All 44 comparisons use the two
rules above. Every destination is listed up to reflection and
every vector has nonnegative first entry. This proves (2) by
induction. The proof has no limit on the number of advances.

## Applying the estimate

A group of \(q\) noncovalent rungs in constant orientation starts
with a single contact with both rays free. The \(q-1\) subsequent
advances in each arm are even. Hence the group earns at least
\[
                 1+\lceil(3(q-1)-D)/2\rceil
                         = \lfloor(3q-D)/2\rfloor.                 \tag{3}
\]
Use an ordinary U at each cap with odd distance at least three.
The [arm optimizer](sync_arms.py) includes the two moves and
the clear opening. It permits arbitrary group sizes and starts
at any pair of H sites with opposite colors, consuming consecutive
sites of that parity inside each group. The resulting cyclic
drawing gives a linear walk by removing the padding. Every slide
bonus uses ends across an even advance and an odd arc and is
therefore noncovalent.

For part 1 use the [half-circle selection](SPARSE.md#even-minority-count)
including the [odd insertion lemma](SPARSE.md#odd-minority-count).
Here are the size bounds needed for this transfer.

* For \(m=2k\) take \(k+1\) opposite pairs in a single orientation
  or, for identical balanced halves, \(k\) pairs and a reverse pair.
* For \(m=2k+1\) take \(k+1\) pairs when \(k\) is odd. For even
  \(k\) take \(k+2\) in one orientation if available, otherwise
  \(k+1\) and the reverse insertion. Longer single groups may
  always be shortened to the required size.

Thus no group uses more than \(\lceil m/2\rceil\) advances per arm.
Within each group, starting at each planned first site take the
required number of consecutive H's of that parity in its reading,
even if the selection skipped some. This shortens or preserves
the arm intervals and keeps their order. Now every such pair of
lists has \(D=0\). No HH ensures that the caps and the odd
switches between groups have length at least three on each arm
where applicable. The ordinary switch restores both rays. Formula
(3) gives exactly the group guarantee used in the half-circle
proof, so its endpoint arithmetic proves part 1.

For part 2 consider the \(a\) arcs from a majority site through
\(q\) consecutive majority sites inclusive. Condition (1) implies
\(q\le m\). When making a single group, exclude minority sites
inside the arc and those exactly one step before the first or
after the last majority site. Across all arcs the sum of these
exclusion counts is at most
\[
                              (q-1)m+u .
\]
Every minority site lies in one majority gap, which belongs to
\(q-1\) arcs. Every HH edge has opposite colors. It can exclude
an additional site at only one arc boundary, according to its
direction. The padded seam gives no unit edge across the ends.
By (1) the mean is strictly below \(m-q+1\). Some arc therefore
leaves at least \(q\) minority sites in the complement away from
the two unit caps. They are consecutive on the complementary
list apart from deletions at its two ends.

Use the \(q\) majority sites against the first \(q\) remaining
minority sites read backward. Both caps have odd length at least
three. Both gap lists pass, so (3) gives at least
\(\lfloor3q/2\rfloor\ge G\). Any HH along an arm remains a
backbone edge and contributes nothing to this count. This proves
part 2. The early exact return on the [three-arm family](THREE_ARMS.md)
also suffices for the ratio.

## Reproduction

[check_excess.py](check_excess.py) verifies the 44 printed transitions
and separately proves (2) by a closure with exact ray masks. The
second implementation starts only with both rays, keeps the best
balance for each exact mask, caps it at five and drops values
below minus five. It reads neither the table nor the optimizer's
moves. It reaches 206 states and verifies all 824 transitions.
Both truncations only lower the guaranteed scores.

The physical test checks all eligible words through length 13
with \(m\ge2\), then larger examples including 180 with isolated
H sites on both parities. It counts contacts directly on the
walks of the existing optimizer. It checked 6,361 walks with
43,212 contacts, including 5,666 words with HH. The solver
needs no change.

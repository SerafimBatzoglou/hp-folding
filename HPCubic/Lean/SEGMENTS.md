# From mixed prices to circular row scores

This is the argument of [AFTER Section 3](../AFTER.md) and
[ROW_BANDS Section 3](../ROW_BANDS.md) with the order of the
switches specified explicitly. The six finite bounds are closed
theorems. The comparison on **physical rows** still requires their
placement and the expansion of grammar tiles.

## A bill on each switch

Take the actual cut of the two mixed scans. In either reading write
\(p(j)\) for a site and \(L\) for the length through the cut.
A switch is a site \(j\) immediately followed by a target before
\(L\). Its bill in thirds is three if the following target run has
length one and six otherwise. Add two if that length is at least
three, the site immediately before \(j\) exists, and the last
preceding target run was not a singleton. The singleton test uses
the whole prefix. Non-switches cost zero.

[SwitchPrices](CubicHP/SwitchPrices.lean) proves this bounds the
actual price. In a piece starting at \(i\), site number \(k\)
has rank \(\operatorname{tally}(i)+k\). The next slot has rank one
higher, including the sentinel at the piece end. No position strictly
between them is a site, since it would increase the rank twice.
Consequently if the original price charged one, two or three targets,
those consecutive targets lie in the longer prefix too. The bonus
condition implies both extra tests on the switch. Distinct site
numbers map to distinct positions. The image stays in the piece,
so the sum over the shortest-suffix decomposition charges no position
twice. Both branches of the actual policy store the same original
price. This proves the comparison even for large pieces and across
loans.

## Return to linear order

Let \(S\) be the retained size, \(c\) the length read from the pivot
forward, and \(S-c\) the length read backward. Both readings give
even-to-odd switches in forward order. A backward switch at position
\(j\) maps to forward position \(S-2-j\). These mapped positions
are at least \(c\), whereas the forward switches are strictly below
\(c\). Rotation by the pivot has an inverse on this range, so the
two images stay disjoint in original retained order.
[SwitchOrder](CubicHP/SwitchOrder.lean) sums over all linear
even-to-odd switches and also admits the last retained position
when it is even. This possible wraparound carries no physical
commitment.

Discard the smallest and largest switch positions. Even on an empty
or singleton set the cost is at most \(2\cdot8=16\) thirds.
Every remaining switch has an earlier odd position and a later even
position, since a switch cannot immediately follow another switch.
In particular no retained pair crosses the ends of the original
word. See [SwitchEnds](CubicHP/SwitchEnds.lean).

Cut the linear order at the pivot and the rotated meeting point.
The number of cuts already passed is 0, 1 or 2. This index is
nondecreasing. Within any one group the inverse rotation is a
translation and the switches are all on the same side of the
meeting. No switch between two members is omitted. If the cut falls
on a switch, its site can be the last position of the first prefix,
where the bill vanishes. These are the lemmas in
[SwitchSplit](CubicHP/SwitchSplit.lean).

## Paying a group

Represent a run by twice its length class plus the outgoing direct
bit. The three classes are one, two and at least three. For a switch
the code of the second run must include any second or third target
seen in the prefix. The first code must allow at least two sites
when a preceding site is present. If the incoming flag says the
last target was a singleton, the prefix singleton test must hold.
These four implications suffice. A bill of eight forces both codes
large enough and precludes the singleton flag. A bill of six needs
only a nonsingleton target. Every pair pays at least three.
[SwitchRuns](CubicHP/SwitchRuns.lean) sums this inequality over
a permutation of the group using the actual outgoing flag at
each step. No alignment of the arbitrary order of a finite set
with reading order is assumed.

## Fixing the high row and returning to reading order

The graphs in [PACKED](PACKED.md) have the following coefficients
in \(aC\le 12a+hH+lL\) for one segment. Here \(C\) is the charge
in thirds. \(H,L\) are sums over the two directions on each row.

| Band | a | h | l | Low row first | High row first |
|---|---:|---:|---:|---:|---:|
| Small | 233 | 30 | 30 | 1,013 states | 1,001 states |
| Middle | 216 | 27 | 30 | 700 states | 995 states |
| Last | 24 | 3 | 6 | 40 states | 126 states |

Fix one high parity for the entire word. When reversing a segment,
exchange both row names and both reading directions. Choose the
graph according to which row is now first. Reordering the four
witnesses preserves the sum with the correct coefficients. This
works for either fixed parity. [SegmentScores](CubicHP/SegmentScores.lean)
proves this and the addition of any number of segment inequalities.

[SegmentReading](CubicHP/SegmentReading.lean) proves that reversing
each rule of the reverse dictionary exactly recovers the forward
dictionary for every price table. A reverse match on the flipped
stream thus pays the same on the flipped stream read backward.
Permute the disjoint blocks into reading order, concatenate their
tilings and skip the intervening letters. This gives one forward
grammar tiling on each line. With physical price domination, three
segment ceilings plus the discarded switches cost at most
\(3\cdot12+16=52\) thirds. [SegmentGraph](CubicHP/SegmentGraph.lean)
uses the original allowance 54. The resulting inequalities agree
with all three fields of [Bands.Graph](CubicHP/Bands.lean).

## Connection to the physical solver

[SegmentProof](CubicHP/SegmentProof.lean) proves the closed theorem
**Frontier.six** on arbitrary finite streams of encoded pairs.
**segments_suffice** requires **Frontier.Construction**. For the
actual word at or above the cutoff, supply the four lines, actual
group encodings satisfying the local tests and disjoint placement
in each line, and tilings dominating every grammar reading. Use
those same tilings in all 64 cut comparisons and prove the circular
walk and its time bound. The local tests alone do not construct the
lines or certify the physical geometry. [RUNS](RUNS.md) now gives
the lines, group encodings and disjoint placement for every word.

## Independent checks

[check_segments.py](check_segments.py) runs all 285,861 cuts of the
17,577 balanced parity lists through length 16, including the empty
list. It samples a reproducible spacing pattern for each list,
recomputes the shortest-suffix prices separately from the run bills,
maps them to original positions and builds the proposed full runs.
For each nonempty group it compares four encoded lines against
the physical marker intervals extracted afresh from the retained
times. All 1,597,756 comparisons passed. There were 10,239 cases
with all three groups nonempty and the maximum bill discarded
was 16 thirds. The enumeration exhausts cuts and parity patterns
in this range. It samples gaps and checks the compressed letters
only, leaving physical tile expansion open.

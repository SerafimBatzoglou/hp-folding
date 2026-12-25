# A matching theorem for runs on arbitrarily different scales

The main point is to pair **one** long tile on one side with
**several** whole tiles on the other. The number of tiles can
change from section to section. The result includes circles where
most pairs of individual runs would waste almost all of the larger
run.

## Square HP theorem

Read the H's of a linear word in circular order, writing X and Y
for the two index parities. Suppose this list can be cut into
\(k\ge1\) sections, each made of successive tiles
\[
                   X^a Y^a,\qquad a\ge1 .
\]
In each section the sum of the \(a\)'s is the same number \(T\),
and the largest \(a\) is at most \(3/2\) times the smallest **in
that section**. Different sections need not have comparable scales
or the same number of tiles. Thus \(m=kT\) is the count of each
parity. All physical distances below are linear index distances.

Assume any of these three spacing conditions.

1. X sites are pairwise at distance at least four, Y sites can be
   partitioned into pairs at distance two, and X-Y distances are
   at least three.
2. X sites are pairwise at distance at least six and X-Y distances
   are at least five.
3. X sites are pairwise at distance at least four, every Y has
   another Y at distance two and X-Y distances are at least five.

Then [solve.best](solve.py) achieves three eighths of optimum, for
any number of runs, arbitrary P tails and two free ends. The
construction works for a selection too, with the numeric score
bound below applied to the selection and the degree test applied
to the original word in the first spacing regime. The second and
third regimes here are stated for the full word.

For example take \(T=2^{d+1}\) with \(d\) arbitrary. Use one
section for each \(i=1,\ldots,d+1\), made of \(T/2^i\) copies of
\(X^{2^i}Y^{2^i}\). Order the sections arbitrarily and allow
repetitions. In the first regime all X spacings within a tile
may be four, Y spacings two and X-Y joins three.
This pattern of widely separated scales is motivated by
[Csóka, Blázsik, Király and Lenger, Construction 1](https://arxiv.org/pdf/2005.12603#page=5).
Here the matching problem has twice as many X tokens as Y tokens.
The following argument is independent of the estimates in that paper.

## One tile against a group

Work with the [capacity tokens](CAPACITY.md), two copies per X
and one per Y. A tile of weight \(a\) is now \(X^{2a}Y^a\).
Put one section forward and another backward and seek opposite
pairs increasing in both readings. These are nested when returned
to the circle.

Suppose a forward tile of weight \(a\) faces a backward group
\[
                   Y^{b_1}X^{2b_1}\cdots Y^{b_j}X^{2b_j}
\]
of total weight \(b=\sum b_i\). If
\[
     b\le5a/2,\qquad b\ge a/2\ \text{ or }\ b_j\ge a/4,       \tag{1}
\]
then we can match at least \(b+a/2\) pairs.

For \(b\ge a/2\) take the shortest suffix of the group containing
\(a\) X tokens. Every suffix has at least twice as many X's as Y's,
since this holds on whole tiles and on a final part of a tile.
So the suffix uses at most \(a/2\) Y's. Match \(a\) X's there to
the final Y's of the forward tile. The prefix has at least \(b-a/2\)
Y's, and the forward tile has \(2a\ge b-a/2\) initial X's.
Together these give the claim, including the integer roundings.

If \(b<a/2\), take every Y of the group against initial X's.
Its last \(2b_j\) X's then fit against the final Y's of the
forward tile, contributing at least \(a/2\) more.

## Rounding lemma for sections of equal weight

Let \(a_1,\ldots,a_r\) and \(b_1,\ldots,b_s\) be the tile weights
of two sections, each totaling \(T\), the former in forward and
the latter in backward order. We can require \(r\le s\), since
swapping the two readings and reversing both preserves the
order condition. Write \(A_-,A_+,B_-,B_+\) for the respective
minima and maxima. We partition the second list into nonempty
consecutive groups satisfying (1) for their partners \(a_i\).

**Case \(B_+\le A_-\).** Round each cumulative end of the first
list down to the largest cumulative end of the second not exceeding
it, using zero for both initial boundaries. The final boundaries
agree. Each rounding error is in \([0,B_+)\). Thus the weight \(b\)
of the group opposite \(a=a_i\) satisfies
\[
                  a-B_+<b<a+B_+ .
\]
In particular \(0<b<2a\). If \(b<a/2\), then \(B_+>a/2\),
so even the smallest member of this group has weight
at least \(2B_+/3>a/3\). This proves (1).

**Case \(B_+>A_-\).** Since \(r\le s\),
\[
           B_+ \le \tfrac32 T/s
               \le \tfrac32 T/r \le \tfrac94 A_- .
\]
Take the longest group of weight at most \(5a_i/2\), reserving
at least one tile for each remaining group. The displayed inequality
ensures that each group can take at least one. Also
\(B_-\ge2B_+/3>2A_-/3\ge4a_i/9\), enough for (1).

To see that all tiles are used, suppose some remain at the end.
Then the reservation rule never stopped a group, since after it
binds there is exactly one tile for each future group.
For every group of weight \(b\) the next tile would exceed the
limit. If \(b<a_i\), this next tile is larger than \(3a_i/2\).
Then \(B_->a_i\), contradicting the group's nonempty weight
\(b<a_i\). Every group therefore took at least \(a_i\), already
accounting for \(T\). This contradiction finishes the partition.

Concatenating the matchings now gives at least
\[
                           T+T/2=3T/2                            \tag{2}
\]
opposite pairs between the two sections.

## Closing the circle and the free ends

A single section admits a nested matching of all its \(T\) Y tokens
in its own linear order. Pair its first tile against its last,
second against next-to-last, and so on. On tiles of weights \(a,b\)
use \(b\) of the first tile's X's against the second tile's Y's,
then its \(a\) Y's against X's of the second tile. Both fit
because the sizes differ by at most a factor two. In a central
unpaired tile, just match its Y's to its X's in reverse order.

Reflect the circle of \(k\) sections about a chosen section numbered
zero, pairing \(i\) with \(-i\bmod k\). There are \(f=1\) fixed
sections for odd \(k\) and \(f=2\) for even \(k\). Use the preceding
self-matching on each fixed section and (2) on every pair. These
matches are nested together. Start at the middle of the self-matching
in section zero, between its two lists of endpoints. Its pairs are
read from inside out. Continue through the paired sections outward
from zero, ending in the other self-matching from outside in if
present. For one section the self-matching alone suffices.

Consequently the maximum capacity matching \(F\) obeys
\[
                 F\ge fT+\tfrac{k-f}{2}\cdot\tfrac32 T
                   =\tfrac34 m+\tfrac14 fT .                    \tag{3}
\]
If \(T\ge3\) this reaches \(3(m+1)/4\). For \(T=1,2\) all tile
weights on the entire circle differ by at most a factor two.
Use the single-section self-matching on the whole list, giving
\(F=m\), enough for \(m\ge3\).

In regime 1, [turns.py](turns.py) attains at least \(F\) contacts.
Indeed the full token list is the double of the list with one token
per X and one per paired Y group. The [scaling identity](ROUND.md)
and [turning construction](TURNS.md) apply. In regimes 2 and 3
[capacity.py](capacity.py) attains at least \(F\), since all its
loss terms vanish. Both constructions draw every residue. Use
the original bound \(\mathrm{OPT}\le 2m+2\), and the
[small cases](DIMERS.md#bounds-and-the-two-smallest-positive-counts)
when \(m\le2\). These polynomial algorithms already occur in
[solve.best](solve.py), including its exact early return.

## Adversarial checks and scope

[check_sectors.py](check_sectors.py) computes the best opposite
subsequence directly, regardless of tile boundaries. It checked
23,182 ordered pairs of sections of weights 1 through 18 and
424 self-matchings. Six group comparisons needed the short case
of (1). Including 15,000 larger partition trials, the code checked
379,176 individual groups. There were 964 physical tests, half
using each construction. The turning audit checked 18,176 promised
contacts. For the other drawings the code independently recounts
the adjacent index pairs.

The equal-total statement (2) can fail without a condition within
each section. Two identical forward lists of weights \(1,1,5\),
read in opposite directions, admit just ten pairs versus the
required \(21/2\). The test reproduces this obstruction. This is
a failure of that particular linear comparison. It says nothing
against other cuts of the circle or the unrestricted HP goal.

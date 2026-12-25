# A limit of the group estimates

Let \(m\) be the smaller number of H's of either index parity. The
usual sufficient target for three eighths is \(\lceil(6m+6)/8\rceil\).
This note shows that optimizing two of our lower bounds over arbitrary
numbers of groups cannot by itself certify that target. It gives no
upper bound on the score of the drawings or the approximation ratio.

## Statement

Fix any \(\epsilon>0\). There is a **fixed** number of runs per
color and an infinite family of balanced parity lists realized by
linear HP words without HH such that both quantities below are at
most
\[
            \frac65(2-\sqrt2+\epsilon)m + O(1).
\]

1. The maximum of the [weighted matching objective](WEIGHTED.md)
   over all allowed token matchings.
2. The maximum sum of the homogeneous group estimates \(F\) in
   [the three-run proof](THREE_RUNS.md#uniform-inequality-for-large-size),
   allowing any number of runs and groups in that schedule definition.

For small enough \(\epsilon\) this is strictly below \(3m/4\)
for large \(m\). For example \(2-\sqrt2+1/100<3/5\), so the
coefficient is then less than \(18/25\). The limiting coefficient
as \(\epsilon\) goes to zero is about 0.702944.

## Proof

Use [Csóka, Blázsik, Király and Lenger, Theorem 3 and Remark 4](https://arxiv.org/pdf/2005.12603#page=4).
There is a finite balanced circular binary list \(B\) with \(n\)
beads of each color whose maximum nested opposite-color matching
size \(M\) is at most \((2-\sqrt2+\epsilon)n\). Their matching
must be cross-free and respect a single secant. These are exactly
the nested matchings here. Reading one arc forward and the other
backward, disjoint cross-free pairs come in the same order on both
readings. Conversely a nested matching admits the cut between the
two readings and another at their ends.

Fix this list. Replace each bead by \(K\) H's of that index parity,
with \(K\) any positive multiple of five. Cut at a color change.
Within each run of length \(u\), set the step length of gap \(j\),
from site \(j\) to site \(j+1\), to four at \(j=1,2\bmod 5\)
and two otherwise. Use distance three between successive runs.
Start the word at an H of the initial parity after renaming colors.
Put P at all intermediate positions. This realizes the list and
has \(m=Kn\). Every run has exactly \(2u/5\) internal long gaps.

For part 1, a run contributes \(2u+2u/5+1\) tokens. The extra unit
comes from the first H, with no same-parity H two steps earlier.
Thus the token circle is a sublist of the circle formed by making
\(12K/5+1\) copies of each bead of \(B\). Indeed each original
run of \(v\) beads with \(u=Kv\) has room for \(v\) extra tokens.
By the [scaling identity](ROUND.md#scaling-and-losses), the number
of token pairs is at most \((12K/5+1)M\). Dividing by two and
rounding down within groups can only decrease the objective relative
to \((6K/5+1/2)M\).

For part 2, in any group let the two list lengths be \(x,y\), the
internal long counts \(a,b\), and \(q=\min(x,y)\). We have
\(a=2x/5,\ b=2y/5\). Consequently
\[
       F=\max\{\min(x+a/2,y+b/2),2q-a-b\}=6q/5.
\]
Choosing any \(q\) sites on each side of each group and pairing in
reading order gives a single nested opposite-color matching on
the H list. Therefore \(\sum q\le KM\) by the same scaling identity.
This proves both claims.

The integer formulas (2) through (5) in the three-run proof can add
at most a constant per group above this estimate. Indeed \(D_1\)
is at most \(q+1\), the roundings of \(D_2\) and (4) add at most
one, \(D_3\le F\), and (5) adds at most one over the sum of the
\(q\)'s. Here the number of groups is bounded independently of \(K\).

Even splitting the runs into contiguous pieces cannot fix the
homogeneous estimate with only \(o(m)\) pieces. Each piece has
internal long count within two of two fifths of its length by
periodicity. With \(p\) contributing pieces in a group the two terms
of \(F\) are at most \(6q/5+2p\). The nested matching argument is
unchanged for disjoint pieces in the same reading order.

This obstruction concerns a comparison to the degree bound. An
improved geometric payment, a stronger upper bound on the optimum,
or a construction using several separate matchings remains possible.

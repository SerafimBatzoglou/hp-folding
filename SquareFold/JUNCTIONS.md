# A gain at pairs of color changes

Write a token circle as
\[
             X^{x_1}Y^{y_1}\ldots X^{x_r}Y^{y_r}
\]
with all lengths positive, and let \(A=\sum x_i\), \(B=\sum y_i\),
\(N=A+B\). Let \(F\) be the maximum number of nested opposite-color
pairs, with each token used at most once. Equivalently there is a
cut such that the matched positions in order are
\(i_1,\ldots,i_F,j_F,\ldots,j_1\) for the pairs \(i_s,j_s\).

**Theorem.** With indices read cyclically define
\[
           G=\sum_{i,j}\min(x_i,y_{j-1})\min(y_i,x_j).
\]
Then
\[
                  F\ \ge\ \left\lceil\frac{2AB+G}{2N}\right\rceil .
                                                               \tag{1}
\]
The term \(AB/N\) comes from an ordinary random reflection.
The improvement applies to every token circle with both colors,
without ordering, scale or balance assumptions. It certifies
new sufficient conditions for the square HP goal below.

## From two readings to one circle

Take two copies of the circle and match opposite colors in cyclic
order on one and reverse cyclic order on the other. A position
may participate once in **each** copy. If there are \(L\) such
pairs, then \(F\ge\lceil L/2\rceil\).

To see this, put both copies on the same geometric circle.
The matching extends to an orientation-reversing homeomorphism.
Interpolate monotonically between matched positions in the specified
cyclic orders. With just one pair a reflection suffices and with
none there is nothing to show. This map has two fixed points. Indeed,
parametrize by real coordinates modulo one and lift the map to
a continuous strictly decreasing function \(f\) with
\(f(t+1)=f(t)-1\). The strictly decreasing \(f(t)-t\) drops by
two per period, so crosses two integers in a half-open period.
Neither fixed point is a matched endpoint, since colors differ.
The two open arcs they determine are exchanged, and on each arc
the matching reverses order. Keep the pairs whose first-copy
positions lie in the more populous arc, counting only first-copy
matched positions. Their partners all lie in the other arc.
They therefore use distinct original tokens and are nested.
The converse doubling a nested matching by also using its reversed
pairs is immediate.

## Exact sum of the improvements

Write the forward copy as successive tiles \(X^{x_i}Y^{y_i}\).
In the opposite reading the tiles take the form
\(X^{x_j}Y^{y_{j-1}}\). Align both on a circle of \(N\) columns,
using each of the \(N\) relative shifts. For a shift, break at
all tile boundaries of either copy. Optimize opposite pairs
within each resulting linear piece of equal lengths in both
readings and concatenate. This gives an admissible cyclic
matching of two copies.

On one piece both lists have the form X's followed by Y's, with
either part allowed to be absent. If \(p\) columns show XX, \(q\)
show YY and \(s\) show opposite colors, all \(s\) opposite columns
have the same orientation. The best order-preserving matching on
the piece gives
\[
                            s+\min(p,q).
\]
For example if the middle columns show XY, take X's on the first
side against Y's on the second. Their counts are \(p+s,q+s\).
The reverse orientation can only give \(\min(p,q)\). One cannot
use both orientations in increasing order.

For a fixed pair of tiles \(X^aY^b,X^cY^d\), sum the second term
over all alignments. The entire sum is
\[
                          \min(a,d)\min(b,c).                    \tag{2}
\]
Indeed for an integer \(j\ge1\), count offsets where both \(p,q\)
are at least \(j\). Both color changes must lie within the overlap.
If the second transition is \(\delta\ge0\) columns later than the
first, this requires \(a,d\ge j\) and \(b,c\ge j+\delta\).
When the first is later, exchange the two roles. With
\(u=\min(a,d),v=\min(b,c)\), the count is
\(u+v-2j+1\) for \(j\le\min(u,v)\), zero otherwise. This counts
coincident changes once. Summing gives \(uv\). Unwrapping the
tiles in this argument is valid even when their overlap on the
circle has two pieces. Every linear relative offset with a nonempty
overlap occurs once on some shift, and any second piece corresponds
to an offset differing by \(N\).

The raw opposite columns sum to \(2AB\), since each pair of tokens
in different copies meets once. Summing (2) gives exactly \(G\).
Some shift thus achieves at least \((2AB+G)/N\) on two copies.
The preceding reduction proves (1). The numerical estimate can be
computed in quadratic time in the run count by [junctions.py](junctions.py).
The existing optimizers already attain the relevant matchings.

## Consequence for the two-to-one construction

Use the spacing regimes of [SECTORS.md](SECTORS.md#square-hp-theorem).
**No section or tile hypothesis** is needed here. Take one Y token
per Y and two X tokens per X. For balanced original counts \(m\)
we have \(A=2m,B=m\), so \(F\ge2m/3+G/(6m)\). It follows that
\[
                     2G\ge m^2+9m
\]
suffices for three eighths, since \(F\) contacts can be drawn and
the optimum is at most \(2m+2\). Allowing different counts, one
can use (1) directly. With positive costs in the [capacity
construction](CAPACITY.md) subtract those costs as usual.

For a simple corollary let \(m\ge72\) be balanced. Suppose at least
\(3r/4\) of the X-to-Y boundaries and at least \(3r/4\) of the
Y-to-X boundaries each have both incident token runs of size at
least \(m/r\). Cross every qualifying boundary of the first kind
with every qualifying boundary of the second. This gives
\(G\ge9m^2/16\), hence \(F\ge73m/96\), enough including the ends.
Other boundary pairs can also contribute.

## Consequence for arbitrary spacings, allowing HH

Take **any** selection with no two H's consecutive on the original
backbone. Assign each selected site three tokens, or two when
there is a selected H two indices earlier. Read off the token run
sizes and use (1). With \(r\) runs of each color, the score of
[sublist.py](sublist.py) is at least
\[
                         \left\lceil (F-r)/2\right\rceil .        \tag{3}
\]
Indeed the [weighted argument](WEIGHTED.md#drawing-the-matching)
applies to the selected sites with their actual distances. Every
group of \(t\) pairs of constant orientation earns at least
\(\lfloor t/2\rfloor\). The number of such groups is at most \(r\).
If there are \(b\) groups, the circular sublist of used tokens has
exactly \(2b\) runs, counting the color change at each cap. Taking
a sublist cannot increase the number of color changes. The [S31
search](SUBLIST.md) allows all these moves and skips, giving (3).
The original word still determines the upper bound on the optimum.

For example let \(m\ge40\) be the smaller original parity count.
The following conditions on the selection are sufficient.

* \(1\le r\le m/32\) and \(A,B\ge14m/5\).
* At least \(4r/5\) boundaries in **each** direction have incident
  token run lengths both at least \(7m/(4r)\).

Indeed \(G\ge49m^2/25\). After substituting this lower bound on
\(G\) the right side of (1) before rounding is increasing in
both counts on the stated range. For example the sign of the
derivative in \(A\) is the sign of \(2B^2-49m^2/25\).
Consequently \(F\ge63m/40\) and (3) gives
\(63m/80-m/64=247m/320\), sufficient for \(3(m+1)/4\).
No bound on the ratio of the longest and shortest original
run sizes is assumed.

## Scope and checks

This is a lower bound. It can miss the target when many sections
have very different scales. In particular (2) uses improvements
confined to one pair of tiles. The [section proof](SECTORS.md)
combines several tiles and need not suffer that loss.

[check_junctions.py](check_junctions.py) computes local matches by
ordinary subsequence optimization, and globally compares against
the exact nested recurrence on each rotation. See
[STATUS.md](STATUS.md#reproduction) for checks on token circles,
words with arbitrary spacings and physical drawings.

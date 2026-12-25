# Square strip algorithm

The alphabet is H and P. Residues take distinct integer sites with
consecutive residues at unit Manhattan distance. Score each adjacent
HH pair once, excluding consecutive letters. The optimizer has two
free ends. This note proves feasibility of the algorithm in
[solve.py](solve.py), an exact small-optimum result and a sufficient
condition for three eighths. A separate [theorem](SPARSE.md) handles
arbitrary long spacings with no additive loss.

## Three H sites

Call two H indices eligible if their distance is odd and at least three.
An eligible pair alone is realizable. Place it at \((0,0),(1,0)\).
Between them use a U above, with two vertical legs of equal length and
the top edge. Extend both remaining tails straight down. The open mode
of the program considers this start and this completion.

Two eligible pairs sharing an index are always simultaneously realizable.
Write the three indices as \(i<j<k\), reversing the word if necessary so
the common index is \(i\) or \(j\). Use the points \((0,0),(1,0)\)
for \(i,j\), joined by a U below, of leg length \((j-i-1)/2\ge1\).
Let \(x=0\) for center \(i\) and \(x=1\) for center \(j\).
Then \(k-j=2b+x\) for \(b\ge1\). From the second point go through
\((b+x,0),(b+x,1),(x,1)\) in order. This lies to the right of the first U
on level zero and above it on level one. The prefix extends left from
\((0,0)\) and the suffix goes up from \((x,1)\). The paths are disjoint
apart from the intended joins. Both eligible contacts are present.
See [star.py](star.py).

If the optimum has at least three contacts, there are two eligible pairs
sharing an index. Otherwise the eligibility graph is a matching with at
least three edges. Take three edges. The six endpoints contain three
H's of each color, so there are nine opposite-color pairs. At most five
are consecutive on the backbone. The induced eligibility graph has at
least four edges, a contradiction. Thus the algorithm guarantees two
contacts for optimum at least three, and one for any positive optimum.
In particular it attains three eighths at every length for optimum
at most five.

## Geometric transitions

Grow two arms toward one another in sequence order, starting from
an opposite-color HH pair. A state has an interval from the current
left H to the current right H. In local coordinates their sites are
\((0,0),(1,0)\). All rows above are free. Two bits say which of the
two outward rays on this same row are also free. A move advances both
arms and ends on a higher horizontal HH pair. Its two strings of
coordinates, omitting their starting sites, are in [strip.py](strip.py).

The formulas for the Z step, the height-four link L and the height-three
switch P are given in [the spacing proof](SPARSE.md#geometry-of-a-list-of-pairs).
The parameters of Z can now be zero. For a rightward Z the left ray
is used just when \(d>2\), the right ray always. Its new right ray
is clear just when \(e=2\), and its new left ray is occupied. The links
L and P require no free ray and leave both clear. Reflection swaps
the sides and the two bits.

For two positive even spacings with smaller one equal to two, the D
step climbs two rows. For left length \(2+2t\) use a straight climb
when \(t=0\). Otherwise put the horizontal excursion of width \(t\)
to the left on rows 0 and 1 if that ray is free, and rows 1 and 2
otherwise. This leaves the new left ray free in the former case and
occupied in the latter. The other side uses the reflected rule.
For odd spacings of minimum one, switch by rising one row with any
required excursions on rows 0 and 1. Each such excursion requires the
corresponding incoming bit and spends the outgoing bit. These paths
lie on opposite sides of \(x=1/2\).

A mixed step M uses one even spacing \(d\ge4\) on the left and two
even spacings \(2,e\) on the right. With \(u=(d-4)/2,v=(e-2)/2\)
use the paths through
\[
 (0,0),(0,1),(-u,1),(-u,2),(0,2),(0,3),(1,3),
 \qquad (1,0),(1,2),(2+v,2),(2+v,3),(2,3).
\]
These have lengths \(d,2+e\), and on the last level the two occupied
intervals are disjoint with the left one ending at 1 and the right
one starting at 2. On the intermediate levels they are separated
by \(x=1/2\). This step needs no incoming bit. Its right ray is free
just when \(e=2\). The left H contacts both new right H's. The two
sites at \((0,1),(1,1)\) give another adjacency when both are H.

In all cases only the stated free rays can be used on the old level
apart from the two starts. This proves inductively that all moves
concatenate to an injective unit-step walk. The unprocessed interval
has odd step length and can always be completed with a U above.

## Dynamic program

Open mode tries every opposite-color pair, with the two external tails
straight down. Circular mode appends one P if necessary to make length
even and tries every oriented H-to-H interval of odd length less than
the circle length. The outside arc is drawn as a U below and the added
P is removed at the end. Both starts leave two free rays.

For each arm, find the first two same-parity H's strictly inside the
interval and the first H of the other parity. Try the applicable moves
on these occurrences, using opposite-parity advances for P and taking
the first two successive same-parity advances on the double side of M.
Reject overlapping advances. Always include the U completion. Fill the
table in increasing interval length.

Count all HH adjacencies of the start. In each move and in the closing
U count adjacencies among the new sites and the two starts, subtracting
one for the old rung. This is a lower bound because only the old rung
is present in both counts. All original backbone HH adjacencies may
be subtracted at the end, a fixed cost independent of the drawings.
An H at either end of an added closure creates no spurious edge since
we add only P's. A degenerate two-site cycle is interpreted after
opening as a single edge. If there is no opposite-color pair use the
straight walk. Rescore the output in the original linear model.

There are \(O(n^2)\) states and a bounded number of transitions per
state. Scanning lists and emitting coordinate lists takes \(O(n)\)
operations per transition. Even direct quadratic comparison of the
sites per transition gives polynomial time. All coordinates and
scores have polynomial magnitude. The algorithm also tries the
three-H construction and the sparse construction when applicable.

## A sufficient condition with explicit end costs

The following counting argument uses the same short and long spacing
distinction as [Newman's algorithm](https://dimacs.rutgers.edu/~alantha/papers2/alantha-bill-bc.pdf#page=9).
It records a way to avoid a mixed step and gives a specific inequality
that still needs strengthening for general inputs.

Take the even circle of the dynamic program with both colors present.
Call the more frequent color X, and the other Y with count \(m\).
Read H's only. Start with any order ending in Y, give X weight \(+1\)
and Y weight \(-1\), and rotate after a minimum prefix sum, allowing
the empty prefix. Every prefix now has nonnegative weight since the
total is nonnegative. The first symbol is X and the last Y. Use these
as the starting rung and grow inward, seeking X from the left and Y
from the right.

As long as there is an X before a Y in the remaining interval, advance
to the first X and last Y by the following policy.

1. Use a single Z in either feasible orientation if possible.
2. Otherwise, if two such pairs can be taken, try D or L and then Z.
   This always works for two short first spacings or two long first
   spacings, since both rays become free. In the mixed case the
   short side becomes free, so this also works if the next spacing
   on the long side is short. Orient Z toward the free side.
3. If two pairs fit but step 2 failed, use M or its reflection.
   The second H on the short side is available by the two-pair test.
4. If only one pair fits, take D or L and finish.

All choices are in the dynamic program. At termination the remainder
is Y's followed by X's. Split between them. The total number \(p\)
of selected H's is exactly the number of X's up to the split plus
the number of Y's after it, so \(p\ge m\).

Group the initial rung and the first Z together when possible. Let
\(z\) count subsequent single Z's, \(r\) count M's and \(\ell\) count
the single ungrouped terminal rung if there is one. An initial rung
alone also counts as that terminal rung. Let \(b\) count M's with H at
both marked sites of row 1. Let \(c\) count the first and last rungs
that are original covalent edges, counting a lone rung just once.
All claimed edges in the interior are between different arms, except
that the last rung may close a one-step arc. Thus \(c\le2\) accounts
for all covalent edges among them. A group earns three on four H's,
a single Z two on two, an M two on three plus its possible bonus,
and a lone rung one on two. The actual score \(S\) therefore satisfies
\[
             4S\ge 3p+2z-r-2\ell+4b-4c .
\]
Consequently, writing \(\delta=U-2m\) as in the spacing proof,
the desired guarantee holds when
\[
       6(p-m)+4z+8b\ \ge\ 2r+4\ell+8c+3\delta .
\]
This is a sufficient condition. There is no proof that it always holds.

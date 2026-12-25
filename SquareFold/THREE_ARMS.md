# Exact optimum for a mixed-spacing family with three arms

Let \(k\ge1\). Read a word's H sites as three successive lists
of sizes \(k,2k,k\). Assume the step distances within either outer
list are arbitrary even numbers at least four. In the middle list
every step distance is two. The two joining lengths are odd, both
at least three and at least one at least five.

**Theorem.** If both ends of the word are P, the optimal score is
\(4k-1\). A linear-time construction attains it. With either or both
P tails absent the same construction scores \(4k-1\) and the optimum
is at most \(4k\).

The two outer lists have the same index parity X, opposite to the
middle parity Y. No HH is consecutive. The middle sites are internal,
so \(4k\) is the degree bound. This example shows why a long HPH
sequence against long-spaced partners need not force a linear loss
from that bound. Compare [two arms with long spacers](MIXED.md).

## Lower bound

Reverse the word if necessary to make the second joining length at
least five. Write the joining lengths as \(2a+1,2b+3\), with
\(a,b\ge1\), and set \(s=2k-1\). The H sites in order will be
\[
 L_{k-1},\ldots,L_0,\quad C_0,\ldots,C_s,\quad
 R_{k-1},\ldots,R_0,
\qquad
 L_j=(2j,2j+1),\quad C_i=(i,i),\quad R_j=(2j,2j-1).
\]
Between \(C_i\) and \(C_{i+1}\) place the P at \((i+1,i)\)
for even \(i\) and at \((i,i+1)\) for odd \(i\).
The order
\[
 R_0,C_0,L_0,C_1,\ R_1,C_2,L_1,C_3,\ \ldots,\
 R_{k-1},C_{s-1},L_{k-1},C_s
\]
is a path of \(4k-1\) unit contacts. All score.

To draw the outer arms, first travel from \(L_j\) to \(L_{j+1}\)
using U, D, L, R for the four unit directions. Reverse this path
when traversing in word order. For a prescribed length \(d\), use

| Length | Steps |
|---|---|
| \(4+4t\) | \((UL)^t UU (RD)^t RR\) |
| \(6+4t\) | \((UL)^{t+1} UR (RD)^t RR\) |

The displacement is \((2,2)\). Relative to the start, the outward
staircase occupies diagonals \(x+y=0,1\), the return occupies
\(2,3\) and the last point is on 4. Each staircase advances strictly
along its diagonal every other step. The joining pair of steps goes
from level zero through one to two, at a new position on one. The
last two steps go from level two through a new site on three to four.
Thus each piece is simple and successive pieces meet only at the join.
Interior sites have \(y-x\ge2\) in absolute grid coordinates.
For the other arm use the image under \((x,y)\mapsto(y-1,x-1)\)
with its own lengths. Interior sites there satisfy \(x-y\ge2\).
The center and its P sites occupy the central three diagonals and
avoid the outer H's by the explicit parity choices.

Join \(L_0\) to \(C_0\) through \((-a,1),(-a,0)\).
Join \(C_s\) to \(R_{k-1}\) through \((s+b,s),(s+b,s-2)\).
Use straight unit paths between successive listed points. The first
join has its interior at negative \(x\) on rows zero and one.
Left-arm interiors have \(y\ge2\), and right-arm interiors have
\(x\ge1\). The second join has interior at \(x\ge s\) on rows
\(s-2\) through \(s\), with the site \((s,s-1)\) avoided since
\(b\ge1\). The right-arm interiors have \(y\le s-3\) and the
left-arm interiors have \(x\le s-2\). Extend the initial tail
vertically up from \(L_{k-1}\) and the final tail down from \(R_0\).
These meet no earlier sites. This also works for \(k=1\).

## A local consequence of saturation

For the upper bound assume both tails have positive length and
suppose the score is \(4k\). Every H must have exactly two H neighbors
and two backbone P neighbors. Call this saturation. Every P next to
an H is then joined to it by the backbone. In particular two X's
cannot share a neighboring P, since they have no two-step spacing.
Two Y's cannot share two P's since that would make a backbone cycle.

Call an H straight when its two H neighbors are in opposite directions
and bent otherwise. For each middle segment Y–P–Y we claim the following.

* **If the chain turns at P**, both Y's are straight and have a common
  X neighbor at the other corner. Indeed that corner is occupied by
  saturation and cannot be a second common P. Now if one Y were bent,
  its two X neighbors would force an H at the opposite corner of
  their square, since they cannot share a P. This would give the
  common X a third H neighbor. For example put the P at \((0,0)\)
  and the Y's at \((-1,0),(0,1)\). The common X is \((-1,1)\).
  A bend at the first Y forces an X at \((-2,0)\) and another H
  at \((-2,1)\), giving the contradiction. Interchanging the Y's
  is symmetric.
* **If the chain goes straight at P**, both Y's are bent and each
  is a corner of an all-H unit square. Put them at \((-1,0),(1,0)\).
  Each must contact an X above or below. They cannot both contact
  X's above, since \((0,1)\) would then have to be H by saturation
  of those two X's and the prohibition on a common P. This H would
  require a backbone bond to the central P, whose two bonds are
  already used. The same holds below. Thus each uses just one vertical
  contact and an outward horizontal one. The two X neighbors of
  either Y force the opposite H corner as in the preceding case.

Every middle site belongs to at least one such segment. The two
types cannot be consecutive, since the shared Y would have to be
both straight and bent. All segments therefore have the same type.

## Why the last contact is impossible

If all segments go straight at P, all Y coordinates are equal
modulo two in each coordinate separately. Yet the opposite Y in
any of the forced unit squares differs in both coordinates modulo
two. All Y's are in the middle list, a contradiction.

If all segments turn at P, all Y's are straight and the middle
sequence advances repeatedly by a fixed diagonal vector. To see
this, normalize the first step to \((0,0),(1,0),(1,1)\) with
common X at \((0,1)\). At \((1,1)\) the other contact is \((2,1)\),
so the next P, if present, is \((1,2)\). Turning left to \((0,2)\)
would give the common X at \((0,1)\) a third H neighbor. The only
possibility is \((2,2)\), with common X at \((2,1)\). This repeats
up to translation and exchanging the axes.

Thus there are \(2k-1\) distinct common X's, each using both
contacts. The remaining X would have to touch both extreme Y's.
For \(k>1\) their distance is greater than two. For \(k=1\) the
only two common neighbors are the P and the X already used.
This contradiction completes the upper bound.

## Checks

[rails.py](rails.py) recognizes the family and outputs coordinates.
Run `python3 check_rails.py` to test 2,184 small spacing patterns and
500 random larger words. The test checks both physical feasibility
and the claimed contact path. It separately places the two Y's
around a P, chooses the two H neighbors of each and then the two
H neighbors of each adjacent X, assigning the remaining neighbors
as P. It rejects violations of local degrees, shared P restrictions
and forced four-edge backbone cycles. All 20 surviving partial
assignments satisfy the two implications used in the proof.

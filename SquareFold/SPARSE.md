# Three eighths with arbitrary H spacings of at least three steps

**Theorem.** Suppose every two successive H letters in a finite linear
square-lattice HP word are separated by at least two P letters.
There is a deterministic polynomial-time construction with score at least
\(3\,\mathrm{OPT}/8\), with no additive loss. The ends are free.
The P runs, including the two tails, have no upper bounds.
The construction is in [sparse.py](sparse.py).

## Parity and ends

Color H occurrences by the parity of their index. Write \(m\) for the
smaller color count, \(a\) for the larger. The square grid is bipartite
and a backbone step changes color. Every scored contact therefore has
one H of each color. At an internal site two distinct neighbors are used
by the chain. At a chain endpoint one additional neighbor is available.
Thus, writing \(h_i\) for the two counts and \(e_i\) for the number of
chain ends of color \(i\) that are H,
\[
 \mathrm{OPT}\le U=\min_i(2h_i+e_i)\le 2m+2.
\]
When \(a=m\), use \(U\le 2m+1\), since \(e_0+e_1\le2\).
Also \(\mathrm{OPT}\le am\).

There is nothing to prove for \(m=0\). For \(m=1\), one pair gives one
contact by the construction below. When \(a\ge2\), two contacts are
available from [the three-H construction](STRIP.md#three-h-sites).
Indeed every opposite-color pair in this family has odd distance
at least three along the chain. This handles \(m=1\) even for \(U=4\).

## Geometry of a list of pairs

Add two P's if the length is even and three otherwise, joining the word
in a circle. All circular H spacings are at least three, the new length
is even and the colors still alternate along the backbone. We may ignore
any subset of H's for the pairing. All residues, including those ignored,
are placed. Cutting out the added P's at the end preserves every contact
we will count.

Read the retained H list clockwise from a cut and counterclockwise from
the same cut. Choose pairs of opposite colors from the two readings,
each a subsequence. The readings must use disjoint initial arcs of the
circle. Thus in clockwise order the paired occurrences are
\(A_1,\ldots,A_q,B_q,\ldots,B_1\), interspersed with arbitrary other
residues. Each pair gives a horizontal rung. For every maximal run of
\(r\) pairs in which the A color is constant we obtain at least
\(\lfloor3r/2\rfloor\) contacts.

For the first pair use \((0,0),(1,0)\). Connect it below by a U with
two vertical legs of length \((J-1)/2\) and one horizontal edge, where
\(J\) is the odd number of steps along the outside arc. After the final
rung do the same above with the remaining arc. For transitions let the
current rung be \((0,0),(1,0)\) in local coordinates. Let \(d,e\) be
the two step distances to the next rung. They have equal parity.

* Within a constant-color run group pairs consecutively in twos.
  For a transition **inside a group** use the paths through the
  following points in order, interpolating unit steps. Put
  \(u=(d-2)/2,\ v=(e-2)/2\), both at least one.
  \[
  (0,0),(-u,0),(-u,1),(1,1)
  \qquad
  (1,0),(2+v,0),(2+v,1),(2,1).
  \]
  The new left H also contacts the old right H. Thus there are
  three contacts for the two rungs.
* For a transition **between groups** in a run use height \(b=4\).
  For a color change use height \(b=3\). Put \(u=(d-b)/2\) and
  \(v=(e-b)/2\). These are nonnegative integers. On the left go
  through \((0,0),(0,1),(-u,1),(-u,2),(0,2),(0,b)\).
  On the right use the reflection in \(x=1/2\) with \(v\) replacing
  \(u\). Omit zero steps.

The two lengths in each transition are exactly \(d,e\).
The second transition type uses only its two endpoints on each boundary
level. It separates successive transitions of the first type. Within
each level shared by the arms their intervals are strictly ordered.
The U connections also use only the endpoints at their boundary.
These facts prove self-avoidance. All the counted edges have H endpoints
and cannot be backbone edges by the spacing hypothesis. Every rung
contributes one and every full group one more. This extends the
two-arm construction in the separate note HPSquare/ZIP.md to arbitrary switches
of the chosen color.

## Even minority count

Let \(m=2k\), \(k\ge1\). If \(a>m\), choose \(k+1\) consecutive
occurrences of the larger color X in the circle of H's. Averaging
over the \(a\) starts, the \(k\) gaps between them contain on average
\(km/a<k\) occurrences of Y, since each Y belongs to exactly \(k\)
of the windows. Choose a window with at most \(k-1\) of them. At least
\(k+1\) Y's remain in the complementary arc. Match in reverse order.
The score \(\lfloor3(k+1)/2\rfloor\) is at least \(3(4k+2)/8\)
for either parity of \(k\).

For \(a=m\), inspect all windows of \(m\) H's in the circle. If one
has \(k+1\) or more of one color, the complementary half has at least
as many of the other color, and the preceding score works. Otherwise
every such window is balanced. Sliding one position proves the two
halves identical. Cut immediately before an X preceded by Y. Each half
then starts in X and ends in Y. Take the \(k\) X's of the first half
against the \(k\) Y's of the second half in reverse order. The final Y
of the first half and initial X of the second half are still available,
so add a pair of the opposite orientation. This pays
\(\lfloor3k/2\rfloor+1\ge3(4k+1)/8\), sufficient by the sharper
endpoint bound.

## Odd minority count

Let \(m=2k+1\), \(k\ge1\). Ignore \(a-m\) majority H's for the selection.
In the balanced circle of \(2m\) symbols some half has at least \(k+1\)
of one color. If \(k\) is odd, \(k+1\) pairs already give
\(3(k+1)/2=3(2m+2)/8\). If one half has at least \(k+2\) of one color
we also have enough. It remains to treat even \(k\ge2\), with every
half as balanced as possible.

We claim that one can pair \(k+1\) X's of one half with the Y's of
the other, and insert one reverse pair after either zero or one of
these pairs. X can be either color. Since \(k+1\) is odd, for any
split of the run into parts of lengths \(s,k+1-s\), the sum of
the two rounded-down scores equals the original rounded-down score.
The extra pair gives one, so we reach
\(\lfloor3(k+1)/2\rfloor+1\ge3(2m+2)/8\).

### Proof of the insertion claim

A cut has color X if the \(m\) symbols after it clockwise have a
majority of X. The other half has a majority of Y and is read backwards.
Suppose no proposed insertion works.

Every cut between distinct symbols has the color of its **following**
symbol. Otherwise the two symbols at the cut are a reverse pair before
all the majority pairs. In particular as the cut slides across a
maximal X run the majority changes from X to Y. The X count can only
decrease during this slide, and equals either \(k+1\) or \(k\).
Exactly one X leaves the window with a Y entering. Call this X the
pivot of its run. Equivalently the pivot positions are precisely the
positions whose symbols differ from their antipodes \(m\) places away.
Pivots correspond under the half turn and their colors swap.

If a singleton Y run precedes an X run whose pivot is last, cut
immediately before that pivot. The cut still has color X. The forward
reading begins X,Y. In reverse we pass the earlier X's of the run,
then see a single Y and then an X. Thus each side has an opposite
symbol available just after its first majority symbol. Both appear
within their halves, since no run has more than \(k+1\) symbols.
This allows insertion after one pair. The same argument cutting just
after a first-position pivot works when its run is followed by a
singleton. Consequently every singleton run has a previous run whose
pivot is not first and a next run whose pivot is not last.

Consider the intervals strictly between consecutive pivots. An interval
from an X pivot to a Y pivot has the form X*Y*. Its antipodal interval
has form Y*X*, but the interior symbols coincide pointwise, being
nonpivots. So each interval is empty or constant. Label it 0 if empty,
L if it extends the preceding pivot's run, R if it extends the following
one. Antipodes interchange L and R and preserve 0.

In this cyclic list any consecutive labels in
\(\{\mathrm L,0\}\times\{\mathrm R,0\}\) surround a singleton pivot.
The preceding label must be R and the following one L by the constraint
on the neighbors of a singleton. Applying this also at the antipodes,
any pair in \(\{\mathrm R,0\}\times\{\mathrm L,0\}\) must have L before
and R after.

Consecutive zeros are therefore impossible. If there is a zero,
by taking antipodes if needed there is an L,0. Its next label must be
L. The 0,L then forces R after it, but the resulting L,R has zero
before it, impossible. With no zeros, both letters occur by antipodal
symmetry, and every change forces the next change. Hence L and R
alternate throughout. Since pivot colors also alternate, every nonpivot
now has the same color. There is at least one nonpivot, and there are
equally many pivots of either color. This contradicts balance and proves
the claim.

## Algorithm and checks

The implementation tries all half cuts and both orientations. It indexes
unused symbols by the number of wanted symbols preceding them in that
reading. A common index permits insertion. It also tries the unbalanced
windows in the even case. Construct the highest certified list and
compare its actual fold with the three-H construction. Direct list copies
and scans cost at most \(O(n^3)\) elementary operations on \(O(\log n)\)
bit indices. Coordinate magnitudes are at most \(n+3\). All routines
are deterministic and use polynomial time also with bit costs.

Run `python3 check_sparse.py` in this directory. The script separately
tests the insertion assertion on the nearly balanced half windows and
checks physical walks against the endpoint and color-product upper bounds.
The proof uses no assumption about finite tests.

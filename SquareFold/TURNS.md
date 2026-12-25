# A double contact can turn through a three-step switch

Each selected center X is to have **two** contacts, both to Y sites
of the other index parity. We take successive partners on the same
arm at backbone distance two. The intervening residue and all other
unselected residues may be H or P. This gives a way to remove the
[old switch cost](CAPACITY.md#cost-of-using-a-single-in-place-of-a-double)
even for arbitrarily many switches at distance three.

## Theorem on arbitrary words

Pad the end of the linear word with two P's at even length, three
at odd length. Choose a parity for X. Read inward on two disjoint
arcs of the circle, clockwise on the left and counterclockwise on
the right. A group consists of one X on one arm and two Y's on
the other in reading order, with exactly two steps between them.
Require the following.

* The outside distance between the first X and the first Y and
  the inside distance between the final X and final second Y must
  each be at least three.
* Between groups with X on the same arm, advance at least four
  steps from X to X and at least two from the second Y to the
  next first Y. Both advances are even.
* If X changes arms, advance at least three on **each** arm.
  Both advances are odd.

Let \(M\) be the maximum number of such groups for either choice of
X parity. The algorithm [turns.py](turns.py) constructs a fold
scoring at least \(2M\), in \(O(n+h^2\log(h+1))\) time and
\(O(n+h^2)\) space on a word of length \(n\) with \(h\) H's.
Both ends are free. The theorem includes words containing adjacent
H's. The spacing rules apply only to the chosen groups.

## Geometry

Two states suffice. The final edge of the most recently completed
group joins X and the second Y. Put X at the origin. In the cases
described below we may need a reflection in the vertical axis to
normalize the positions.

* **H.** X is on the left arm, the second Y is at \((1,0)\).
  All rows above are empty, as is the ray to the right of Y.
* **V.** X is on the right arm, the second Y is at \((0,1)\).
  All rows above row one are empty and both rows zero and one
  are empty strictly to the right of the origin.

In particular V needs no free ray to the left of either site.
Reflection also exchanges the arms. The state starts at H and
toggles exactly when X changes arms.

For the first group start in normalized H. If the outside distance
to the first Y is \(2a+1\), use the path from X through
\[
          (-a,0),\quad(-a,-1),\quad(1,-1),\quad(1,0).
\]
Interpolate straight unit steps throughout this proof. The first
Y is at \((0,-1)\), so both contacts hold.

Write \(d\) for the advance to the new X, \(e\) for the advance
to the new first Y. Let \(R(t)\) be a rise of two rows using
\(t\) even steps with no incoming ray. It is straight for \(t=2\).
Otherwise take \((0,1),(-b,1),(-b,2),(0,2)\) with \(b=(t-2)/2\).
Let \(P(t)\) for odd \(t\ge3\) be the height-three rise through
\((0,1),(-b,1),(-b,2),(0,2),(0,3)\), now with \(b=(t-3)/2\).
Omit zero-length steps.

**H to H.** Use the [ordinary double](CAPACITY.md#drawing-a-list)
of height three. X advances by \(P(d-1)\), then steps right
to \((1,3)\). From the old Y at \((1,0)\) reach \((1,2)\) via
\((1+b,0),(1+b,1),(1,1)\) for \(b=(e-2)/2\), then go through
\((2,2),(2,3)\). The first Y is at \((1,2)\). The free Y ray
allows the initial excursion and the new Y ray remains free.

**H to V.** From X take \(P(e)\) to the first Y at \((0,3)\).
Go through \((0,4),(1,4)\) for the second Y. From the old Y
use \(P(d)\) reflected across \(x=1/2\) to the new X at \((1,3)\).
Both Y's touch it, and the two upper rows have no sites to its
right. This works even for \(d=e=3\).

For the two transitions out of V use an initial path on the lower
arm from X through
\[
                (a,0),\quad(a,1),\quad(1,1),\quad(1,2)
\]
with \(a\ge1\). Its length is \(2a+1\). On the upper arm the
rise \(R\) starts at the old Y at \((0,1)\).

**V to V.** Put \(a=(d-2)/2\) and finish the lower path at
\((1,3)\) by one more step to X. The upper arm uses \(R(e)\)
to reach the new first Y at \((0,3)\). Its next two steps are
\((0,4),(1,4)\), completing the two contacts and restoring V.

**V to H.** Put \(a=(e-1)/2\). The lower path reaches the
first Y at \((1,2)\), then goes through \((2,2),(2,3)\).
The upper path uses \(R(d-1)\) and a right step to X at
\((1,3)\). It uses no row-one sites other than the old Y.
This switch again allows \(d=e=3\).

In all four cases the two paths on the intermediate rows are
strictly ordered, the final contacts have the stated lengths,
and the unused region required for the next step is empty.
Old sites are avoided by the incoming promises. Contacts use
distinct sites between groups, and neither edge within a group
is covalent since both circular routes from X to either Y have
at least three steps. For the final odd cap of length \(2b+1\),
in H use a U through \((0,b),(1,b)\) to the final Y. In V
use the U through \((b,0),(b,1)\). This uses just the free
rays. Delete the padding to obtain the linear walk.

## Optimizing the groups

For each interval in the doubled circular H list store two maxima
by the arm carrying X, indexed by the first and last allowable
H ranks. Discard either endpoint, or take both endpoints as the
next X and first Y. The latter requires opposite parities, an
odd interval distance at least five, and an H two steps inward
from the Y endpoint. This ensures that stopping after this group
is possible. To continue with unchanged orientation, shrink each
boundary by at least four physical steps, counting the two steps
within the pair. For changed orientation shrink the X side by
at least three and the first Y side by at least five. Look up the
interior H rank interval by binary searches. Optimize by increasing
span. The first group must also pass the outside cap test.

These cases exhaust the possibilities. The geometry needs no
additional restriction on the chosen orientation sequence, so
the same interior value works from both states. Backtracking gives
the actual groups to draw. There are \(O(h^2)\) table entries,
each requiring only a bounded number of searches, and the paths
take linear time to emit.

## Consequences for the approximation problem

Take any selected sublist of H's with the following properties.

1. The X sites have pairwise backbone distances at least four.
2. The Y sites are partitioned into pairs at distance two.
3. Every X and Y have distance at least three.

In the circular selected list each Y pair is consecutive. Replace
each by one token, and take one token per X. Any nested opposite
matching of \(F\) pairs on this circle can be used directly for
\(2F\) contacts. The two steps within a Y pair are taken in the
appropriate direction of reading. The three hypotheses and the
padding imply every spacing condition. In particular the optimal
such matching doubles to the full [capacity objective](CAPACITY.md)
on this selection. That objective uses two copies of each X and
one of each Y, exactly the doubled token list. The
[scaling identity](ROUND.md#scaling-and-losses) proves equality.

**Seven-run corollary.** Suppose no HH occurs, all X spacings
are at least four and the full Y list can be partitioned into
pairs at distance two. If the circular list of H's has at most
seven runs per parity, [solve.best](solve.py) achieves three
eighths of optimum. In contrast to the earlier seven-run hypothesis,
opposite sites may now have distance three, with no limit on their
number. Arbitrarily many P's may occur between Y pairs.

Indeed apply the [rounding lemma and integer corrections](ROUND.md)
to the doubled list just described. They count matching tokens
only and do not depend on physical lengths. As in that proof,
restrict both H counts to the smaller count \(m\) before applying
the numerical bound. This cannot increase the run count and the
unrestricted matching is at least as large. The restriction need
not preserve the pairs because the geometric step uses the maximum
on the **full** list. For \(m\ge3\) the matching bound reaches
\(\lceil(6m+6)/8\rceil\). Use the unrestricted small cases for
\(m\le2\). The early exact three-arm return of the solver also
suffices.

## Checks

[check_turns.py](check_turns.py) examined 10,712 local transitions,
including the boundary rays. A separate enumeration of all legal
next triples agreed with 4,654 optimizer results. In 5,694 walks
the audit checked all 18,674 prescribed contact edges individually,
including 2,325 changes of orientation. On 800 paired inputs the
computed contact count agreed with the maximum capacity objective.
Of these, 700 had at most seven runs per color and also passed the
degree comparison. See [STATUS.md](STATUS.md#reproduction).

# Two contacts with arbitrary partner gaps and short center gaps

In a finite linear square HP word, select any H sites. Name the
selected sites of one index parity X and those of the other Y.
Use the following conditions on **original index distances**.

1. Consecutive X's in their list have distance two or at least six.
   Start a new component when the distance is at least eight. Each
   component has at most one gap of two.
2. X and Y have distance at least five. For an X in a component
   containing a two-step gap, require at least seven.

There is **no condition on Y spacings**. In particular both parities
can have arbitrarily many HPH occurrences. There may be unselected
H sites anywhere, including adjacent to selected ones.

**Matching theorem.** Form the circular list with two consecutive
tokens for each X and one for each Y. Every nested matching of
\(F\) opposite pairs on this list gives an injective unit-step
fold of the original word with at least \(F\) nonconsecutive H–H
contacts. The two ends are free. [carry.py](carry.py) constructs
this fold and optimizes an explicit count bound over selections
in quadratic time.

**Three-eighths corollary.** With \(x,y\) selected counts use
\(f(2x,y)\) from [S52](STRICT.md#rounding-and-application).
For an arbitrary input with [degree bound](SPARSE.md#parity-and-ends)
\(U\), any selection with \(8 f(2x,y)\ge3U\) suffices.

If the **whole** H list meets conditions 1 and 2, the three-eighths
guarantee holds for every length and both free ends apart from
the following possible exception. All these features would be
necessary at once.

* The counts are \(x=m+1,\ y=m\) with \(m\equiv2\bmod4\)
  and \(m\ge22\).
* Both ends are Y, and X has at least two distinct two-step gaps.
* The true optimum is \(2m+2\) and the maximum token matching has
  only \(3m/4+1/2\) pairs.

This leaves only a one-contact gap even in that case. In particular
the full-list theorem is unconditional for **equal counts**, all
tails and all orders of the two colors under conditions 1 and 2.

**Update.** [S57](SURROGATE.md) removes the exception using a
temporary duplicate partner in a second solver candidate.

## The list of groups

For a nonempty matching pad the word by eight or nine P's to make
an even circle. The seam has length at least nine. The resulting
cyclic X list still has the stated component property. In particular
any directed advance of two or six between two X's is within one
component, and an advance of four between distinct X's is impossible.
Indeed two successive gaps of two would be in one component.

Read the arms of the matching inward, one in each direction.
In a block of constant X arm with \(b\) matched pairs there are
at least \(\lceil b/2\rceil\) distinct X sites on that arm. Two
used copies of one X cannot straddle an arm boundary, since then
they would be paired with one another. Use the [S36 reassignment](PIVOT.md#reassigning-partners-in-a-nested-matching).
Take the first \(\lceil b/2\rceil\) distinct centers and the first
\(b\) Y's from the first used Y in reading order, passing through
any skipped Y's. These choices stay in the assigned arm intervals.
Give each center two successive partners, except for a final
singleton if \(b\) is odd. These will be called its nominal
partners. A single is always last in its block.

## Carrying a partner

Use the positions H, V and W from [S53](BRIDGE.md#interfaces),
with a weaker promise at H. In H the two sites are horizontal,
with the half-plane strictly above free. In V and W the old X
is at \((0,0)\), the last used Y at \((0,1)\), with X on the
right arm after reflection if necessary. V has all rows above
one free and the right rays free on rows zero and one. W allows
an obstruction up to row two and has all three right rays free.
In this proof H can occur only at the end of a block.

The following decisions specify the partners that actually score.
The moves realizing them are given below.

* Start a block with its nominal assignment. A double leaves V
  and a single H.
* In V a two-step X advance uses the last Y of the preceding group
  **again**, and the first nominal Y of the new group. Save the
  second nominal Y, if present, as pending. This leaves W.
  At a longer advance in V take the nominal assignment. A double
  leaves V and a single H.
* From W, a six-step X advance uses the pending Y and the new
  first nominal Y. Save the new second Y if present. This keeps
  W, with no limit on the number of repetitions.
* On an advance of at least eight from W, pass over the pending
  Y and use the nominal assignment. The actual advance to the
  first new Y is then at least **four**, since it includes a
  pending site. A double leaves V and a single H.
* A switch or final cap can always pass over the pending Y.

Before every within-block step from W there really is a pending
site. The previous nominal group was not a final singleton.
While W persists, all X advances since entry to W have length
six and the component already contains the two-step gap used
on entry. Therefore a further two-step advance from W is
impossible. A switch from W has at least seven steps on the
arm from the old X to the new Y by condition 2, regardless of
whether the last group was single. The other arm has at least
five. Each new group scores two edges at its own X if nominally
double, at least one if nominally single. Even a Y used twice
has different X neighbors.

## Coordinates for the drawing

Interpolate the following paths by unit steps. At each group let
\(d,e\) be the actual advances on the two arms to the new X
and first new Y. On a two-step advance the shared old Y is
already present. It is excluded from the new Y advance. Let
\(r\) be the gap to the second new Y, zero if there is none.
All unassigned residues are included in the given step counts.

**Opening.** For a single, use the ordinary lower U ending in H.
For a double of exterior length \(2a+1\) to the first Y and
\(r=2b\) to the second, go from X through
\[
              (0,-a),(-1,-a),(-1,0),(-b,0),(-b,1),(0,1).
\]
The first Y is at \((-1,0)\), and we have V. The opening X
may be on either arm by reflection.

**Ordinary advances from V.** For \(d=2\) use the [S53 short
move](BRIDGE.md#a-two-step-x-advance) from V, for every even
\(e\ge2\). It gives the shared contact and the contact to the
new first Y, with exactly the W clearance above. For \(d\ge6\)
use the [S36 V move](PIVOT.md#transition-rules) reflected to
these coordinates. Its only same-arm exception required \(d=4\).
For clarity the lower arm rises to \((1,h)\) via
\((a,0),(a,1),(1,1)\), \(a=(d-h+1)/2\). Here \(h=5\)
if \(e,r\ge4\), and \(h=3\) otherwise. The upper arm rises
from \((0,1)\) to \((0,h)\) with a left loop of width
\((e-h+1)/2\) on rows two and three. If \(r>0\) take a loop
to the left through \((1-r/2,h),(1-r/2,h+1),(1,h+1)\).
Whenever it needs positive width below its last row, the first
rise has left this ray free. This gives V on a double and H
on a single.

**Within a block from W.** Put
\[
 h=\begin{cases}
 2 & e=2,\\
 4 & e\ge4,\quad e=4\text{ or }d=6,\\
 6 & e\ge6,\ d\ge8.
 \end{cases}
\]
With \(a=(d-h+2)/2\ge2\), take X through
\((a,0),(a,1),(2,1),(2,h)\). The length is \(2a+h-2=d\).
From the old Y take \((1,1),(1,2)\). For \(h>2\) continue via
\[
               (1,3),(1-t,3),(1-t,4),(1,4),(1,h),
                 \qquad t=(e-h)/2.
\]
Thus the new Y at \((1,h)\) touches X at \((2,h)\) after exactly
\(e\) steps. The paths are disjoint since the upper path stays
in columns at most one, and on the old levels all new points
lie strictly to the right of column zero.

For \(d=6\) there are two new Y's. At \(r=2\) use
\((1,h+1),(2,h+1)\). For \(r=4+2z\) use
\[
        (1,h+1),(1-z,h+1),(1-z,h+2),(2,h+2),(2,h+1).
\]
The loop lies entirely above the old obstruction. It takes
\(r\) steps and gives the second contact and the W promise.

For \(d\ge8\) we know \(e\ge4\). Row \(h\) is clear to the
left of the first Y, since \(h=4\) requires \(e=4\) here, and
otherwise \(h=6\). For a double finish via
\((2-r/2,h),(2-r/2,h+1),(2,h+1)\) to recover V.
A single already gives H.

**Switches.** From H use [the ordinary switch](PIVOT.md#transition-rules)
of height three with the new X on the left. For a double turn
the Y arm above X on the empty outer ray. This gives V.

From V or W, use \(b=0\) or \(1\), respectively, and
\(h=4+b\). Now \(d\ge3+2b,\ e\ge5+2b\) are odd.
The old X arm goes via
\[
        (a,0),(a,1),(1+b,1),(1+b,h),\qquad a=(e-3)/2\ge1+b.
\]
This is the first new Y. From the old Y go through
\((b,1),(b,1+b)\) and then rise three by the left loop
of width \((d-2b-3)/2\) on the first two rows of the rise.
End at \((b,h)\), the new X. This loop is above all possible
old obstructions. The two sites at level \(h\) have clear
outer rays. A single gives H. For a double take the Y arm via
\((b+r/2,h),(b+r/2,h+1),(b,h+1)\) for the new V after
horizontal reflection.

**Cap.** Use the upward U at H and the rightward U at V or W.
Each remaining arc has odd length at least three, and any
pending Y is included on this arc. The moves use only regions
proved clear, so induction gives a simple unit-step cycle.
Deleting the padding yields a linear walk without losing the
claimed contacts. Every edge counted has opposite selected
endpoints at backbone distance at least five.

## Optimizing over selections

For either parity choice, scan H sites in increasing order.
For each number of selected X sites store the largest number of
Y sites, keeping separate records for the last end within seven
positions and the following four tags.

* Y records a last Y.
* X is a component without a short gap and allowed to acquire one.
* B is such a component beginning five steps after Y, so cannot
  acquire a short gap.
* T is a component already containing its short gap.

One may skip or take the current H. Forget the end and tag at
distance eight. A Y can follow Y freely and must be at least
five after an X, seven after T. A fresh X after Y requires five,
starting B at exactly five. For X after X, forbid four, keep
the tag at six, and permit two only from tag X, creating T.
These are all the necessary tests. A selected Y cannot intervene
in an X component since that would require at least ten steps.
Its nearest neighbors suffice to enforce the boundary distances.

The integer bound \(f\) is monotone in each argument by S52,
so keeping just the largest Y count at fixed state is valid.
Choose a selection maximizing \(f(2x,y)\), breaking ties by
larger \(x+y\), and compute the actual maximum token matching by
the [circular interval recursion](CAPACITY.md#from-tokens-to-groups).
Both optimizations take \(O(n^2)\) time and space. In particular
an eligible full H list is chosen intact. The exact three-arm
early return in [solve.best](solve.py) suffices independently.

## Endpoints and rounding

We can assume \(m\ge19\) for the full-list claim by [S14](CHAIN.md)
since there is no HH. For smaller counts the earlier results
also apply. The degree bound is at most \(2m+2\), improved to
\(2m+1\) for equal counts. S52 gives the following strict
bounds, reducing counts for the numerical estimate by monotonicity.
\[
\begin{array}{c|c}
 (x,y) & F\text{ is strictly greater than}\\ \hline
 (m,m)       &3m/4+m/(8m-4)\\
 (m+1,m)     &3m/4+3m/(8m+4)\\
 (\ge m+2,m) &3m/4+5m/(8m+12)\\
 (m,\ge m+1) &3m/4+1-3m/(8m-4)
\end{array}
\]
The last two corrections exceed \(1/2\), so the strict bound
and integrality suffice in every residue. In the second row the
correction exceeds \(1/4\), sufficient except at \(m=2\bmod4\)
and two Y endpoints. In the first row the correction is positive,
sufficient except at \(m=1\bmod4\) with opposite H endpoints.

For the latter case \(m=4k+1\), omit both endpoints from the
selection and draw on the original even circle, with no padding.
This allows the [closing edge](JOINED.md) to score one additional
contact. Here are the clearance details. Across the seam a gap
between X sites has length at least \(2+1+5=8\), since the two
deleted endpoints have opposite colors. The cross-seam opposite
gap is at least \(2+1+2=5\). Equality at five requires that
the remaining X is two steps from the deleted X. Its component
can have no other two-step gap. Thus the remaining X in this
case is in a component without a two-step gap. The distance-seven
condition on components with such a gap is preserved. All other
moves and the noncovalence proof remain valid. The two counts
are now \(4k,4k\), so the token matching gives at least \(3k+1\).
Opening the circle gives at least \(3k+2\), enough at \(2m+1\).

Finally take \(x=m+1,y=m=4k+2\) and two Y endpoints. The second
row gives \(3k+2\), enough unless the score optimum is \(2m+2\).
At equality both colors saturate every available contact direction.
Each endpoint Y has three X neighbors. The middle X among these
three directions shares a second common neighbor with each
flanking X. Those two common neighbors are occupied by saturation.
If both were H, the middle X would have three contacts despite
being internal. Thus at least one is P, bonded to both X sites
by saturation. They form a two-step X gap. Each endpoint requires
a different gap since the two common neighbors of those X sites
are precisely that P and the Y endpoint. This proves the claimed
necessary conditions for an exception.

## Verification

Run `python3 check_carry.py` and `python3 audit_carry.py`.
The first checks 38,325 transitions for lengths, free regions,
injectivity and contact edges. It independently recounts 94,227
claimed edges on 5,996 walks, including 15,514 W continuations.
The second checks 39,936 rounding comparisons and all 131,072
length-16 word and parity choices against independent subset
maximization. It tests 360 additional unpadded endpoint drawings
with the tight five-step seam, including 11,729 inner edges.
These finite checks complement the general proofs. External
review and formal verification remain outstanding.

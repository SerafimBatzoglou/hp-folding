# Two contacts at a two-step center gap

**Update.** [S64](PAIRED.md) removes the extra X–Y spacing in
condition 3 and allows one X omission for all counts and endpoints.

We use both parity lists of a linear square HP word. Call the
selected sites of one parity X, those of the other Y. An X site
will be the center of two contacts. The assumptions in this
section concern only selected sites. All other residues are
included at their original indices in the actual drawing.

1. No two selected sites are consecutive on the chain.
2. Partition the selected Y's into disjoint pairs two indices apart.
3. In the ordered list of X's start a new component at each gap
   of at least six. A component can contain **one** gap of two
   and arbitrarily many gaps of four. If it contains a gap of two,
   every X in it must have distance at least five from every
   selected Y. For all other components the usual distance of
   three suffices.

Run the test also after exchanging the choice of parities. A word
may have HPH on both colors. Allowing many isolated X pairs along
with many isolated single X's can violate the excess condition of
[S42](EXCESS.md) by a linear amount.

**Theorem.** Replace each pair of selected Y's by one token S and
each selected X by one token X, retaining the circular order.
For **any** nested matching of \(F\) X–S pairs we can draw
\(2F\) distinct nonconsecutive H contacts. With \(x\) selected X's
and \(b\) pairs of selected Y's, [bridge.py](bridge.py) guarantees
at least
\[
                       2 f(x,b)
\]
where \(f\) is the integer bound of [S52](STRICT.md). The
algorithm maximizes this count guarantee over all eligible
selections in quadratic time, then takes a maximum nested matching
on its chosen list. Thus **any selection** with
\(16 f(x,b)\ge3U\), where \(U\) is the original
[degree bound](SPARSE.md#parity-and-ends), suffices for three eighths.

**Full-list corollary.** If the three assumptions hold for the
entire H list, the three-eighths result holds at every length and
for all counts and end conditions. This extends the paired-partner
case of [S35](BALANCE_ENDS.md) to centers with two-step gaps.
With equal even counts, it even suffices to meet the assumptions
after discarding **one X** and retaining all Y's.

## Interfaces

Append six or seven P's to make an even circle, preserving index
parity. The padding separates the outer sites by at least seven
steps across the seam. A Y pair occupies consecutive positions of
the selected H list, since a selected X between them would violate
assumption 1. Expand the matching into inward groups, one X on
one arm, two Y's on the other, at distance two from each other.
Call them first Y and mate in the inward reading. The arm of X
can change between groups. In each group the two claimed contacts
will be incident to its X.

We use the two interfaces of [S29](TURNS.md#geometry) and one
extra interface. Translate and reflect to these coordinates at
each group.

* H has the center at \((0,0)\) on the left arm and the last Y
  at \((1,0)\) on the right. All higher rows and the rightward
  ray past the last Y are free.
* V has the center at \((0,0)\) on the right arm and the last Y
  at \((0,1)\). Rows above one and the positive horizontal rays
  of rows zero and one are free.
* W has the same positions and arm order as V. Rows above two
  and the positive horizontal rays of rows zero, one and two
  are free. At W the last Y is the **first** Y of its group.
  Its mate has not yet been drawn. At H and V both have been drawn.

The opening is the [two-contact U](TURNS.md#geometry), reaching H.
From H or V use the S29 moves unchanged on every switch and whenever
the X advance is at least four. These give both contacts to the
new X and end in the same interface on an ordinary advance, or
exchange H and V on a switch.

Below, interpolate axis-aligned paths by unit steps. Write \(d\)
for the actual advance to the new X. Without a switch, \(e\) is
the even distance from the preceding **nominal mate** to the
new first Y, whether or not the mate has been reached yet. On a
switch, \(e\) is the actual odd advance from the old X to the
new first Y.

## A two-step X advance

For \(d=2\) from H, take X straight up to \((0,2)\). Put
\(t=(e-2)/2\). Reach the first Y by
\[
             (1,0),(1,1),(1+t,1),(1+t,2),(1,2)
\]
and finish through \((1,3),(0,3)\). Both new partners touch X.
The left rays on levels two and three are free. This is V after
reflection.

For \(d=2\) from V, take X through \((1,0),(1,1)\).
It now touches the **old last Y** at \((0,1)\). Reach the new
first Y at \((1,2)\), giving X its second contact. For \(e=2\)
use \((0,2),(1,2)\). For \(e=4+2t\) use
\[
             (0,1),(0,2),(-t,2),(-t,3),(1,3),(1,2).
\]
The upper excursion may occupy the site immediately above the
new Y. This is precisely the extra row allowed at W. Both paths
leave the required rightward rays free. Stop here, keeping the
mate pending.

## Carrying or clearing the pending mate

At W the most recent X belongs to a component containing a
two-step gap already used in this reading. Indeed this holds
on entering W and remains true on the four-step move below.
A further advance within that component cannot be two. It cannot
reuse the same gap, and no other two-step gap is present. A jump
of four also remains in that component. A switch out of W has
\(d\ge5\), since the pending mate adds two to the odd distance
to the new center, and \(e\ge5\) by condition 3. The padding
preserves all these statements across the seam.

**Four more steps on X.** Take X through
\((2,0),(2,2)\). From \((0,1)\) go through \((1,1),(1,2)\),
the latter being the pending mate. This supplies one contact.
For \(e=2\) continue through \((1,3),(2,3)\).
For \(e=4+2t\) continue from the mate via
\[
               (1,3),(1-t,3),(1-t,4),(2,4),(2,3).
\]
Now the new first Y supplies the other contact. The two upper
excursion rows are above the old obstruction. Both new rays and
the extra ray at level four are free to the right. We have W
again, with the new mate pending. This can repeat arbitrarily.

**At least six more steps on X.** Here \(a=(d-2)/2\ge2\) and
\(t=(e-2)/2\ge0\). Use
\[
 \begin{array}{ll}
 X & (0,0),(a,0),(a,1),(2,1),(2,4),\\
 Y & (0,1),(1,1),(1,3),(1-t,3),(1-t,4),(1,4),(1,5),(2,5).
 \end{array}
\]
The pending mate at \((1,2)\) is passed over for scoring. The
upper path reaches the new first Y at \((1,4)\) after \(e+2\)
steps, then gives the mate at \((2,5)\). Both touch X. This
restores V, with free rightward rays on levels four and five.

**Switch.** Put \(a=(e-1)/2\ge2,\ t=(d-5)/2\ge0\). Use
\[
 \begin{array}{ll}
 X & (0,1),(1,1),(1,3),(1-t,3),(1-t,4),(2,4),\\
 Y & (0,0),(a,0),(a,1),(2,1),(2,3),(3,3),(3,4).
 \end{array}
\]
Again pass the pending mate at \((1,2)\). The upper path has
length \(5+2t=d\), and the lower one reaches the first Y at
\((2,3)\) after \(2a+1=e\) steps. Both partners touch X.
The rightward ray beyond \((3,4)\) is clear, restoring H.

In each case the low path and the upper path are disjoint.
On the old occupied levels they use only guaranteed free rays,
and the only excursions into nonpositive columns are above these
levels. To close, use the upward U at H or the horizontal U on
the empty rays of rows zero and one at V or W. At W the remaining
interval includes the pending mate. Every interval is drawn with
its prescribed length, so all skipped sites are included. Removing
the padding leaves an injective unit-step walk. No contact can be
covalent by assumption 1. Each new group contributes two distinct
edges at its own X, even where the last Y of one group has an
additional contact with the next center.

## Selecting the sites

Fix the parity of X. Scan possible tokens in order of their start.
At an H site of parity X the token is just the site. At the other
parity a token is available if the site two steps later is also H.
It contains those two sites. At most one choice is available at
each start, and we may always skip it.

Retain the maximum number of Y pairs for each count of X's,
last end within the previous five positions, and one of these tags.

* S means the last token was a Y pair.
* X means the current X component has no two-step gap and can
  still acquire one.
* B means no two-step gap, but the component began three steps
  after a Y so a two-step gap is forbidden.
* T means the current component already has a two-step gap.

At distance at least six forget all tags and the precise end.
Reject a new start less than two after the previous end.
Taking S is otherwise permitted except three after T. Taking X
after S starts B at distance three and X otherwise. Taking X
after X, B or T keeps the tag at four, and at two is allowed
only from X, creating T. A fresh X starts with tag X. These
rules check all the assumptions. A component with consecutive
X gaps at most four cannot contain an intervening selected Y,
by nonadjacency, and the closest outside Y's suffice to test
its ends. The integer bound \(f\) is nondecreasing in both
counts by [S52](STRICT.md#rounding-and-application), so retaining
only the largest partner count is safe.

Trace back a selection maximizing \(f\) and run the circular
interval recursion for the actual maximum nested matching.
Both tables use \(O(n^2)\) time and space on word-size indices.
The candidate in [solve.best](solve.py) tries both parities.

## Rounding the full-list corollary

For \(m\le16\) use [S16](UNIVERSAL.md). Otherwise let \(m\)
be the smaller H count. There are \(x\) centers and \(b=y/2\)
pairs, since the Y count \(y\) is even. Take the following
counts, possibly reducing them for the inequality only.
By S52 with \(A\) the larger and \(B\) the smaller, we get
\[
                         2F>2B-\frac{B(B-1)}{A-1}.
\]

* For \(x=y=m\) one can even use \(A=m-1,\ B=m/2\).
  The right side is \(3m/4\). The degree bound is at most
  \(2m+1\) since each parity has \(m\) H's and there are two
  endpoints. For even \(m\) the next integer above \(3m/4\)
  suffices.
* For \(x>y=m\) use \(A=m+1,\ B=m/2\), giving \(3m/4+1/2\).
  Strict improvement suffices for both even residues of \(m\)
  at the degree bound \(2m+2\).
* For \(x=m<y\) with \(m\) odd use \(A=m,\ B=(m+1)/2\),
  giving \(3m/4+3/4\). For \(m\) even use \(B=m/2+1\)
  giving \(3m/4+5/4-3/(4(m-1))>3m/4+1\).
  In both cases the next higher integer suffices at \(2m+2\).

This proves the full three eighths, including the balanced
one-discard assertion. The early return of the combined solver
on its three-arm family is exact.

## Checks

Run `python3 check_bridge.py` and `python3 audit_bridge.py`.
The first checks 12,559 local transitions for input and output
clearances, lengths, collisions and contacts. It also checks
29,952 integer comparisons and independently counts 359,092
claimed contacts on 100,606 walks. These include 9,331 entries
into W, 36,680 continuations, 1,727 endings in W and both ways
of leaving it. The other program compares site selection with
an all-subsets calculation on all 65,536 length-15 words and
parity choices and checks S52 separately. These are computational
audits of the proofs, pending external review and formal verification.

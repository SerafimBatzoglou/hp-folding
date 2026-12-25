# Turning the double contact with arbitrary distances between partners

**Square HP theorem.** Suppose the linear word has no consecutive H's.
Call the H's of one index parity X and the others Y. Assume that

* all X sites are at least four indices apart, and
* every Y has another Y two indices away.

Then [the solver](solve.py) gives at least \(3/8\) of the optimum,
with no additive term. Both ends are free. Either parity can serve
as X. In particular Y clusters of odd size can occur together with
arbitrarily many X-Y spacings of three. This removes the extra
restriction on one or the other of these features in
[the previous theorem](BALANCE_ENDS.md).

## A quantitative statement on arbitrary inputs

Select H sites, with no two consecutive, from a word of length \(n\).
Require only that selected X sites have spacings at least four.
All counts, except the physical contact score, refer to selected
sites and original **linear** index distances. Write

* \(I\) for the number of Y sites with no other Y two indices away,
* \(C\) for the number of X pairs four indices apart,
* \(J\) for the number of Y sites with an X exactly three indices
  before and another X exactly three indices after.

Put two tokens at each selected X and one at each selected Y.
On their circle in sequence order let \(F\) be the largest number
of opposite pairs in nested order, meaning that the used tokens
read \(i_1,\ldots,i_F,j_F,\ldots,j_1\) from some cut, with pairs
\(i_s,j_s\). The algorithm [pivot.py](pivot.py) constructs a fold
scoring at least
\[
                         F-\min(I,C+J).                       \tag{1}
\]
Its time and space are \(O(n+h^2)\) for \(h\) selected sites.
It draws all residues, even if unselected H's are consecutive.

For the square HP theorem take every H. Here \(I=0\). The numerical
argument of [the circle theorem](BALANCE.md#consequences-for-square-hp)
and [the free-end proof](BALANCE_ENDS.md) now applies verbatim.
For clarity, if \(m>0\) is the smaller parity count, then \(F>3m/4\)
and the degree upper bound is \(2m+2\). The earlier rounding
arguments use only attainment of the full \(F\) until the endpoint
obstruction. That obstruction uses absence of HH and X spacings of
two, and in the equal-count case uses a Y two steps from the endpoint
Y. All hold here. For \(m=0\) the optimum is zero. The solver tries
both orientations of the parity choice, keeping the entire list
whenever eligible, unless it has already returned the exact
[three-arm construction](THREE_ARMS.md) on its specified family.

## Reassigning partners in a nested matching

Use the [cyclic interval recursion](CAPACITY.md#from-tokens-to-groups).
If \(F=0\) output a straight walk. Otherwise merge the two used copies
of any single X into one group. They are on the same arm, since
consecutive used tokens on opposite arms would be paired to each
other. Arms are read inward, one clockwise and the other
counterclockwise. The orientation of a group records the arm of X.

In each maximal block of constant orientation with \(k\) pairs, take
the first \(\lceil k/2\rceil\) distinct centers used in this block.
On the opposite arm take the first \(k\) selected Y's starting at
the first used Y, **including** any selected Y's skipped by the
matching. Both lists stay within the original arm intervals. Assign
two partners to each center, except for one at the end if \(k\) is
odd. In particular a change of orientation into a single partner
can only start a block having one pair in total.

Append four P's to the original word at even length, five at odd
length. This makes an even circle with seam distances at least five.
An advance between groups is measured along the corresponding arm.
Let \(d\) be the advance to the next X, \(e\) that to its first Y,
and \(r\) the gap to its second Y, taken as zero for a single.
Without a change of orientation \(d,e\) are even with \(d\ge4\),
\(e\ge2\). On a change both are odd and at least three. A positive
\(r\) is even.

## Three possible positions of the last contact

Use coordinates with the arm holding the current X on the left.
Reflect horizontally whenever necessary to exchange the arms.
The last partner is called Y here. The interface consists of the
following two sites and free regions.

| State | X | Y | Empty region |
|---|---|---|---|
| H | \((0,0)\) | \((1,0)\) | All rows above row zero |
| V | \((0,0)\) | \((0,1)\) | Above row one and strictly left on rows zero and one |
| R | \((0,1)\) | \((0,0)\) | Above row one and strictly right on rows zero and one |

R is used only at the end of a one-pair block. It can only be
followed by a switch or the final cap.

Interpolate every segment below by unit steps. For the first group,
let the exterior distance from X to the first Y be \(2a+1\ge3\).
Begin at X at the origin. For one partner use
\((0,-a),(1,-a),(1,0)\). For two use
\[
                (-a,0),(-a,-1),(r/2,-1),(r/2,0),(1,0).
\]
The first Y is then at \((0,-1)\). Both openings give H.

For each new group reflect so the **new** X arm is on the left.
In H this puts its starting site at the origin. From V on a
switch this places the free rays on the right. From R on a switch
it places them on the left.

The following paths start at the origin unless translated.

* A rise \(P_h(t)\) of height \(h=2,3,4\) using \(t\ge h\) steps
  of the same parity goes through
  \((0,1),(-b,1),(-b,2),(0,2),(0,h)\), \(b=(t-h)/2\).
  A right rise uses the horizontal reflection of this path.
* A lower path \(L_h^s(t)\), for \(s=\pm1\), ends at \((s,h)\)
  via \((sa,0),(sa,1),(s,1)\), where \(a=(t-h+1)/2\ge1\)
  is integral. Its length is \(a+1+(a-1)+(h-1)=t\).
* For a **finish**, X and first Y are at \((u,v),(u+1,v)\) on
  the top row. Stop in H for a single. Otherwise continue the Y
  arm through \((u+r/2,v),(u+r/2,v+1),(u,v+1)\). This uses
  \(r\) steps and gives V. When \(r>2\) this needs the right ray
  beyond the first Y vacant. On every double using this finish
  the row to the left of X is empty.

## Transition rules

Before routing, replace a double by a single with \(e\) increased
by \(r\) and \(r\) reset to zero in precisely these two cases.

1. Incoming V, \(d=4\), and \(e,r\ge4\).
2. Incoming R and \(d=3\).

This keeps the last Y in place in the sequence and omits only
the claim for the first Y. The following rules use the adjusted
values.

**From H.** On a switch use left and right rises of height three
with lengths \(d,e\) above the respective sites, then finish.
Without a switch and with \(e\ge4\) do the same at height four.
For a single with \(e=2\) use height two. The rises lie on
disjoint sides of the gap. At heights three and four only the
endpoints use the top row.

For a double with \(e=2\) use \(P_3(d-1)\) followed by a right
step to X at \((1,3)\). Reach the first Y straight up at \((1,2)\).
Continue through \((b,2),(b,3),(2,3)\) where \(b=1+r/2\).
This last part has length \(r\). Both Y's touch X and the result
is H.

**From V on a switch.** The arm to X starts at \((0,1)\), the
other at \((0,0)\). For a single with \(e\ge5\) take \(P_3(d)\)
from the upper site and \(L_4^+(e)\) from the lower one, ending
in H. Otherwise take \(P_2(d-1)\) from the upper site followed
by a right step to \((1,3)\), and \(L_2^+(e)\) to \((1,2)\).
A single now has \(e=3\) and gives R. For a double continue to
\((b,2),(b,3),(2,3)\) as above, giving H. In each case the lower
path uses the free right rays and the upper rise stays in columns
at most zero. In R there is no site farther right on rows two or
three.

**From V without a switch, or R on a switch.** Now the arm to X
starts at the origin, with both left rays free. The other arm starts
at \((0,1)\). For V use \(L_3^-(d)\) and a right rise of height
two and length \(e\), then finish. When \(r,e\ge4\) instead use
\(L_5^-(d)\) and a right rise of height four. The exception rule
ensures \(d\ge6\) then. This higher rise frees the right ray
required for the longer finish. At the smaller height either the
rise is straight or no such ray is needed.

For R and a double use \(L_4^-(d)\) with a right rise of height
three and length \(e\), then finish. Here \(d\ge5\). For R and
a single use \(L_2^-(d)\) and a right rise of height two and length
\(e-1\) followed by one step left to \((-1,3)\). This puts X at
\((-1,2)\) and gives V. Throughout, the lower path stays in
negative columns after departure and the upper rise in nonnegative
columns. Above row one the lower path uses only column \(-1\),
so the new left rays in V are free.

Finally join the last contact by the remaining odd length \(2a+1\)
using a U of depth \(a\) on the empty side. This is upwards in H,
to the left in V and to the right in R. The nested arm order draws
each index exactly once, and the free regions ensure disjointness.
Delete the padding. The retained backbone is an injective unit-step
walk. Every promised pair consists of original selected sites at
index distance greater than one.

## Counting omitted contacts

In case 1 charge the X pair at distance four. The two X's cannot
straddle the seam and no such pair is charged twice. Also charge
the first Y of this double. Its preceding and following selected
Y's in arm order are at distances \(e,r\ge4\), since within the
block the Y's were chosen consecutively. Thus it is isolated.

In case 2 charge the Y that ended the preceding one-pair block.
It was reached by a switch of advance three from an X on its arm.
The next X is again three steps away on that arm. Neither advance
can cross the seam. This Y counts in \(J\) and is isolated since
a Y two steps away would be consecutive to one of those X's.

All Y charges are distinct. In particular the Y of a one-pair
block cannot also be the first Y of a double. The omissions
therefore number at most \(I\) and at most \(C+J\), proving (1).
Reassignment and drawing take linear time after the quadratic
matching computation.

## Reproduction

[check_pivot.py](check_pivot.py) checked 41,160 local moves through
length 41 per advance, including the free regions on entry and
exit. It independently optimized token counts and checked 107,094
specified contacts on 25,132 drawings, including all eligible
orientations through six gaps from two to six and 2,400 larger
examples. Both omission rules fired, 897 and 192 times respectively.
The complete solver passed all 65,520 comparisons through length 15
with exact optima. See [STATUS.md](STATUS.md#reproduction).

# Two contacts at a selected H and one at its partners

Fix **any** subset of H sites with no two consecutive indices in the
linear input. Call the selected sites of one index parity X and the
others Y. Form a circular binary list in sequence order, with **two**
consecutive copies of each X and one of each Y. Let \(F\) be the
largest number of opposite-color pairs with distinct tokens that,
starting at some cut, appear in order
\[
       i_1,i_2,\ldots,i_F,j_F,\ldots,j_2,j_1
\]
after erasing unused tokens. The pairs are \(i_k,j_k\).
Either color can be on either arm, even within a single matching.

Count the following in the original **linear** list of selected sites.

* \(A\) counts X pairs at index distance two.
* \(B\) counts opposite pairs at index distance three.
* \(C\) counts X pairs at index distance four.
* \(D\) counts Y sites with no other Y at index distance two.

**Theorem.** There is an explicit polynomial-time fold of the original
input with score at least
\[
                  F-A-B-\min(C,D).
\]
The code [capacity.py](capacity.py) takes quadratic time and space
in the number of selected sites plus linear time for the drawing.
The standard solver tries both choices of X after keeping just the
first H of each H block. The theorem also holds for the full H list
whenever there is no HH.

In particular, the full matching score is attainable when X spacings
are at least four, odd distances between selected sites are at least
five, and either X spacings are at least six or every Y is in a
short-spacing Y cluster of size at least two. This includes long lists
of repeated HPH gaps paired with arbitrarily many widely spaced H's
of the other color. It avoids the fixed-arm obstruction in
[MIXED.md](MIXED.md) by consuming the arms at different rates and
letting their colors change.

## From tokens to groups

For each circular interval of the token list compute the maximum by
discarding either endpoint or matching the two endpoints if opposite
and then recursing inside. An empty or singleton interval gives zero.
These options are exhaustive by nesting. Take the best whole-circle
cut and trace back the choices. Two used copies of the same X must
be on the same arm. Otherwise they are adjacent in the cyclic list of
used tokens across one of the two arm boundaries, so they are paired
with each other, which is impossible. Merge copies of the same X into
one group of one X and one or two Y's. The order on each arm is from
the outside in. An orientation specifies which arm holds X.

Pad the word at the end with four P's for even length and five for
odd length, making a circle of even length \(n\). Every directed gap
between distinct selected sites is at least two, and any crossing
the pad is at least five. Use clockwise on the left arm and
counterclockwise on the right.

Keep every X at its original group. Within each maximal consecutive
list of groups of fixed orientation, begin with its first assigned Y
and take **consecutive** Y's in that arm's reading direction, one or
two for each group. We specify below when to take only one of the
two. No group takes more than originally requested. Hence every new
Y in the list lies between its original first and last Y, inclusive.
This preserves the disjoint arm intervals, the order at orientation
changes, and the nesting. Intermediate unused sites remain on the
chain, regardless of type.

## Drawing a list

Use the empty half-plane above the current horizontal contact,
translated to \((0,0),(1,0)\). Track whether the two outward rays
on its row are clear. Only a ray known to be clear may be used.
Reflection in \(x=1/2\) and arm exchange let us describe a new
group with X on the left. Label a two-Y group in reading order
\(Y_1,Y_2\). The new contact maintained for the next step always
uses the last Y.

For the first single group, connect the endpoints below the contact
by a U of depth \((t-1)/2\), where \(t\) is the outside arc length,
odd and at least three. Both rays are clear. For a first double,
let \(t\) be the outside distance from X to \(Y_1\) and let \(r\)
be the distance on to \(Y_2\). With \(a=(t-1)/2\), draw in this order
\[
 (0,0),(-a,0),(-a,-1),(0,-1),(r/2,-1),(r/2,0),(1,0).
\]
All lists of points in this proof represent straight unit steps
between successive points, with zero-length segments omitted.
Here \(Y_1=(0,-1)\) and \(Y_2=(1,0)\) both touch X. The Y ray
is clear precisely when \(r=2\). The X ray is occupied.

For each later group let \(d,e\) denote the travel distances from
the preceding contact along the new X arm and the new Y arm
respectively, the latter ending at the first new Y. Both are odd
at an orientation change and even otherwise. Use the following
individual paths and their reflections, as in [strip.py](strip.py).

* A rise of height \(h=3\) or \(4\), length \(s\ge h\) of the same
  parity, goes via
  \((0,1),(-b,1),(-b,2),(0,2),(0,h)\) with \(b=(s-h)/2\).
  Only its endpoint is on the final row.
* A rise of height two and even length \(s\) goes straight for
  \(s=2\). For longer lengths use \(b=(s-2)/2\). With a clear ray go
  via \((-b,0),(-b,1),(0,1),(0,2)\), leaving the top ray clear.
  Otherwise go via \((0,1),(-b,1),(-b,2),(0,2)\), blocking it.

A single uses two rises of height three at an orientation change,
four if both lengths are even and at least four, and two otherwise.
They lie in disjoint columns of the two half-planes and give one
contact. In particular, an incoming clear Y ray stays clear, as
does the outgoing Y ray after an orientation change or \(e=2\).

To draw a double, first reach \((0,H)\) on the left in \(d-1\)
steps and \(Y_1=(1,H-1)\) on the right in \(e\) steps.

1. For odd \(d\ge5\), take \(H=4\), using rises of heights four
   and three.
2. For even \(d\ge4\) with \(e=2\) or a clear incoming Y ray, take
   \(H=3\), using rises of heights three and two.
3. For even \(d\ge6\) with \(e\ge4\) and a blocked incoming Y ray,
   take \(H=5\). Use a rise of height four of length \(d-2\)
   followed by a unit rise on the left, and a rise of height four
   on the right.

In each case the right ray is clear at \(Y_1\), and the previous
left path has stayed in \(x\le0\). Step right to \(X=(1,H)\).
From \(Y_1\) use
\[
          (1+r/2,H-1),(1+r/2,H),(2,H)
\]
where \(r\) is the even distance to \(Y_2\). This takes \(r\) steps,
creates both contacts, and leaves the right ray clear exactly for
\(r=2\). The left ray is blocked. All paths respect the old
occupancy invariant and leave the new upper half-plane empty.

Close the final arc by a U above the last contact, again of odd
length at least three. Delete the pad. All specified contacts are
distinct and noncovalent, and either end is free. If the matching
is empty, a straight walk suffices.

## Cost of using a single in place of a double

Use a double whenever requested and one of the three constructions
is available. The first group never loses a contact. At later groups
the cases omitted from the list are as follows.

* \(d=2\) charges a distinct X pair in \(A\).
* \(d=3\) charges a distinct opposite pair in \(B\).
* \(d=4,\ e\ge4\) with a blocked Y ray charges a distinct X pair
  in \(C\). It also charges the preceding group's final Y in \(D\).
  Indeed the orientation is unchanged, so the next Y in the
  reading is at distance \(e\ge4\). A blocked ray at the preceding
  Y could only have arisen after a second Y with \(r\ge4\) or a
  single in the same orientation with incoming Y spacing at least
  four. The initial single and a single that changes orientation
  both clear the ray. In either possible blocked case the previous
  Y in the reading is also at distance at least four by consecutive
  allocation. This isolated Y is charged at most once.

No charged pair crosses the pad. Each cost is one, proving the bound.

## Checks

[check_capacity.py](check_capacity.py) uses direct subsequence search
for the small cases, tests the cost and every assigned contact, and
checks the physical walks. It tests both orientations of all gap
lists through eight H's with successive distances two through six,
plus 1,000 random lists, for 197,312 cases in total.

[check_capacity.cpp](check_capacity.cpp) independently works on
unduplicated circular lists. If both interval endpoints are used,
they make a pair, and its X may also use the nearest further Y
from the Y end. Moving that second Y closer only enlarges the
available inner interval. Otherwise discard one endpoint. This
enumeration gives \(F=m\) at the minimum for \(m=1,\ldots,7\)
and \(F=m-1\) for \(m=8,\ldots,13\), on circles with \(m\)
original sites of each color. The first failure of full coverage
is 0010010010011111 with 0 denoting X. This is a limitation of
the matching abstraction alone.

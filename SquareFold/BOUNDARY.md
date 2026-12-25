# A sharp leading constant for the mixed two-arm obstruction

**Theorem.** For the [two-arm family](MIXED.md)
\[
 P^T H(P^3H)^{m-1}P^{J-1}H(PH)^{m-1}P^T,\qquad
 J\text{ odd},\quad T,J-1>(8m+1)^2 ,
\]
the optimal number of nonconsecutive contacts satisfies
\[
                 m\le\mathrm{OPT}<m+1+4\sqrt{2m}.
\]
Thus \(\mathrm{OPT}/m\) tends to one. The upper bound holds even
when the length-four spacings are arbitrary even spacings at least
four, provided the two P tails and the P spacer are longer than the
number of grid sites in the bounding rectangle used below.

The proof is purely geometric. In particular a repeated short
construction cannot earn \((1+\epsilon)m-O(1)\) contacts on these
two arms for any fixed \(\epsilon>0\). This constrains a proposed
method for the general approximation problem. The displayed family
itself easily satisfies the three-eighths target.

## The boundary count

Consider a simple unit-step lattice path
\[
            P_0,H_1,P_1,H_2,\ldots,H_m,P_m
\]
called B. Fix a side, say the left in traversal order. At an internal
vertex the left side comprises the unused unit directions in the
counterclockwise sector from the outgoing direction to the reverse
of the incoming direction. Let \(\tau\) be the number of right turns
minus the number of left turns on B. Right turns expose two directions
to the chosen side, straight vertices one, and left turns none.
Reflect the drawing to use the same convention on the other side.

Count contacts between H vertices on B and a disjoint set of sites A
on the chosen side. Each site in A must have two distinct backbone
neighbors disjoint from B, and these backbone neighbors must be
disjoint between different A sites. These hypotheses hold for the
H's of the widely spaced arm in the theorem. We claim
\[
                   \#\text{contacts on this side}\le m+1+\tau.      \tag{1}
\]

### An upper bound on the available neighboring sites

For each of the \(2m\) directed edges of B put a label at the
lattice neighbor one step to its left from the **P endpoint** of
that edge. At each right turn on an H add one more label at the
diagonal corner, the sum of the two left unit normals added to
the H position. Let \(D\) be the set of labeled sites outside B.

Here is a precise count even when the offset path touches itself.
Line up the original \(2m\) labels in edge order.

* Join consecutive labels at a straight internal P. They occupy
  the same site.
* Join consecutive labels at a left-turning H. They too occupy the
  same site, the inside corner.
* At a left-turning P both labels are invalid. Each lies on the H
  at the other edge of that P.

The joins form disjoint intervals. No interval contains two of the
specified invalid labels. Indeed there is no join across a left-turning
P, so the two invalid labels would have to be at the two ends of an
interval bracketed by such P's. The label just after the first P
is on the H immediately before it. The label just before the last
P is on the H immediately after it. Those are distinct vertices of
the simple path, whereas every label in one interval has the same
position. This also handles intervals passing several tight turns.

Write \(R_P,L_P,S_P\) for the counts of internal P right turns,
left turns and straights, and similarly for H. We have
\[
 |D|\le 2m-S_P-L_H-2L_P+R_H
      =m+1+(R_P-L_P)+(R_H-L_H)=m+1+\tau.
\]
Further coincidences and labels on B can only reduce the cardinality.

### Each contact uses a distinct site of D

For a contact from \(H_i\) to an A site \(z\), both unit neighbors
of \(z\) perpendicular to the contact edge have labels. At a straight
\(H_i\) these are the labels from the two incident edges. At a right
turn one is an edge label and one is the additional corner. This
assertion concerns labels before discarding sites on B.

If \(z\) has one counted contact, at least one of its two backbone
neighbors is perpendicular to it, since the direction back to B
is occupied. Charge that neighbor, which is outside B and in \(D\).
If \(z\) has two counted contacts, both remaining directions are
backbone. For opposite contacts both directions are perpendicular
to both contacts. For perpendicular contacts the two remaining
directions give one distinct perpendicular direction for each.
Charge the two backbone sites. There cannot be three contacts at
\(z\). By the hypothesis on A all charges are distinct. This proves
(1).

## Net turning of an open simple lattice path

For any simple unit lattice path \(v_0,\ldots,v_L\), \(L\ge2\),
the absolute net turn in quarter-turn units is less than \(4\sqrt L\).
Here is a proof that permits both ends to be deep inside spirals.

Measure signed angles in quarter turns and use the shorter rotation
between successive vectors. The net turn of the edges equals the
sum of the angular changes along these two lists of chords:
\[
 \begin{aligned}
 &v_1-v_0,\ v_2-v_0,\ldots,v_L-v_0,\\
 &v_L-v_0,\ v_L-v_1,\ldots,v_L-v_{L-1}.
 \end{aligned}
\]
To see this, put \(v_j-v_i\) at every node \(0\le i<j\le L\).
In each grid square with lower corner \((i,j)\) and \(j\ge i+2\)
the chord vectors fill a parallelogram avoiding zero, because the
two nonincident unit segments of the simple path do not meet.
Thus the four angular changes sum to zero. Along the diagonal the
triangles with vertices \((i,i+1),(i,i+2),(i+1,i+2)\) carry
the two successive path edges and their sum. Their angular changes
also sum to zero since the edges never reverse immediately.
Cancel all internal edges of the diagram. The remaining two outer
sides give the two lists, and the diagonal gives the turns of the path.

Each list describes a simple path of \(L-1\) unit steps avoiding
the origin and starting or ending at a unit coordinate vector.
Reverse it if needed to start at such a vector. Let \(k\) be the
floor of its absolute net angular change. Up to sign it visits axes
at cumulative quarter turns \(0,1,\ldots,k\) in this order. We can
take vertices at these visits, since a unit lattice edge meeting an
axis first meets it at an endpoint. The selected vertices are distinct.
If \(k\ge1\), between successive visits the distance in lattice steps
is at least the sum of their positive integer radii since the axes
are perpendicular. On the four half-axes there are at most four
vertices of each radius. If the \(k-1\) interior visits have counts
\(n_i\) on the four half-axes, their radii sum to at least
\(\sum_i n_i(n_i+1)/2\ge (k-1)^2/8+(k-1)/2\). Consequently
\[
     L-1\ge 2+(k-1)^2/4+k-1=(k+1)^2/4+1 .
\]
The absolute angular change is less than \(2\sqrt L\), also true
for \(k=0\). Adding the two bounds proves the turning claim.

## Application to unrestricted folds of the stated family

Write A for the H sites of the first arm and B for the second arm,
including its two immediately flanking P sites. All contacts must
run between the arms by parity. The A sites have two backbone
neighbors each and no two share one, since they are at least four
steps apart on the backbone.

If there is a contact, the subpaths of the two arms from their first
to last H, together with all contacts, form a connected drawing of
at most \(4(m-1)+2(m-1)+2m\) edges. For general even spacings replace
\(4(m-1)\) by their sum. Thus the bounding rectangle has fewer than
\((8m+1)^2\) sites for the stated word. The central P path and each
tail extend outside this rectangle and cannot cross the drawing.
The flanking P's at both ends of the short arm are therefore in
the exterior face.

All contacts are on one side of B. Indeed take any two of them
and the subpaths of the two arms between their endpoints. Their
union is a simple polygon, allowing a zero-length subpath at one
shared endpoint. If the contacts are on opposite sides of B, the
two continuations of B away from the polygon leave on opposite
sides of the polygon. To check this locally, traverse the polygon
forward along B. At each end of that subpath the unused continuation
lies on the side opposite the contact, measured with respect to the
oriented polygon. At a shared B endpoint, opposite-side contacts
force a straight backbone, whose continuations are separated by the
two contact edges. In both cases one continuation is trapped inside,
contradicting exterior access. This uses planarity of unit grid edges.

Now apply (1) and the net-turn bound with \(L=2m\). For the lower
bound pair all \(m\) H's in order away from the P spacer, one from
each arm. They have opposite parity and both caps have odd length
at least three after the usual even padding. Ordinary even links
of [CHAIN.md](CHAIN.md#rung-paths) give the \(m\) noncovalent
rungs. Delete the padding.

## Independent finite checks

[check_boundary.py](check_boundary.py) uses actual grid coordinates
to test the bound on distinct sites and the local charge for every
possible pair of backbone directions at a contacting site. This
even allows the directions to be chosen independently of other A
sites. It enumerates all 93,960 simple paths with first step east
and even length two through twelve. Spirals of varying widths and
random paths bring the totals to 95,216 paths and 1,573,286 local
tests. The general result follows from the proof above.

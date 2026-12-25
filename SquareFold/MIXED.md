# A strict loss on two arms with spacings four and two

A [later direct proof](BOUNDARY.md) sharpens the upper bound to
m plus a sublinear term and proves the limiting coefficient is one.

One tempting way to generalize [the sparse theorem](SPARSE.md)
would pay three contacts per four selected H's for any two ordered,
monochromatic arms with arbitrary even spacings. This fails even with
a bounded end loss. We give a quantitative obstruction for unrestricted
physical folds, using a small exhaustive lemma.

**Theorem.** Use the square HP word
\[
 P^T H(P^3H)^{m-1}P^{J-1}H(PH)^{m-1}P^T
\]
with \(m\ge1\), \(J\) odd, and \(T,J-1>(8m+1)^2\). Then
\[
 \mathrm{OPT}\le\frac{3m}{2}-\frac{m-24}{110}.
\]
The proposed local bound would require \(3m/2-O(1)\). The desired
approximation theorem has a different scale here. Even \(3m/4\)
contacts would suffice on this word.

## Ordering the contacts

Call the first and second arms A and B. All contacts go across arms
by parity. Each H has two distinct backbone neighbors so its contact
degree is at most two. Assume there is at least one contact. Draw the
two arm paths from their first to last H and the contact edges. This
connected drawing has at most \(4(m-1)+2(m-1)+2m\) unit edges. Its
bounding rectangle thus contains at most \((8m+1)^2\) grid sites.
Both tails and the central P path occupy more sites than that, so
their four attachment slots all lie in the exterior face. Indeed none
of those paths can cross any drawn unit grid edge or visit an already
used vertex, apart from its prescribed attachments.

As in the separate note HPSquare/ZIP.md, thicken each arm to a separate disk.
The edges of contact between the disks retain their cyclic orders.
The exterior sector between these parallel edges occurs once at each
disk. The two terminal slots of an arm are in this same sector. Thus
the contact ends all lie on just one of the two boundary intervals
between the slots. Along this interval the order is the rank order
on the arm, with possible ties at a single H. Cutting both cyclic
orders at the exterior gives the same linear order of edges after
choosing the appropriate reading direction on each arm. This follows
also by cutting the annulus along an exterior arc between the disks,
whereupon disjoint arcs cannot have interlaced ends. The assertions
are immediate for a single contact. For \(m=1\) the claimed bound
already follows from the color product.

At a contact-degree-two site the two directions of contact must be
perpendicular, since opposite directions are on different sides of
a straight backbone. The ordered pairs of ranks along the contact
list increase weakly in each coordinate. Two consecutive edges in
a connected component share exactly one rank. Indeed each vertex's
incident edges form an interval, and a break with both ranks increasing
disconnects the graph. This also excludes cycles. Each nontrivial
component is therefore a path, whose two rank increments alternate.

A B site of degree two cannot have two A neighbors of degree two.
The other corner of their unit square cannot be H. Otherwise all
four boundary edges of that square are contacts, giving a cycle.
At either A neighbor, the direction toward the other corner must then
be used by the backbone, since the other two nonbackbone directions are
contacts. The two A sites would share a backbone P. Their spacing of
at least four rules this out. Thus a path has at most five vertices,
and at size five it must begin and end with A.

## Finite geometric lemma

The nontrivial components have a common linear order on the two
arms. A component may skip one or more isolated H ranks on either
arm. Such a skip inside a component will be charged separately.

Use the following four shapes with local ranks starting at zero.
The table gives B neighbors in order for each A.

|Shape|Neighbor lists|Number of A's minus number of B's|
|---|---|---:|
|P|0 / 0,1 / 1|1|
|N|0,1|−1|
|X|0 / 0,1|0|
|Y|0,1 / 1|0|

Consider a consecutive sequence of these shapes using consecutive ranks
on each arm, both inside the shapes and between them. Let \(g\) count
shapes and \(w\) be the sum in the last column. If each prefix has
nonnegative sum then \(g\le6,\ w\le1,\ g+7w\le12\).

To reproduce the finite proof run `python3 motifs.py`. The only
coordinates used are small integers represented exactly. Translate
and rotate the initial contact to \((0,0),(1,0)\). Each shape uses two
B's. Enumerate all simple two-step B paths to the second B. Enumerate
all simple A paths avoiding B with four steps per A rank, enforcing
the required neighbors at each H, including the first. There are
22 choices in total when ending the list here. To continue, include
one additional rank on each arm with two and four more steps respectively,
requiring adjacency at the next start. This gives 84 choices over the
four shapes. Rotating the next choice onto that contact specifies all
its coordinates. Reject any intersection with the sites already used
except for the shared starting pair. Reject a negative prefix sum.
All four unit directions are tried at every free step. Additional
contacts are allowed, so this covers every required configuration.

The recursion exhausts without a depth cutoff. The numbers of terminal
walk pairs by length and final sum are as follows.

|Sum|1|2|3|4|5|6|7 or more|
|---|---:|---:|---:|---:|---:|---:|---:|
|0|12|102|470|1878|3532|1196|0|
|1|8|40|154|364|8|0|0|

No larger sum occurs. In any consecutive sequence of the four shapes
one may delete the first prefix with negative sum, repeatedly.
Such a prefix has length at most seven and sum exactly minus one, so
its contribution to \(g+7w\) is nonpositive. The remaining suffix
has nonnegative prefix sums, so the same bound \(g+7w\le12\) holds
without the prefix assumption.

## Accounting for all omitted ranks

Let \(G\) count the P,N,X,Y components, and \(W\) be their combined
A count minus B count. Call the remaining components exceptions and
let \(F\) count them. Each is an isolated rank, a single edge, or a
three-vertex path with two A's. In particular each contains at most
one B and contributes at most one in absolute value to the difference
of counts. As both totals are \(m\), we have \(|W|\le F\).

Mark every one of the \(G\) components that skips an isolated rank
internally on either arm. The skipped intervals on each arm are disjoint,
so the number marked is at most the number of isolated ranks. The
unmarked components split into at most \(F+1\) sequences with all
the consecutiveness properties of the finite lemma. To see this,
first list nontrivial components only. Delete each nontrivial exception
and each marked component, leaving a break for each deletion. Each
marked deletion is paid by a distinct internally skipped isolated rank.
If two originally adjacent unmarked components still need a break
because of a skipped rank between them, that rank is isolated and
was not used to pay for any marked deletion. No more than \(F\) breaks
are needed in all.

Sum the lemma over these sequences. Each marked component costs at
most eight in the same units. This yields
\[
 G+7W\le12(F+1)+8F,\qquad
 G\le27F+12,\qquad
 m\le2G+F\le55F+24.
\]
Finally a component with \(v\) vertices has \(v-1\) contacts. Its
contribution to \(3(2m)-4S\) is \(4-v\). Adding the A count minus
the B count to this contribution leaves the total unchanged, makes
the contribution of all four listed shapes zero and gives at least
two on every exception. Thus
\[
 S\le 3m/2-F/2\le 3m/2-(m-24)/110 .
\]
The bound is intentionally conservative. It proves that the simple
spacing-independent payment fails even when the two arms can be
embedded in any way. It does not imply a hardness threshold.

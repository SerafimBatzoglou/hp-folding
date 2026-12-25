# A discrete two-page proof

This proves the page restriction in Section 2. The formal route is Compass, Winding, Turns, Exterior, Arc, ArcFlow, Tails and Pages. The page function is defined for each contact separately. A single assignment works for **all** scoring contacts, including contacts not used by the marker scan. No Jordan curve theorem is required here.

## Values on elementary triangles

Orient the six rays from each site counterclockwise, starting with east. Their coordinate steps in order are $(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)$. Consider an antisymmetric integer flow on lattice edges with zero divergence everywhere, vanishing to the right of some fixed column. In the application a directed simple cycle carries one unit along each of its edges. Denote the first three outward values at $(x,y)$ by $E(x,y),D(x,y),N(x,y)$. Conservation says
$$
 E(x,y)+D(x,y)+N(x,y)=E(x-1,y)+D(x-1,y-1)+N(x,y-1).
$$

Give the triangle immediately above the horizontal edge from $(x,y)$ to $(x+1,y)$ the value
$$
 A(x,y)=\sum_{t>x}(D(t,y)+N(t,y)).
$$
Give the triangle below that edge the value $B(x,y)=A(x,y)-E(x,y)$. Lean computes the finite sum recursively. We have
$$
 A(x-1,y)=A(x,y)+D(x,y)+N(x,y),\qquad
 B(x,y)=A(x,y-1)+D(x,y-1).
$$
For the second equation, subtract the right side from the left side. The first equation and conservation make this difference independent of $x$, and it vanishes sufficiently far to the right.

In cyclic order from the face just above the eastward edge the values at $z=(x,y)$ are
$$
 A(x,y),\ B(x,y+1),\ A(x-1,y),\ B(x-1,y),\ A(x-1,y-1),\ B(x,y).
$$
These agree across the two descriptions of the same triangle at the ends of an edge. By the two recurrences, the value to the left of each ray minus the value to its right is exactly the flow on that ray. This is Flow.jump.

## The exterior

At any vertex off the cycle the six values agree. Along any walk avoiding cycle vertices they remain constant because adjacent vertices share a triangle. They vanish outside any coordinate box containing the cycle. Indeed a row above or below the box has zero flow everywhere, and along a column outside the box the second recurrence gives constancy up to a zero row.

A backbone interval of at most $s$ steps lies in a square of $(2s+1)^2$ sites centered at its first vertex. Closing it by a single contact preserves that bound. Any preceding or following tail containing more than this many letters must reach a site outside the square by injectivity. Hence all sites on that tail have value zero. The formal result applies to an arbitrarily folded tail.

## Comparing interleaving contacts

Close $[a,b]$ by the edge $b\to a$ and follow the backbone in increasing order. Each cycle vertex has one outgoing ray $k$ and one ray $i$ to its predecessor. Let $V(q)$ denote the value just to the left of ray $q$. The jump rule gives
$$
 V(q)=V(5)+[k\le q]-[i\le q].
$$
It follows that $V(k)$ equals the value just clockwise of ray $i$, the face to the left when arriving. Therefore the value on the left of the directed cycle is constant throughout the traversal. Define the page bit to be true exactly when this value is zero.

For $a<c<b<d$ consider the cycles obtained from $[a,b]$ and $[c,d]$. At position $c$ they have a common outgoing ray $k$ to $c+1$ and distinct rays $i,j$ to their respective predecessors $c-1,d$. These three rays are distinct by the order inequalities, nonconsecutiveness of contacts and injectivity. The vertex $d$ has value zero for the first cycle by the right tail, and $c-1$ has value zero for the second by the left tail. Thus $V_1(j)=V_2(i)=0$ by the shared triangles on these rays. Subtracting in the displayed formula shows that the two values at $k$ are zero and one in some order. Equivalently exactly one of $i,j$ is reached first on sweeping clockwise from $k$. The finite comparisons are verified by kernel reduction in Flow.Turn.separate.

This proves Arc.opposite and Fold.two_pages. For Fold.marker_pages, strict inequalities between block starts transfer to the same inequalities between the actual contact indices by index_order. An entire marker matching therefore uses just two pages. This proof provides no general disk nesting theorem yet. Later uses of interior regions and separating chords require additional arguments.

Sanity.lean checks the values on two short walks. In a four-site zigzag, the two interleaving contacts have opposite page bits. A walk around the unit hexagon followed by a step to its center has interleaving contacts $(0,5)$ and $(2,6)$ with equal page bits. This illustrates the role of the exterior hypothesis for this particular assignment.

## Enclosure by two contacts

The additional modules Difference, Overlap, ContactPair, Splice, Separate and Disks prove the enclosure and separation claims used for entire units in Sections 4 and 5. They use the lattice definition of enclosure in METRIC.md. No identification between continuous regions and all lattice-connected components is assumed.

Consider any two contacts $A=(a,a')$ and $B=(b,b')$ with $a<b<\min(a',b')$ and $a'\ne b'$. Let $u=\min(a',b')$ and $v=\max(a',b')$. The intended boundary $X$ consists of the backbone sites of the closed intervals $[a,b]$ and $[u,v]$. For the boundary traversal, follow the first interval, take the contact from $b$ to $b'$, walk from $b'$ to $a'$ in whichever order is necessary, and take the edge back to $a$. The index map in ContactPair.index has first half $a+i$ for $0\le i\le b-a$. On the second half it is $b'\pm(i-(b-a+1))$, with the sign pointing toward $a'$. The intervals are disjoint and the walk injective. This gives a simple unit circuit of length $b-a+v-u+2$, whose rim is exactly $X$.

Close each contact separately as in the two-page argument. Denote the resulting flows by $F,G$ and their face values by $V_F,V_G$. At any site off $X$, the two flows agree on every incident edge. Indeed such a site is either on neither arc or strictly between $b$ and $u$, where both arcs use the same predecessor and successor. Consequently $V_F-V_G$ has zero jumps at every site off $X$.

Let $T$ be the sites touching at least one face on which this difference is nonzero. The exterior result puts $T$ in a finite union of two squares. At a site of $T$ off $X$, the difference is constant and nonzero on all six faces. Each neighbor shares a face with the site, so all its neighbors are also in $T$. This proves that $T$ is sealed by $X$, in the sense of Flow.enclose_difference.

If the page bits are opposite, then the two left values differ, since exactly one is zero. At every index strictly between $b$ and $u$ the cycles have a common outgoing edge, so the face on its left witnesses membership in $T$. All these sites are enclosed and disjoint from the rim. In particular the open lattice disk has at least $u-b-1$ sites. ContactPair.open_part and ContactPair.mass give the inclusion and count.

Under the long-tail hypotheses, interleaving $a<b<a'<b'$ directly gives opposite bits. This is ContactPair.alternating for Section 5. In Section 4, the word order is
$$
 C\ A\ D\ \bar C\ B\ \bar D\ [G]\ \bar B\ [L]\ \bar A.
$$
Here $A,B$ are nested. The three interleavings $C,A$, $C,D$ and $D,B$ give opposite bits by three successive inequalities of Boolean values. This proves ContactPair.guarded. Neither argument requires tracing the exterior of a continuous Jordan curve.

## Disjoint units

Suppose a circuit rim lies on a backbone interval $[l,r]$ between H letters, in a word satisfying Tailed with core span $s$. The rim lies in the square of radius $s$ about the position of $l$. Every enclosed site is in that square as well, by the axial bound for sealed sets. If any site before $l$ were in the disk, propagation along the entire prefix before $l$ would put more than $(2s+1)^2$ distinct sites in the square. The same argument applies after $r$. This is Fold.outer_access.

Now take two such circuits on separated intervals. Neither rim meets the other disk. If their disks met, their finite intersection would contain every neighbor of each of its sites by the two sealing properties. This is impossible at a site of largest first coordinate. ContactPair.separate proves disjointness even for the closed lattice disks. This is stronger than what the three-center bound needs.

These arguments concern separated word intervals and the middle portion of a pair of contacts. The finer chord-side statements for wall contacts in Section 5 have different hypotheses and still require proof.

Sanity.lean checks a seven-site walk entering the center of the unit hexagon after the third visit. For each order of the second half of the rim, the corresponding contacts have different page bits, the constructed cycle has exactly the six unit directions as rim, and its open sites contain the origin. The example checks the two page bits directly since it has no long tails.

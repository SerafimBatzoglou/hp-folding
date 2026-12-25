# Paths to the four corners

## Face connectivity

Fix a band cell between two aligned columns. Its contour consists of the backbone subwalks on the two extreme rows and the two contact rails between these rows. Its region consists of the unit faces where its [integer field](SEPARATION.md) is nonzero. We prove connectivity by edge adjacency of faces. In particular a contact through one vertex alone does not suffice.

**Degree bound.** At a fixed site of the contour the backbone time is unique by self-avoidance. Its row is unique because the closed backbone intervals of the rows are disjoint. At an intermediate time of an extreme row, the only possible contour neighbors are the preceding and following backbone sites. On an intermediate row the site belongs to one of the two columns, which have distinct ranks. Only the two rail neighbors are possible. At a corner, one neighbor of each kind is possible. The time comparison uses the minimum and maximum of the two endpoint times so it applies on reverse rows too. Cell.rim_degree proves the bound of two neighbors.

**Propagation.** Consider any integer potential on the faces whose jumps are supported on contour edges. The four outgoing jumps at a vertex sum to zero by cancellation of the four face values. Thus if one contour edge has zero jump, all edges at either endpoint have zero jump, since at most one other nonzero contribution is possible. Being a site with no jumps is therefore constant along the entire closed contour walk. If the potential vanishes sufficiently far to the right and is nonzero somewhere, the horizontal ray from that face must encounter a jump. Thus every contour edge has nonzero jump. This is Cell.all_jumps.

**Component test.** Fix any face $p$ in the region. Use the indicator of the faces reachable from $p$ by edge-adjacent steps in the region as the potential. It vanishes sufficiently far away by the corresponding property of the original field. At an edge where the indicator jumps, one face is reachable and the other must be outside the region, since they are adjacent. The original field therefore jumps too, and the edge is on the contour. The indicator is one at $p$, so the propagation argument applies.

Consequently every contour edge has exactly one incident face in the region and this face is reachable from $p$. For any other face $q$ in the region apply the same test, using the same contour edge. Such an edge exists by following a ray from $p$ for the original field. Both paths reach the same face, so they join $p$ to $q$. The Lean results Cell.reaches_edge and Cell.face_connected apply to any band cell. They do not assume connectedness, simple polygons or a continuous Jordan curve theorem.

## Staying inside the reading square

Use the [signed squares](SQUARES.md) and the [reading arc](TRAVEL.md). Translate the origin to zero and orient each coordinate by the sign assigned to the cell. Here $d$ denotes the integer margin, $z$ the activation width and $r=\lfloor 2z/5\rfloor$ the reading radius. The whole face at $(x,y)$ is inside the closed reading square precisely when both original coordinates lie in $[-r,r)$. A corner face consequently uses $r-1$ on positive axes and $-r$ on negative axes.

Find a clean column and a clean row whose two signed distances lie in $[7d,8d]$. Each choice has at least $d$ consecutive levels available by the guaranteed square. Their intersection $g$ and the assigned corner face lie in that square. For an occupied starting face within maximum distance $d$ of the origin, take any path of occupied faces to $g$ by Cell.face_connected. Stop when a coordinate first equals the corresponding coordinate of $g$. A unit step cannot skip a level. The signed coordinates up to this hit are at most $8d$ by the stopping rule and at least $-6d$ by the outer box bound. Since $100d<r$, these faces all lie in the reading square.

From this first hit to $g$ take the straight segment in the clean slice. Both ends are occupied, so the entire segment is occupied by the single-interval property. Then use two axis-aligned segments to the corner face inside the guaranteed signed square. Both the reading square and the signed square contain the whole coordinate rectangle between any two of their faces. This proves Placement.to_corner.

## Starting on the required side

On the mobile list, the central row is 12. At a slot on the lower half, use the page of the contacts between rows 11 and 12. On the upper half, use rows 12 and 13. The common-page and opposite-page lemmas give one page per half and opposite pages for the two halves. The two endpoint times of the central attachment differ because the endpoint ranks differ. Take the first edge in increasing word time. Its face on the chosen page has nonzero field by the exact cell reading. Both endpoint times are strictly inside the reading arc. Its face index is within $118N+1\le d$ of the origin in maximum norm.

Cluster.pages and Cluster.Placement.corner_test now give two distinct assigned corner faces for each page, with paths of occupied faces inside the reading square. To conclude straightness, one still has to show that the paths preserve the side of the reading arc and count the corner faces on the two sides.

## Separation by the reading arc

The following discrete argument finishes the cut step in Section 4 of the [review](../REVIEW_APX.md). It works with unit faces and the two open sides proved in [TRAVEL](TRAVEL.md). Let $a,b$ be the entrance and exit times. Write $p_t$ for the site at time $t$. Translate the origin to zero.

**No crossing.** The time interval $[a,b]$ lies between the preceding and following origins, both H sites on row 12. Every backbone step there belongs to this same word row. If an incident face lies in an activation region, the [cell reading test](SEPARATION.md) gives a row interval of that cell covering the step. Its row must be 12 by the uniqueness of the common arm. The only adjacent band within the cell at this row is the one defining its entry page. Thus the two incident faces cannot both be in this activation region. This is SectionArc.avoids.

**Potential on the square.** Let $P_t$ be the prefix field of the first $t$ unit steps. For a boundary endpoint $u$, put
\[
  H_u(z)=\mathbf{1}\{u_x=r,\ u_y\le z_y\},\qquad
  F=P_b-P_a+H_{p_b}-H_{p_a}.
\]
At every edge separating two faces inside the square, the jump of $F$ is exactly the signed number of traversals of that edge from time $a$ to $b$. Indeed the prefix identity has an endpoint charge, which on an eastward edge starting at $(x,y)$ is $\mathbf{1}\{x<u_x,\ y=u_y\}$. At an internal edge this can hold for a boundary endpoint only on the right side. It equals the jump of $H_u$. Westward edges reverse the sign and vertical edges have zero charge. The two correction terms therefore cancel the endpoint terms. This is Fold.crossing.

Along any one of the four confined paths, each passage to a neighboring face is across an edge with no traversal by the reading arc, by the no-crossing property. Hence $F$ is constant on that path. At a strict interior vertex of the arc, all four incident faces belong to the square. No free edge at this vertex is traversed by the arc. The [sector identity](PAGES.md) gives the same left value for the incoming and outgoing edges. Along each internal edge the left value minus the right value is one by injectivity. Thus every attachment face has one of two distinct values according to its page. The four corner faces must have these values twice each.

**Counting corners.** If the entrance and exit sides are not opposite, there is both a vertical side and a horizontal side untouched by the arc. This includes the case of two hits on the same side. The arc cannot meet the corners. Traverse the row of faces immediately inside an untouched side. Each edge between consecutive faces has an endpoint on that side. The jump across that edge is zero, so the corner faces at the two ends have equal values. Applying this to both untouched sides makes three distinct corner faces equal, a contradiction. Lean uses the equivalent predicate Balanced, excluding such a triple. Consequently the signed directions before and after the central origin agree. This proves Leg.no_turn.

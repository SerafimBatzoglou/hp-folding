# From balanced three-dimensional matching to edge triangles

[Patch.source](CubicHP/MatchingSource.lean) proves the graph step of
[SOURCE, Section 3](../SOURCE.md) and composes it with the interface
used by [the threshold theorem](THRESHOLDS.md). There are two numerical
changes. A smaller torus makes exhaustive kernel checking inexpensive,
and charging missing elements in one part gives a sharper loss.

[The matching programs](MATCHING_MACHINES.md) generate the triple
tables used here and decode selected indices to source candidates.
[The graph programs](GRAPH_MACHINES.md) now generate all three edge
tables and recover the exact selected indices from any triangle mask.

## Statement

The input has $p$ indexed triples on three parts of $n$ elements each.
For every element we are given an incident triple, and at most six
triples contain any element. Repeated triples may have different indices.
A [matching](CubicHP/Matching.lean) is a set of indices on which all
three part projections are injective.

The construction produces a simple tripartite graph with degree at
most 36 and
$$
 g=27p+6n\le168n
$$
edges of each color pair. A matching of size $n$ gives a partition
of all edges into triangles. From any edge-disjoint packing of
$g-j$ triangles we extract a matching missing at most $4j$ triples.
Consequently, if a source witness can be recovered from a matching
missing $a$ triples when $qa<n$, then $672qj<g$ suffices after the
graph step. Indeed $168qa\le672qj<g\le168n$.

## The finite patch

Use the triangular torus with coordinates modulo six, directions
$(1,0),(0,1),(1,-1)$ and their negatives, and colors $x+2y\bmod 3$.
The hole origins are $(0,0),(2,2),(4,4)$. Around each origin the
boundary visits the translates of
$$
 (0,0),(1,0),(2,0),(1,1),(0,2),(0,1)
$$
in that order. Delete the three edges connecting the odd-indexed
vertices of each boundary to one another. This is the same triangular
hole as in the manuscript. The diagonal translates permit a reduction
from 636 to 60 surviving faces.

The actual Lean definition is the [three edge tables](CubicHP/Torus.lean),
each on indices $0,\ldots,32$. [The generator](make_patch.py) supplies
the torus interpretation and a spanning tree. Lean checks the properties
of the concrete tables directly. No correctness assumption about the
generator or a topological connectivity argument is used.

Each color has six private vertices indexed $0,\ldots,5$ and six
boundary vertices indexed $6+a$ with $0\le a<6$. Write
$a=2h+b$, with $h$ the hole and $b\in\{0,1\}$. Interior edges have
indices $0,\ldots,26$ and at least one private endpoint. For the
boundary edge $27+a$ the AB and BC endpoints have equal indices
$6+a$. The AC edge has first endpoint $6+a$ and second endpoint
$6+2h+(1-b)$. Hence the shared boundary has no triangle.

[TorusFacts](CubicHP/TorusFacts.lean) checks all $33^3$ candidate
triples of edge indices in order AC, AB, BC. The triangles are precisely

* the 27 U faces $(i,i,i)$ for $i<27$,
* the 33 V faces $(i,\pi(i),\sigma(i))$ for $i<33$.

Both permutations and their inverses are checked. Each interior edge
belongs to one U face and one V face. Only V faces meet boundary edges.
The two classes are disjoint. For an interior index $i$, the V faces
incident to the three edges of $U_i$ have AC indices
$i,\pi^{-1}(i),\sigma^{-1}(i)$. The [explicit tree](CubicHP/FaceTree.lean)
proves that any assignment to V faces equal on all these triples is
constant. Each of its 32 links is an application of one such equality.
[CornerDegree](CubicHP/CornerDegree.lean) checks the six-incidence
upper bound at each of the 36 colored vertices.

## Gluing and ownership

Give each input triple $t$ a patch. For each color keep its private
vertices under names $(t,i)$ and name a boundary vertex by
$(h,S(t,h),b)$, where $S(t,h)$ is the element at part $h$ of the
triple. Number edges the same way with 27 private positions per
color pair. The two kinds of identifier are disjoint. Thus each
color pair has $27p$ private and $3\cdot n\cdot2$ shared edges.

[GlueEnds](CubicHP/GlueEnds.lean) shows that two local edges of a
fixed type have equal global identifiers exactly when their two
endpoint names agree. Each shared edge is represented by using the
supplied incident triple of its element. The equivalence proves both
consistency and simplicity of [the graph](CubicHP/GluedGraph.lean).
An endpoint belongs to at most six patches. Covering its incident
edge occurrences by the corresponding local occurrences proves the
[global degree bound](CubicHP/GluedDegree.lean).

Every global triangle projects to a local triangle by forgetting
the owners of its edges. Indeed equal global vertex names imply
equal local positions. At least one corner is private, so its two
incident edges have the same owner. In that owner's patch the local
triangle gives the third edge with exactly the required endpoints.
Simplicity identifies it with the actual third edge. The private
corner also forces uniqueness of the owner.
[GluedFaces](CubicHP/GluedFaces.lean) checks this for all three possible
positions of the private corner.

## Both directions

Given a matching, [paint](CubicHP/Paint.lean) the V class in each
matched patch and the U class elsewhere. Within a patch, the
permutation checks give edge disjointness. Distinct patches can overlap
only on a boundary, where two chosen V classes would use the same
element of the matching. With $n$ matched triples every element occurs.
[PaintPerfect](CubicHP/PaintPerfect.lean) obtains full coverage of the
AC edges, which already implies a packing of size $g$.

In reverse, select a triple exactly when all its V faces are present.
Two selected triples sharing an element would cover the same boundary
edge in two distinct faces, so this is a matching. Call a patch intact
if all its internal edges are covered. At each internal edge the
incident V face then occurs exactly when the U face is absent.
Consequently the V membership indicators agree on the three neighbors
of each U face. By the tree they are constant. Thus an intact patch
containing even one V face is [selected](CubicHP/Intact.lean).

Each type has exactly $j$ uncovered edges. An uncovered interior
edge can damage only one patch. [Damage](CubicHP/Damage.lean) bounds
the number of affected patches by $3j$. Now use **only the first part**
of the matching instance. For each of its $n$ elements look at the AC
boundary edge with $b=0$. At most $j$ of these distinct edges are
uncovered. Each other element lies in a patch with a V face present,
so it belongs to a selected or damaged patch. Every damaged patch
accounts for just one first-part element. It follows that the matching
misses at most $j+3j=4j$ triples. Finally $p\le6n$ by counting occurrences
in the same part. This proves [both numerical bounds](CubicHP/MatchingLoss.lean).

## Validation and scope

[The independent test](check_patch.py) reads the actual Lean edge tables
and builds graphs for six identical triples, all eight binary triples
and a 25-triple example. It enumerates triangles by intersecting neighbor
sets, verifies degrees, absence of extra triangles, perfect edge
coverage and all 1,101 single-triangle deletions. The formal proof
applies to arbitrary packings and system sizes.

[The graph programs](GRAPH_MACHINES.md) connect this argument to
the amplified source and the matching decoder. The [master
handoff](../STATUS.md) tracks remaining work on the full reduction.

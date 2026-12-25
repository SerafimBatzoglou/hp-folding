# Bounded H count and unbounded P runs

**Proved.** [bounded_turns](HP3D/Turns.lean) discharges the third hypothesis of
[geometric_reduction](HP3D/SearchTime.lean). It follows
[SHELLS](../SHELLS.md), sections 1–3. Only existence of bounded-turn
optimal paths is required. The timing proof already searches that class.

## Pieces checked in Lean

[Oblique](HP3D/Oblique.lean) uses integer coordinates with image
`(x+y, y+z, x+z)`. The inverse on the even-sum lattice is integral.
An FCC step changes each oblique coordinate by at most one. An
axial unit step and a difference of distinct axial unit steps are
both valid.

A [track](HP3D/Track.lean) of length n visits sites indexed from 0
through n. A wire of budget b is a simple track whose n actual
displacements split into at most b straight runs. Two such wires
in regions that meet only at the shared endpoint concatenate by
adding their lengths and budgets. The common site is counted once.

[Reach](HP3D/Reach.lean) proves that a walk through a reserved region
of at most V sites gives a wire of length and budget at most V.
Choose a shortest walk there. A repeated site allows deletion of
the intervening loop, so the walk is simple. Its length plus one
is bounded by the number of sites. Use one run per step if necessary.

[Ladder](HP3D/Ladder.lean) treats two disjoint straight rays p and q,
indexed from zero. Suppose equal-height rungs are legal and for each
i at least one of the two diagonals between levels i and i+1 is
legal. Any positive length n can be spent between the two initial
sites in at most three runs. Write m = floor((n−1)/2). For n = 2m+1
ascend m, cross, and descend m. For n = 2m+2 put the extra step on
the side allowed by the diagonal. Each ray is injective. Disjointness
makes both joins simple even if one straight run is empty.

[Face](HP3D/Face.lean) uses a signed normal and two positive cyclic
tangents. When the normal height exceeds both absolute tangent
coordinates it determines the face uniquely.

[Levels](HP3D/Levels.lean) checks both possible FCC diagonals for
the signed normal and positive second tangent. On an assigned
radius R the [rim](HP3D/Rim.lean) is the set with at least two
coordinates of absolute value R. The route from the face ends on
an edge by increasing the second tangent. From there increase the
first tangent to R and, for a negative face, move the remaining
coordinate to R. This reaches the common positive corner.

[Outlet](HP3D/Outlet.lean) assigns a region to each separated exit.
The face must be dominant and the first tangent fixed. Where this
region meets the starting cube we allow only the exit itself.
[Shell](HP3D/Shell.lean) proves that a pair can use its two regions
and the rim at its assigned radius. The first bounded piece reaches
the first rail. The second goes from the other rail to the rim,
then to the second outlet. The two pieces only touch the rails at
the intended endpoints. If a finite set of V sites contains the
radius-R cube, each length n > 2V is available in at most 2V+3
runs by inserting a ladder between the two pieces. Distinct pairs
at distinct radii have disjoint regions whenever outlets on a common
face have distinct first tangents. Rays can run arbitrarily far,
since a dominant coordinate rules out membership in any rim.

[Labels](HP3D/Labels.lean) assigns every outlet on the initial
radius-B cube a key K in lexicographic order of its two tangents.
All keys exceed B. Take an outer radius A greater than twice every
key. [Ramp](HP3D/Ramp.lean) moves an outlet along the normal to
height A−K, laterally to first tangent K, then along the normal to
A. For two keys on one face, consider a common site at height t.
If the larger key already finished shifting it is out of reach of
the smaller. Otherwise the smaller key is still at its original
coordinate, at most the starting coordinate of the larger. Equality
would require identical second tangents, hence identical outlets.
Different faces are separated by the dominant coordinate. A separate
label encoding face and key gives a distinct radius to each pair
by its first outlet.

[Network](HP3D/Network.lean) records an entire simultaneous routing
guarantee. Regions for pairs without common endpoints are disjoint.
Each pair can use any length at least the common budget and needs no
more than that budget in straight runs. Its region touches the
protected set only at the two tips. Attaching disjoint access paths
in a V-site region increases the budget by 2V, since each access path
can be shortened independently. [Exterior](HP3D/Exterior.lean) applies
this to the ramps. There is a network on the whole cube for arbitrary
outlets strictly inside the faces, with a one-step clearance in the
positive second tangent.

[Boxes](HP3D/Boxes.lean) and [BoxNetwork](HP3D/BoxNetwork.lean)
handle any collection of cubes separated along each axis, with
two units of clearance inside the initial exterior cube. Choose one
containing face at each boundary point. Follow its outward normal.
Two such rays from different boxes fix a common coordinate, so they
cannot meet. From the same box a point strictly outside determines
its face by the dominant coordinate relative to the center. The
two fixed tangent coordinates recover its starting point. Inside
the boxes only the starting point is visited.

[Tiling](HP3D/Tiling.lean) gives an alternative to decomposing the
contact graph. With at most m anchors take radius r = 3m+1. Partition
oblique space into cubes of side 2r+1, centers congruent to a common
offset s along all three axes. An anchor prohibits at most six
residues of s to avoid all six faces. Since 2r+1 > 6m there is
an offset making every anchor strictly interior. All its neighbors
then lie in its tile. [Relocate](HP3D/Relocate.lean) embeds the
occupied tiles into m diagonal slots. Each tile is translated
rigidly, so the map on occupied tiles is injective and preserves
every adjacency involving an anchor. Unlike the component-based
construction it may group unrelated anchors. This has no effect
on the proof.

## From anchors to the full chain

[Escape](HP3D/Escape.lean) starts at a strictly interior anchor
and looks along the original chain. A simple walk must leave the
strict interior within V steps, where V is the volume of its tile.
One FCC step cannot skip a face. Through the first face visit
the original walk stays in this tile and translates rigidly.
Use this argument from both ends of a gap.

Write K for the network budget for the diagonal array of boxes.
For a gap with at least 2V+K+1 steps the two visits are strictly
internal, at distinct sites and in order. Keep both translated
arms. [Replace](HP3D/Replace.lean) fills the intervening length
with a network wire. The protected-set rule keeps it off both
arms except at its two tips. A one-step gap is retained unchanged.
Thus 2V+K+1 bounds the number of runs used per interval.

[Regions](HP3D/Regions.lean) reserves for each index interval all
its relocated sites from occupied tiles, together with all network
regions whose two tips are images of strictly internal indices.
Within the protected set only the relocated sites can occur.
Injectivity there and separation of the network regions outside
give exactly the shared-anchor intersection condition for
consecutive intervals. [Sequence](HP3D/Sequence.lean) joins the
wires, preserving every anchor at its original index.

[Anchors](HP3D/Anchors.lean) starts with the two endpoints and
all H indices. For cardinality bound m let t be the per-interval
bound just obtained for m. Fill any non-unit gap shorter than t,
adding all internal indices and replacing m by m+t. Each such
operation strictly decreases the number of retained indices without
a retained successor. The maximum over stopping and continuing
at each step gives a finite run bound depending only on the
initial m. No monotonicity assumption on the cutoff is needed.

[Turns](HP3D/Turns.lean) starts with an optimal FCC fold. Every
scored pair remains a neighbor pair at the same indices after the
construction. Take consecutive differences and prepend one virtual
step. The resulting positions are a translate of the constructed
walk. This increases the run bound by one and leaves the score
unchanged. The empty word is covered separately.

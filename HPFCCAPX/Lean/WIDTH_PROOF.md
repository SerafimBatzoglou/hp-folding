# Forcing a bend and bounding the width

This is the argument of [ForceBend.lean](FccHP/ForceBend.lean) and [Width.lean](FccHP/Width.lean). It formalizes the start of Section 2 of [STRIPS](../STRIPS.md) with an absolute prefix length. It stops at the normal line through an unmarked H. Connecting these lines into a slab and proving the length comparison are further steps.

## A condition read from the word

An index is a center if its letter is H and it has no adjacent P along the word. This definition includes any qualifying end letter. For the intended HHH runs it picks out the middle. Call a center a seed if the next 512 letters do not exist or do not alternate. The first of these letters, if present, is H. Hence the prefixes after centers outside the seed set start at H boundary sites. They are pairwise disjoint. If two overlapped, the later center would have an outgoing HP bond inside the earlier prefix, contradicting the definition of center. This is [Prefixes.lean](FccHP/Prefixes.lean).

Any interior black site comes from a center, because marks go to opposite neighbors. Conversely, a center at a good site is interior, because every opposite neighbor requires a mark there. The seed test depends only on the word. The proof does not assume any bounds on its value for the eventual compiler.

## Flat layers have too little space

Suppose $x$ is an interior black site. Assume every site in the Cartesian box of radius 15,390 at $x$ is good, and no seed occurs within radius 1,024. If there is no bend in the larger box, the following argument gives a contradiction.

* Every black boundary site in the region has a triangle of opposite neighbors. These are exactly the three steps $p$ with $p\cdot n=2$ for some $n\in\{\pm1\}^3$. A white site with five opposite neighbors would expose a black singleton one step away. Thus in the interior of the region every boundary site has degree at most three in the mixed graph.
* Across a mixed step, the three reverse directions must go to the original color, since they return either to the original site or to a same-color neighbor. The degree bound makes this the whole reverse triangle. Two mixed steps can implement every tangent step. They preserve the triangle. Two independent tangent directions can be chosen whose first two coordinates are $(1,0)$ and $(0,1)$. Consequently the triangle propagates to any site of its plane in a radius-$r$ box with clean radius $2r+4$ and bend exclusion radius $2r+2$.
* Two nearby triangles with nonparallel normals $n,m$ are impossible. A tangent step for $n$ changes the $m$ height by two for at least one choice of the step. All FCC heights are even, so the planes intersect within twice the distance between the starting points. Extending both triangles to the intersection forces the same step to preserve and to change the color. Clean radius $7r+4$ and bend exclusion radius $7r+2$ suffice at one starting point when the other is within $r$.
* Take the H immediately after the center at $x$. It is a black boundary site. Orient $n$ by its triangle. The site $x$ is two units lower in dot product, because it is black and interior. The plane through $x$ is black locally by translating the boundary plane by this same step. Any boundary point on that lower plane would have parallel normal, and would propagate a triangle all the way to $x$. Hence the lower plane consists locally of interior sites.

The preceding claims are [Flat.lean](FccHP/Flat.lean), [Plane.lean](FccHP/Plane.lean) and [FlatRegion.lean](FccHP/FlatRegion.lean). Using the two tangent directions from $x$ gives a square of $512^2$ interior H sites within radius 1,024. The prefixes after their centers contain at least $512^3=134,217,728$ distinct sites. All are within radius 1,536. Each starts within two units of the height of $x$ and stays on two adjacent levels by reflection across mixed edges. Thus the dot product is within four of that of $x$. The first two Cartesian coordinates and dot product determine the third coordinate uniquely. Even counting all nine integer heights gives capacity at most
\[
  (2\cdot 1536+1)^2\cdot 9=84,989,961.
\]
This contradiction forces the bend. The arithmetic is in the kernel proof. [Levels.lean](FccHP/Levels.lean) controls every site of every prefix.

## Both ends of the run

Apply [front alignment](FRONT_PROOF.md) with its transfer to nearby sites. Fix a surviving center with interior site $x$, and take a neighboring H boundary site $y$ supplied by the prefix. Let its uniform translation be $d$. Then $x+d$ is black with a white neighbor at $x+2d$.

To see this, put $s=x-y$. If $s=-d$ the claim follows immediately. The two axial directions are impossible because $x$ would be on the interface itself. The choices $s=d$ and $s$ adjacent to $d$ contradict blackness or interiority of $x$ since $y+d$ is white. In the remaining case $-s$ is adjacent to $d$, and $d+s$ is an allowed advancing step at $y$. Its test point $x+d$ is black by interiority. The reversible step therefore reaches that point on the same interface.

The black point $x-d$ is either a boundary point or interior. In the former case its translation must be $-d$, since $x$ is black. In the latter repeat the projection argument there. The exit on the positive side would make $x$ a boundary point, so the exit must be at $x-2d$ on the negative side. This proves an exact three- or four-site black run with both exterior sites white. See [NormalLine.lean](FccHP/NormalLine.lean).

For $R\ge15390$ and $T\ge6(2R+1)$, write $s$ for the number of word seeds, $D$ for the total local loss and $h$ for the H count. The final exceptional set is a set of word indices. Injectivity of the fold gives the same cardinality bound as for sites,
\[
 |E|(T+1)\le (D+s)(2R+200T+211)^3(T+1)+288h(24R+13)(2R+1)^3 .
\]
Every center outside $E$ has the stated run and a common normal up to sign on all nearby interfaces. The bound allows every index to be exceptional for some words and scales. The later compiler and score argument must show a useful estimate on the reduction instances.

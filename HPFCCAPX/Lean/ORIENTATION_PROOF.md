# Crossing directions at a marker

This note accompanies [Fold.oriented_patch](FccHP/OrientedPatch.lean) and [Fold.Rising.launches](FccHP/Launch.lean). It covers Section 4 of [STRIPS](../STRIPS.md).

Use the [marker theorem](MARKER_PROOF.md) with $k\ge400$. Add a seed at each H tip without a neighboring center along the word. The enlarged seed set is called **faceSeeds**. Its size replaces the previous seed count in the same quantitative exceptional set estimate. All distances and height functions refer to the [slab grid](SLAB_PROOF.md).

## A marked path stops at a bend

A simple path of marks has two distinct incident marks at every internal visit. These exhaust the available marks. At a bend one site of a pair has exactly one mark, leading to its partner. Thus it can occur only at an endpoint of the path. The partner must use that mark if visited internally. In particular any internal visit to the pair is either the second or penultimate visit, with the adjacent endpoint in the same pair. See [Barrier.lean](FccHP/Barrier.lean).

Start the $2k$-letter prefix guaranteed at the singleton. Its second letter visits the partner and its third must change row, since there are only two sites in the original pair. That third letter cannot lie on a bend by the preceding argument. Thus there cannot be three consecutive bends on one face in the interior. This uses the existence of a simple prefix with at least five sites. See [Departure.lean](FccHP/Departure.lean).

## The incoming and outgoing slopes agree

At a marker $z$ the upper and lower faces each have a maximum in their own outward coordinates. Rows $z-2,z-1,z+1,z+2$ each have two black sites on the normal line by isolation. The slope rules then give one outward minimum at $z-1$ and one at $z+1$. They must lie on opposite faces, since otherwise there are three consecutive bends on one face. In physical coordinates, the common slope on the cut from $z-2$ to $z-1$ equals the common slope from $z+1$ to $z+2$. See [Orientation.lean](FccHP/Orientation.lean).

There is no change of slope on three consecutive two-site rows. A change would give a minimum on one face, hence a black singleton. Its unique alternating edge makes it a tip. By the new word condition it is adjacent to a center. The grid step inequalities put that center inside the continued interval, since it is black and neither exterior white site is possible. It must be strictly interior, because it has no opposite neighbors. This requires a marker in one of the three rows. See [Attachment.lean](FccHP/Attachment.lean).

Induct over cuts with two-site rows on both sides. For consecutive such cuts use the preceding paragraph. Otherwise skip both cuts incident to a marker and apply the incoming and outgoing slope equality. These two cases exhaust the possibilities by isolation. All these cuts therefore have the same slope. See [Straight.lean](FccHP/Straight.lean).

## Fixing the orientation

We can choose the rising common slope. If it is falling, replace $(v,p,q)$ by $(-v,d-p,d-q)$ and replace each height $h(z)$ by $h(-z)-z$. This sends the new grid site $(z,j,i)$ to the old site $(-z,-j,i+z)$, so it preserves the physical slab and all marked paths. See [Reverse.lean](FccHP/Reverse.lean).

Write $F(z)$ for the indicator of a marker. The normalized upper and lower heights obey
\[
 u(z+1)=u(z)-F(z),\qquad l(z+1)=l(z)-F(z+1)
\]
for $-N+4<z<N-4$. On cuts with no marker this is the common slope. On cuts at a marker it follows from the maximum and the two possible widths. See [Pattern.lean](FccHP/Pattern.lean).

At each such marker and every axial position $-N+1<j<N-1$, Lean constructs actual tips with prefixes of length $2k$. Their first and second sites form a normal pair. The third site must avoid the adjacent bend on its face, forcing these rows.

| Face | First letter | Row of the pair | Row of the third site |
|---|---|---|---|
| Upper | P | $z$ | $z-1$ |
| Lower | P | $z$ | $z+1$ |
| Upper | H | $z+1$ | $z+2$ |
| Lower | H | $z-1$ | $z-2$ |

The third site's axial index changes by at most one. The table specifies the direction away from the tip, which can be either reading direction along the input word. It does not yet assert where that piece ends.

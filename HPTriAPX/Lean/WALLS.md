# The two outer connectors carrying anchor markers

All coordinates here precede the translation into the hub. Use $m=R/2$, $K$ for the frame guard scale and $w_D=c_D+10$ for each guard patch. The two wall paths are read in final backbone order. This puts the left list in decreasing abscissa and the right list in increasing abscissa.

## Extending a list to the entire wall

[RoofRun](TriAPX/RoofRun.lean) orders sites by $x$ on the right and $-x$ on the left. A roof path stays in levels $R$ and $R+1$ with only its endpoint sites on the two extreme vertical lines. [MarkedWall](TriAPX/MarkedWall.lean) gives this property for the padded list of [upper visits](MARKERS.md) after translation. The first and last anchors each have an additional ten steps of straight path on the outside of the list.

The anchor windows stay within the notch's horizontal range and at least $2K$ from its midpoint. Since $w_A,w_P<K$ and the sides of the notch are less than $R/10000$ from the midpoint, the padded list fits strictly between $m+w_A$ and $R$ on the right, and between $w_P$ and $m$ on the left. [WallLinks](TriAPX/WallLinks.lean) extends it by straight segments to those endpoints. [WallReading](TriAPX/WallReading.lean) adds the length of the first straight segment to the local marker times. Every upper visit therefore occurs at its specified absolute position relative to the start of this wall. Write $\delta_R,\delta_L$ for the respective sums of socket widths. The full wall lengths are $R-m-w_A+\delta_R$ and $m-w_P+\delta_L$.

## Geometry of the two connectors

[WallPiece](TriAPX/WallPiece.lean) joins simple paths whose containing regions intersect only at a common endpoint. Each join adds lengths and transports the complete time intervals of both paths.

[EastRoof](TriAPX/EastRoof.lean) and [OutwardWall](TriAPX/OutwardWall.lean) start at $(m+c_A,R+K)$. Go ten steps east, descend $K$ steps, traverse the right wall, descend to $(R,0)$, go diagonally to $(0,-R)$ and descend to $(0,-R-K+1)$. This is exactly
\[
 X=10+K+(R-m-w_A+\delta_R)+2R+(K-1).
\]
On the portion above the roof, any site strictly left of $m+w_A$ is on the initial horizontal segment at height $R+K$. This refinement keeps the descending connection from the A patch clear of the inner lead at $m+c_A$.

[WestRoof](TriAPX/WestRoof.lean) and [ReturnWall](TriAPX/ReturnWall.lean) start at $(m,R+K-1)$. Descend to the left wall, traverse it to $(w_P,R)$, ascend $K-1$ steps and go ten steps west to $(c_P,R+K-1)$. The exact length is
\[
 Y_1=(K-1)+(m-w_P+\delta_L)+(K-1)+10.
\]
Only its last site reaches $x=c_P$. In both connectors the verticals at the wall endpoints are clear of all upward excursions by the extreme-line property. Dimensions.outwardRead and returnRead give the trace at every upper anchor step, relative to the preceding patch row's finishing time. The corresponding lower traces are in [the middle connector](MIDDLE.md).

## Remaining connectors

[FarSide](TriAPX/FarSide.lean) starts the second return gap at $(0,R-1+K)$. Descend to $(0,R)$, follow the diagonal to $(-R,0)$, descend to $(-R,-R)$, go east to $(-w_B,-R)$, descend to $(-w_B,-R-K)$ and go ten steps east to $(-c_B,-R-K)$. Since $0<c_B<w_B<R$ and $K>1$, each segment intersects the preceding union only at the junction. The duration is
\[
 Y_2=(K-1)+2R+(R-w_B)+K+10.
\]

[RimPaths](TriAPX/RimPaths.lean) and [RimClock](TriAPX/RimClock.lean) supply the two remaining exterior leads, each of length $K+e$, and the horizontal overpass from $x=c_P$ to $m$ at height $R+K$. They take the clock from zero to the first P row, from the end of that row to the first A row, and from the end of the second B row to the prescribed final time. The second return gap exactly spans the interval between the second P and B rows.

## Mounting the six rows

[GuardMount](TriAPX/GuardMount.lean) places the P and A rows by translation through $(0,R)$ and $(m,R)$ after the common shift $(0,K-1)$. At B, apply $z\mapsto(0,-R)-z$ to the shifted sites and reverse each traversal. This is an injective lattice isometry, shared by the two rows. Reversal realizes the schedule's local direction for B at *every* step. The duration remains the corresponding patch text length.

[GuardEnds](TriAPX/GuardEnds.lean) and [GuardBoxes](TriAPX/GuardBoxes.lean) give the following directed intervals. The height in the table is the common endpoint height.

| Row in time order | Initial and final abscissae | Height | Possible excursion |
|---|---|---|---|
| P outer | $0,c_P$ | $R+K$ | up one |
| A outer | $m,m+c_A$ | $R+K$ | up one |
| B inner | $0,-c_B$ | $-R+1-K$ | up one |
| A inner | $m+c_A,m$ | $R-1+K$ | down one |
| P inner | $c_P,0$ | $R-1+K$ | down one |
| B outer | $-c_B,0$ | $-R-K$ | down one |

The original row bounds prohibit excursions at both extreme abscissae of the inner rows. For outer rows the prohibition used here is only at local abscissa zero, which becomes the right endpoint of B. The incident path at the other end of each outer row runs horizontally at the endpoint height, so a possible excursion there causes no collision.

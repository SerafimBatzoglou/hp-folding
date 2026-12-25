# Filling the third disk outside the insert

This proves the sweep in Section 5 of [the manuscript](../THEOREM.md). It works in the untranslated coordinates of the large hexagon. The wall and patch connections are separate obligations.

## Traversing a list of intervals

Number the rows $i=0,\ldots,s$ downwards. Write $[L_i,U_i]$ for the nonempty integer interval at height $y_0-i$. Each of the two endpoints either stays fixed or decreases by one on descent. Choose either initial direction and reverse direction at each new row. At a turn the next start is directly below the previous end or one step down and left. Both steps are allowed in the triangular lattice.

Each row visits its interval exactly once, including the case $L_i=U_i$. Different heights preclude intersections between rows. If $T(i+1)-T(i)=2(U_i-L_i+1)$, the path through row $i$ has $[T(i+1)-T(0)]/2$ sites. [Raster](TriAPX/Raster.lean) and [RasterBuild](TriAPX/RasterBuild.lean) prove these statements by connecting successive rows and tracking the start, end, visited sites and length.

## Six connected paths

Let $r=R-1$ and reserve $[l,b]\times[r-H+1,r]$. Assume $2\le l\le b<r$, $2\le H\le r-2$, $H$ even and $0<c\le r$, where $c=c_B$. At depth $i$ the entire row of the inner hexagon is
$$
  [\max(-r,-i),\min(r,2r-i)].
$$
The table gives the six paths in order, listing their inclusive endpoints. Consecutive paths share no site and are joined by a single lattice edge.

| Path | Start | Finish |
|---|---|---|
| East | $(b+1,r)$ | $(b+1,r-H+1)$ |
| Under the rectangle, then up | $(b+1,r-H)$ | $(l-1,r)$ |
| West | $(l-2,r)$ | $(l-2,r-H+1)$ |
| Left and down | $(l-2,r-H)$ | $(-H-1,r-H-1)$ |
| Deep rows | $(-H-2,r-H-2)$ | $(-r,1-r)$ |
| Bottom | $(-r,-r)$ | $(-c,-r)$ |

[East and west](TriAPX/Pocket.lean) traverse the first $H$ rows. East starts rightwards on $[b+1,r]$. West starts leftwards on $[-i,l-2]$. Their doubled counts through the first $j$ rows are $2j(r-b)$ and $2j(l-1)+j(j-1)$. The column $l-1$ is left free for the climb. The [two turns](TriAPX/PocketTurns.lean) together visit all of row $H$ from $-H$ through $b+1$. The first diagonal step visits only the leftmost site of row $H+1$. A second diagonal step enters row $H+2$.

The [deep rows](TriAPX/PocketDeep.lean) run from depth $H+2$ to $2r-1$. They start towards the right. Their number is even, so the last row ends on the left. The earlier hexagon sum counts twice the sum of the widths $U_i-L_i$. Adding two for each row gives the doubled site count
$$
 6r^2-2r(H+2)-(H+2)(H+1)+2(2r-H-2).
$$
The bottom row contributes $r-c+1$ sites.

[The joins](TriAPX/PocketPath.lean) check the new path against the entire previously visited region at every step. [Pocket.fill](TriAPX/PocketFill.lean) gives an equivalence for every lattice site. Inside the inner hexagon, outside the rectangle, the only omissions are the tail of row $H$ beyond $b+1$, all but the first site of row $H+1$, and the bottom row beyond $-c$. The sum of these losses is
$$
 W=(r-b-1)+(r+H+1)+c<4R .
$$
Independently summing the six path lengths, with five connecting edges and the initial site, gives exactly
$$
 3r^2+3r+1-H(b-l+1)-W .
$$
When $E\ge10$ and $10H(b-l+1)\le ER$, this exceeds $3R^2-ER$. No site in the insert has been counted.

## Attaching the insert

[Insert](TriAPX/PocketInsert.lean) takes any simple path inside the rectangle from $(x,r)$ to $(b,r)$. The first sweep point $(b+1,r)$ is adjacent. Disjointness follows from the visited-set equivalence. Reverse the concatenation to obtain the actual backbone order from $(-c,-r)$ to $(x,r)$. If the sweep takes $s$ steps, then the reverse insert starts at time $s+1$. Its internal times and positions are unchanged in this reversed reading. A straight insert gives an explicit witness whenever $l\le x\le b$.

[Window](TriAPX/PocketScale.lean) derives all the required margins from the manuscript inequalities and the frame scale. It allows $0<c\le K$ and $x=m+c_A$ with $0<c_A\le K$. The lower bound on the sweep is available before choosing any drawing of the insert.

# Wall geometry in lattice units

[RAILS](../RAILS.md) needs the locations of two specified points of the wall boundary. The following direct proof avoids reconstructing the entire perimeter in cyclic order. All distances in this argument are Manhattan distances. Write $z=S$ and $d=\lfloor S/(4K)\rfloor$.

## Boundary representatives and times

The [wall estimates](SQUARES.md) give a box with both side lengths strictly between $z-d$ and $z+d$. Anchor an ideal square of side $z$ at its lower left corner. Choose a clean column among the first $d$ and another among the last $d$ columns of faces. On each, the first and last changes from zero to nonzero or conversely occur within $d$ of the corresponding ends. Each jump edge has endpoints on the actual boundary by Cell.support. These four sites are within $4d$ of the ideal corners, allowing for both box span errors. This is Cell.representative.

Starting at the first bracket $p$ on row 2, traverse the row 2 arc to the other bracket $q$, descend to row 0, traverse its arc in reverse and close along the other column. Travel.timed realizes every concatenation of unit steps with an integer parameter. Cell.tour marks the time of $q$ exactly. It is between $z$ and $z+d$, and the total time is at most $4z+2d$ by the bridge bounds. Assign each ideal corner one visit time to its representative. For a corner $c$ visited at time $t$ the triangle inequality gives
\[
  \operatorname{dist}(p,c)\le\min(t+4d,4z+6d-t),\qquad
  \operatorname{dist}(q,c)\le\max(z+d-t,t-z)+4d.
\]
The time difference between two visits is at least their ideal distance minus $8d$. These are the WallClock inequalities.

## Locating just the two brackets

Let $c$ be the earliest corner with visit time $t$. Call its two neighbors $a,b$ in order of increasing visit times $u,v$. They are opposite corners, so
\[
   u\ge t+z-8d,\qquad v\ge u+2z-8d.
\]
The portion from $b$ back to $c$ through $p$ gives $v\le3z+10d+t$. Together with $v\le4z+2d$ these imply
\[
  t\le z+18d,\qquad u\le\min(t+z+18d,2z+10d).
\]
Put $\ell=\min(t,z)$. The preceding bounds yield
\[
\begin{aligned}
  \operatorname{dist}(p,c)&\le\ell+22d,&
  \operatorname{dist}(p,b)&\le z-\ell+22d,\\
  \operatorname{dist}(q,c)&\le z-\ell+22d,&
  \operatorname{dist}(q,a)&\le\ell+22d .
\end{aligned}
\]
If $2\ell>z$, interchange $p,q$ and $a,b$ and replace $\ell$ by $z-\ell$. These inequalities persist. Map $c,a,b$ respectively to $(0,0),(z,0),(0,-z)$ by translation, sign changes and a possible swap of axes. In these coordinates the inequalities imply errors of at most $22d$ from $(0,-\ell)$ for the first point and $(z-\ell,0)$ for the second. WallClock.place proves this with $0\le2\ell\le z$.

Wall.Chart acts on integer pairs. For a face we map its original lower left index itself, so changes of sign introduce no convention about a new lower left corner. Every index in $[4d,z-4d]\times[4d-z,-4d]$ in these coordinates comes from the filled trim. The same chart preserves Manhattan and maximum-norm distances. Finally each bracketing site from row 2 through row 20 is within 18 unit contact steps of its row 2 site. Plan.layout gives the resulting $23d$ bound at **both** ends of both rails, with a single choice of traversal order and chart.

## Rail clocks

Write $H=25Z$ on the lower rail and $H=125Z$ on the upper. Let $a,b$ be the actual word times at the two brackets of that rail in increasing word order. Both central rows lie on forward arms. Each portion from a bracket to the nearest end of the core includes exactly one link. Its length is the link plus between zero and $D=118N$ ordinary steps, with $D$ here measured in unit lattice steps. The links are $200Z+H$ plus $1000w$ or $5000w$. The [timing identities](TRAVEL.md) give core length $S-400Z$, hence
\[
 S+2H\le b-a\le S+2H+6d.
\]
The four origins have nominal parameters $u=500Z,900Z,S-900Z,S-500Z$. Their exact forward times relative to $a$ lie between $u+H$ and $u+H+3d$. To see the constants, the first interval has length $300Z+5w+118(29M-6)$, where $M$ is the pitch of the rail. The next three have nominal lengths $400Z,FZ+2200Z,400Z$, each with $5w+118(33M-6)$ extra. Substitution of the exact expression for $S$ bounds the offset from the core start minus $(u-200Z)$ between $-26w$ and $16w$. Include the first link and use $d\ge2000w$.

In the reversed order replace index $j$ by $3-j$ and elapsed time by its complement in $b-a$. The nominal parameters are symmetric, so the absolute timing error is at most $6d$ in either order. Plan.Layout.rail returns the actual path in the common chart, covering all backbone sites and identifying each timed origin. For any point $(x,y)$ at elapsed time $u+H$, and also when $u$ is the nominal station of an anchor, the estimates are
\[
   |x|+|y+\ell|\le u+H+40d,\qquad
   |S-\ell-x|+|y|\le S-u+H+40d.
\]
For the second inequality the errors are at most $23d$ for placement, $6d$ for total length and $6d$ for the station. These are Wall.Rail.measured and Wall.Rail.anchor.

## Anchor exclusion and the middle arcs

For this part assume the scale and mobile bounds of Plan.Scaled and the coarse frame estimate $FZ\le1000mZ$ of Plan.FrameBound. These remain to be instantiated. Since $S\le5000(m+1)Z$ and $4Kd\le S$ with $K=10^{40}(m+1)^{20}$, we have $10^{30}(m+1)^6d\le Z$. In particular $10^6d\le Z$. All coordinates below are lattice indices in the wall chart. Write $c$ for an active group's own cut. We have $0<c\le d$ and $400c\le R$ for its radius $R$.

The endpoint inequalities put each anchor $(x,y)$ west of $S-8d$ and north of $8d-S$. If $x>-R+14d$ and $y<R-14d$, consider the face index
\[
   (x+\max(4c,4d-x),\ y-\max(4c,4d+y)).
\]
Both displacements have magnitude between $4c$ and $R-10c$. Thus the index is in the guaranteed southeast square and in the filled wall core. Disjointness excludes this. Wall.avoid_core proves (3) for every anchor, with error $14d$.

Let $p,q$ be any two visited rail sites. The route from the ideal first endpoint through them to the ideal last endpoint costs at least $S-2p_x+2q_y$ in either order. This follows by summing the horizontal variation through $p$ and the vertical variation through $q$. It costs at most $S+2H+52d$ by the route length and endpoint errors. Hence $q_y-p_x\le H+26d$. The final lower anchor has positive abscissa by (2), so it is at height at least $25Z-14d$. Taking it as $q$ rules out every lower anchor with $p_x\le-25Z+14d$. The first lower anchor and (2) now give $\ell\le500Z+54d$.

At both middle stations the upper anchor has positive abscissa and hence height at least $75Z-14d$. By (2), the lower and upper horizontal errors from $u-\ell$ are at most $54d$ and $50Z+54d$. The lower height is at most $25Z+40d$. The [separation theorem](SQUARES.md) gives maximum-norm distance strictly greater than $100Z-20d$ for this pair. Only upward separation can supply this, so the upper height is at least $125Z-60d$.

Along either central arc, let $p,q$ denote its middle anchors, $x$ an intervening point. The total cost including endpoint errors is at least $S+2p_y+2q_y-2x_y$. Using the lower estimates $H-60d$ for both heights gives $x_y\ge H-146d$. Thus (2) yields $x_y\le H+40d$ and horizontal error at most $186d$. At the middle anchors themselves the maximum-norm error is at most $100d$. Outside these arcs every rim site is within Manhattan distance $1100Z$ of one of the two ideal endpoints, by the clock estimates or the column bounds.

## From the boundary to full mobile boxes

Write $X=x+\ell$. The preceding estimates give $-1200Z\le X\le S+1200Z$ and $-1700Z\le y\le1200Z$ everywhere on the rim. For $2000Z\le X\le S-2000Z$ they give $25Z-146d\le y\le125Z+40d$.

These inequalities hold throughout the nonzero face region. On any row or column through a nonzero face its integer field must change somewhere on each side, since it vanishes beyond the finite bounding box. More precisely, for index $t$ along that line there are changes from $u-1$ to $u$ and $v-1$ to $v$ with $u\le t<v$. Both corresponding edges have their initial sites on the rim. Choose the row or column becoming vertical in the chart. Its index lies between these sites even after a sign flip. This proves Cell.interior_bounds with no extra unit error, including when the section has multiple components.

For a retained mobile origin use the two opposite guaranteed face indices with both coordinates offset by $\pm(R-10c)$. Both lie in the trap. This puts the origin within the rough bounds. If $2050Z\le X\le S-2050Z$, then both indices are in the central range since $R\le44Z$. Consequently
\[
       25Z-156d\le y-R,\qquad y+R\le125Z+50d .
\]
Plan.Confinement.mobile proves this for the actual origins. It only uses the filled parts of the signed squares, without assuming the center is filled.

## Observable coordinates and a smaller end loss

Use the lower origins of indices 1 and 2 and the upper origin of index 1 in **word order**, denoted by $p,q,u$. Choose the coordinate of largest absolute change from $p$ to $q$ as the horizontal axis and sign it toward $q$. Sign the other axis toward $u$ from $p$. Put $p$ at $(900Z,0)$. This is Chart.read followed by Chart.locate. In the proof coordinates reflect $X$ to $S-X$ if the wall traversal was reversed and subtract $25Z$ from the height. In this adjusted frame $p,q,u$ are within $100d$ per coordinate of $(900Z,0),(S-900Z,0),(900Z,100Z)$ respectively. The horizontal change to $q$ is at least $S-1800Z-200d$, exceeding $200d$. The vertical change to $u$ is positive. The two signed axes must therefore agree exactly. The translation error is at most $100d$ per coordinate for every site.

Let $W=FZ+4000Z$. The word lengths give $W\le S\le W+d$. For measured mobile centers $(x,y)$ we now have
\[
  -1201Z\le x\le W+1201Z,\qquad -1726Z\le y\le1176Z.
\]
If $2100Z\le x\le W-2100Z$, then $2050Z\le X\le S-2050Z$ in either order. The nominal square about the measured center fits in the $W$ by $100Z$ strip enlarged on each side by $256d$.

After the local tests charge **all** centers failing this longitudinal test. For this count assume $2R\ge17Z$ on the mobile list. The maximum-norm separation is strictly greater than $b=17Z-20d$. Give a center the left tag if $x<2100Z$ and the right tag otherwise. This convention works even if the two end neighborhoods overlap. At the left use $x+1201Z$, at the right use $W-x+1201Z$. Each is nonnegative and less than $3301Z$. Use $y+1726Z$ vertically, between zero and $2902Z$ inclusive. Divide by $b$ and round down in each coordinate. There are at most 195 horizontal and 171 vertical indices since $3301Z\le195b$ and $2902Z<171b$. Equal tags and equal indices would put two centers strictly less than $b$ apart.

Thus at most $2\cdot195\cdot171=66{,}690$ additional **groups** are lost, improving the allowance of a million pieces in RAILS. Plan.rejects is the union of the original numbered-mark rejection set and these failures among its survivors. For score deficit $s$, Plan.reject_count gives $3|\mathrm{rejects}|\le400s+3\cdot66{,}690$. The local test still uses proof-level finite sets. Its implementation and time bound remain separate obligations.

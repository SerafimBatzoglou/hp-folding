# Order and correspondence at actual crossings

This continues [the PP offset theorem](PP_PROOF.md) and checks the physical row comparison in [SYNC, Section 1](../SYNC.md). All coordinates below are in a grid $x+zp+jv+id$. The physical normal coordinate of this grid point relative to $x$ is $2i+z$.

## Keep the patch at the original HHH

[Dock](FccHP/Dock.lean) retains the word index of a center, its complete incident piece, the normalized patch at the center, and the location of the P end on the next marker row. [Inverting the frame](FccHP/Invert.lean) sends $(d,v,p,q)$ to $(-d,-v,-p,-q)$ and interchanges the two heights with reversed sign and argument. Thus the selected arm always goes from the center at row zero to a peak at positive row $z$, with piece length $2z$. The axial index of its P end has absolute value at most $2M$ by projection of the backbone.

[Fold.run_order](FccHP/RunOrder.lean) supplies such witnesses at all previously surviving centers, without increasing the exceptional sets. Fold.Dock.physical_join applies to any actual PP bond between two of their pieces. In the opposite-facing case it supplies a comparison with row and axial radius $n=8M$ in the second patch and $2n$ in the first. The abstract versions allow other radii satisfying the displayed margins in Lean.

## The two slopes must agree

Recenter at the black peak base $x$ of the first P tip. Let $h$ be the upper height relative to this position. We have $h(0)=h(-1)=0$ and $h(1)=\cdots=h(4)=-1$, by the normalized slope and isolation of markers. The same facts apply to the outward height $g$ at the opposite peak base $y$. A black exit at level $i$ forces white at $i+1$, and also at $i+2$ since a white site with opposite black neighbors violates local cleanliness. [Crest](FccHP/Crest.lean) records these consequences.

The contact puts $y$ at one of the following $(r,j,i)$ in the first grid.
\[
       (0,0,3),\quad (1,0,2),\quad (1,-1,2),\quad (-1,1,3),\quad (-1,0,3).
\]
In particular $i-h(r)=3$. The opposite normal is $-d$, so the second axial line is the line of $v$. Reversing its axial index or adjusting for the choice of forward step costs at most one axial column per row. After this change the two candidate forward steps are $-p$ and $-q$.

Suppose the forward step is $-q$. At its third row the second base is $y-3q+d$. Since $p+q=d+v$, this is the first grid point $(r+3,j-3,i-2)$. The first profile has height $-1$ on this row, while $i-2$ is zero or one. Both positions are forced white, a contradiction. Hence the compatible step is $-p$ up to the axial adjustment. This three-row test in [Slopes](FccHP/Slopes.lean) shortens the ten-row argument in the manuscript.

## Persistence and absence of a third layer

Use the second frame $(-d,-v,-p,-q)$. At lower row $z$ and axial index $k$, the second base has height $i-g(r-z)$, at opposite indices $(r-z,j-k)$. The gap
\[
                D(z)=i-g(r-z)-h(z)
\]
starts at three at $z=r$. Each height has steps zero or minus one in its own grid, so $D$ changes by at most one. At a positive gap, the upper base is black and the first two positions above the lower base are white. Thus $D\ge3$ by induction in both directions throughout the overlap. [Facing](FccHP/Facing.lean) proves this without a restriction on subsequent marker spacing.

Let $Z$ be the first following marker of the lower profile. For $1\le z\le Z$ the height $h(z)$ is $-1$, and $h(Z+1)=-2$. If $z\ge r$ then $g(r-z)\ge0$, so $D(z)\le5$. For $-1\le z<r$ use $h(z)=0$ and $g(r-z)=-1$. Hence $3\le D(z)\le5$ from row $-1$ through $Z+1$. Any intermediate black site would have to be at least three steps from **each** face. This is impossible. [Spacing](FccHP/Spacing.lean) proves the entire interval is free of intervening black sites on the common columns.

## No change of destination layer and no skipped row

Suppose another crossing starts on the marker $Z$ in the first grid, with new row offset $\delta\in\{-1,0,1\}$. Reapplying the contact table puts its other black base exactly three normal steps above $h(Z+\delta)$. The gap estimate and absence of intervening black sites force it to coincide with the second chart's base. The new P tip has only that black neighbor. If the next outward cut of the second chart were flat, the next row's black base would be an additional neighbor. Thus its height drops, identifying a marker there. [Landing](FccHP/Landing.lean), [Translated](FccHP/Translated.lean) and [Second](FccHP/Second.lean) include the axial offset, the change back to the actual second chart and the finite margins.

In the second center's original chart its P peak is at row $B>0$ and its own HHH at row zero. These are successive markers. The new marker is at $B+r-Z-\delta$, strictly less than $B$ since $Z\ge3$. It cannot lie strictly between zero and $B$. If it were negative, it would be at most $-k$, since the opposite arm at that center has half-length at least $k$. This step uses the common clock and the unequal-length condition at that center. But $B\ge k$, $2Z\le M$ by the five-start window count, and $M+4<4k$ excludes this possibility. Hence
\[
                  Z+\delta=B+r.
\]
The second landing is exactly on the marker through the upper HHH. The reversed indexing of the upper frame means this is the next row in physical order.

[Dock.consecutive](FccHP/Consecutive.lean) is conditional on two actual crossings, consecutive source markers, the word test Unequal at the first opposing center and the stated margins. The first landing determines a chart in which the second landing is identified. This result by itself does not make a designated PP crossing compulsory or propagate a label through a row of turns.

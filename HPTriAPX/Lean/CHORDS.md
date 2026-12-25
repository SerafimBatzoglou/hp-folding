# Which side of a chord contains an obstacle?

Sections 5 and 9 need control of lattice sites, including every site enclosed by the rim of a local obstacle. The argument below uses the integer potentials from [the two-page proof](PAGES.md). It gives the required lattice enclosures without interpolating a curve in the plane.

## Endpoints and shortcuts

Use word order throughout. The frame contacts are $A=(a,a')$ and $B=(b,b')$. Let $X=(x,u)$ and $Y=(v,y)$ be two recovered contacts, with

$$
a<x<b<\min(u,v)\le\max(u,v)<a'<y\le b'.
$$

Wall.chord obtains these conditions for any two chosen contacts on opposite walls. Disjointness of scanned roots gives $u\ne v$ for these contacts. The enclosure argument also works if $u=v$. Roof.floor_contacts supplies the two contacts for the floor when the loss is below the number $n$ of clauses and both groups have at least $100n$ indices. It uses the [joint damage bound](ANCHORS.md) together with the guard and timing conditions.

Write $l=\min(u,v)$ and $r=\max(u,v)$. Take any set $K$ of contact pairs in $[l,r]$ whose closed intervals are disjoint except possibly for shared endpoints. Delete the **open** interval of every such pair from $[l,r]$, leaving $J$. The roof boundary consists of the sites of $[a,x]\cup[a',y]\cup J$. The opposite boundary consists of the sites of $[x,b]\cup[y,b']\cup J$. All added edges are units and introduce no other lattice vertices.

## A signed sum of face values

For a contact $e$, let $F_e$ be the face potential of the forward word interval closed by $e$. The long tails guarantee that $F_e$ vanishes at every word position strictly outside that interval. At a position strictly inside the interval, its jumps around the six incident faces are those of the backbone. For the two boundaries respectively take $H=A$ or $H=B$ and put

$$
 V= F_H-F_X-F_Y-\sigma\sum_{e\in K} F_e,\qquad
 \sigma=\begin{cases}1&u<v,\\-1&u\ge v.\end{cases}
$$

The jump of $V$ vanishes off the chosen boundary.

* At sites missed by the walk every term has zero jump. Outside $[x,y]$ in word order, any part of the interval of $H$ still present there is already on the chosen wall boundary.
* Between $x$ and $l$, away from the chosen wall, $H$ and $X$ contribute equal backbone jumps and $Y$ contributes zero. Between $r$ and $y$ the cancellation is between $H$ and $Y$. All shortcut terms vanish here.
* If a position was deleted from $[l,r]$, it belongs strictly to one shortcut interval. That shortcut contributes the backbone jump. The other shortcut terms vanish. For $u<v$ only $H$ among the three original intervals contains this position. For $u>v$ all three contain it. The signed correction cancels exactly in either case.

The field is finitely supported because each summand vanishes outside a bounded square. Its values agree across the two descriptions of a face at neighboring sites. Wherever the jumps vanish, all six values agree. Thus the finite set of sites with at least one nonzero incident face is sealed by the chosen boundary. This is enclose_field.

## Enclosure and nesting

At $r<j<a'$ the roof field is $F_A-F_Y$. These contacts alternate, so their page bits differ. Their left face values along the forward step at $j$ differ too. Hence the site is enclosed by the roof boundary. At $b<j<l$ the opposite field is $F_B-F_X$, again nonzero on a face by alternation. These are Chord.earlier and Chord.later, since the insert is read backwards. The conclusions are positive enclosure statements. They do not require two disjoint components of the complement of a discrete chord.

Enclosure is transitive. Adjoin to a finite sealed region one witness region for every point of its boundary, each sealed by the outer boundary. The union is finite and sealed by the outer boundary. Chord.earlier_disk applies this to every filled disk with rim on the earlier part. Chord.earlier_unit checks the rim inclusion by the unit's first and last word indices. ContactPair.contains_unit also puts a local disk strictly inside the full frame when its interval lies in the open middle interval. The outer frame rim is excluded from the local disk by the long tails and exterior access.

## From the floor to the vertical band

Use the full floor interval without shortcuts. Let $x,y$ now denote the nominal right and left abscissas. Suppose the two selected insert letters are at most $x-y+H$ steps apart in the word. Each lies within $10E$ of its nominal point by integrality. Any registered site $z$ between them then satisfies

$$
 \|z-(y,0)\|+\|(x,0)-z\|\le x-y+H+20E.
$$

The two summands dominate the $x-y$ axial projection on the first displacement and the horizontal projection on the second. Hence $z_2\ge-H-20E$. The horizontal projections in both directions also give $y-(H+20E)/2\le z_1\le x+(H+20E)/2$. Both targets lie within $R/10000$ of the midpoint. If $5000(H+20E)\le R$, the chord is in the central strip. By full frame enclosure, the height bound from [the roof proof](FRAMES.md) applies there, giving $z_2<5E$. The upper bound uses the frame because a path of the allowed length can climb.

Every intervening roof vertex has elapsed time between the two registered wall times, including both ends of the closing edge. Thus its absolute height is below $5E$. In a nonempty finite sealed region a site of maximal height must be on the boundary, since there is always a unit step vertically up in the recovered lattice chart. Likewise for the minimum. Both height bounds therefore pass to the entire earlier insert and every enclosed disk.

For Section 9 take $T=T_0$ and allow $H=2M+(40+q)T$ against nominal coordinates. This gives ten spacings of slack over the manuscript estimate against actual coordinates. The length inequality is required for all H choices within the copy blocks. FloorScale uses $q\ge47$, $E\le T$, $m=10^6(q+1)T$, $m\le M$, $40000M\le R$. These imply the strip condition and $10000(H-2M+20E)<m$. Clearing denominators gives $-20000M-m<10000z_2<m$, the desired normalized band. Floor.protect proves it simultaneously for all earlier sites and disks starting from a fold with doubled deficit below $2n$ and $k\ge200n$. Its hypotheses on the explicit reduction word, including the lengths for both floor groups, remain to be proved by the construction.

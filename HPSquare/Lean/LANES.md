# Local lattice paths at the printed distances

Lean companion to [the geometric review, Section 6](../REVIEW_APX.md#6-are-the-prescribed-lengths-and-end-contacts-realizable). These results construct whole **individual spacers**, including the initial and final H sites. The constraints on different spacers have yet to be combined.

## Joining vertex lists

Draw.Run represents $n$ distinct sites in a specified region, in order, with unit axial steps. This counts $n-1$ edges. Run.splice concatenates runs with disjoint regions and adjacent final and initial vertices. The two lengths in vertices add. This convention avoids special cases when one constituent is a single site, such as a shoulder of length zero. The code also provides reversal and injective maps that preserve unit steps.

The rectangle with origin $(x,y)$, width $w$ and height $h$ consists of the integer sites with $x\le X<x+w$ and $y\le Y<y+h$. Here $w,h$ count sites.

## Entering and leaving a rectangle through neighbors

On two successive rows traverse the full first row east and the second west. The row endpoints at the far side are adjacent. Concatenating pairs gives a snake on any positive even number of rows, from the first leftmost site to the last leftmost site. Transposition gives the column version.

For even width $w$ and height $h\ge2$, specify any adjacent pair at offsets $a,a+1$ in the first row. From $a$ traverse that row to the left edge. Move to the next row and traverse all remaining rows by the column version, finishing on the right edge next to the unused part of the first row. Return along it to $a+1$. The count is
\[
                (a+1)+w(h-1)+(w-a-1)=wh.
\]
The two one-site end cases are included. This direct path proves Run.edge without cutting a cycle.

For the wall, the width may be odd, the height is even, and the entrance is the leftmost site. Traverse the left column, then the remaining rectangle by the reversed row snake, ending one site to the right of the entrance. This visits $h+(w-1)h=wh$ sites. This is Run.corner.

## Inner and outer paths

Use inner baseline $y=-1$ and outer baseline $y=0$. If the rectangle begins at height $s$ with the specified adjacent endpoints at abscissas 1 and 2, run two stems at those abscissas, each from height $-1$ through $s-1$. Prepend $(0,-1)$ and append the baseline from 3 to the final abscissa $d$. These pieces are disjoint. Including the rectangle, Run.detour gives
\[
  1+2(s+1)+wh+(d-2) = d+2s+wh+1
\]
vertices. The verified parameters and resulting edge lengths are

| Spacer | $d$ | $s$ | $w$ | $h$ | Inner edges | Outer edges |
|---|---:|---:|---:|---:|---:|---:|
| Activation | 118 | $H+1$ | $z$ | $z$ | $118+2H+2+z^2$ | $4(z+1)+2H-118$ |
| Numbered | $V$ | 0 | $V-2$ | $V$ | $V^2-V$ | $3V$ |
| Wall | $S$ | 0 | $S-1$ | $S$ | $S^2$ | $3S$ |

For a numbered mark or the wall use the outer path up the left side, across the top at height $d$, then down the right side. For the activation set $H$ to the printed rise and let $\ell=118-(z+1)$ at the first activation or $0$ at the second. The inner rectangle starts at $x=\ell+1$. The offset is $a=-\ell$. Since $z>118$, both specified sites exist. The outer path reaches height $H$ at abscissa 0, goes to $\ell$, goes up to $H+z+1$, traverses the top to $\ell+z+1$, goes down to $H$, returns to abscissa 118 and descends. The two shoulders have combined length $z+1-118$. The separation proof checks the full allowed regions of these paths, including both endpoints and both choices of overhang.

## Checking the word

Reflect the lower pair by $(x,y)\mapsto(x,-y)$ and translate the upper pair by $(0,4)$. They lie respectively below and above the straight central row at height two. Within each pair the inner and outer regions are disjoint. Draw.Parallel gives five injective unit-step paths and mutually disjoint allowed regions, with the initial and final H sites precisely at offsets 0 through 4. For the wall use the lower pair and straight rows 2 and 3.

Plan.activation_lanes, Plan.numbered_lanes and Plan.plain_lanes use the exact program entry on every row. The activation uses Plan.Scaled, already proved for Instance.plan. Plan.wall_run and Plan.wall_exclusive check the four rows at the wall spacer. The template for a changed token is to be used at the destination radii with [the corrected times](PASSES.md). Its displaced internal H sites need no placement guarantee. A proof joining the individual runs must identify the common endpoints between successive spacers and prove there are no further collisions.

## Assembling arbitrary straight sections

For each lane $r$ use the clock $C_r(k)$ obtained by summing the first $k$ printed distances in rank order. It is strictly increasing. The horizontal coordinate of column $k$ is $X(k)=C_2(k)$ for all five lanes. The trace for lane $r$ goes through $(X(k),r)$ at time $C_r(k)$. These are local coordinates and times, so the large common prefix may later be translated away. Only clocks within the interval in use are constrained.

Draw.Reads.join glues two injective unit-step traces by identifying their common endpoint in time and space. The permitted regions must intersect only there. Draw.Ribbon.assemble applies this successively and proves disjointness across lanes from the same test on individual spacer regions. In particular it retains all intermediate ranks. Verifying that each whole lane has the right total length alone would not provide this information.

### The intersection test

Each region is the full allowed region of its local template, translated by $X(k)$. Classify a putative intersection of spacers $i<j$ by its height $y$.

* At $-H<y<4+H$, both regions project into their own closed intervals $[X(k),X(k+1)]$. For the activations this follows because the shoulders do not start until height $H$ measured outwards from the outer lanes. Strict increase forces $j=i+1$ and the common abscissa $X(j)$.
* Outside $0\le y\le4$ only an activation or numbered mark can occur. Their indices are pitch slots with pitch at least three, so consecutive spacers cannot meet there. Within $0\le y\le4$ the possible intersection is exactly one of the five common endpoints. The local disjointness of the templates forces both occurrences to be in lane $y$.
* At $y\le-H$ or $y\ge4+H$, only activations can occur, by the upper bound on every numbered width. An activation at $k$ has projection within $[X(k)+\ell,X(k)+\ell+z+1]$. Within a group the first such interval ends at $X(k)+118=X(k+1)$, and the second starts strictly later. For distinct groups use the next argument.

For group $j$ let $b_j,f_j$ be its backward and forward slots. Every high point from this group has abscissa between $X(b_j)-z_j$ and $X(f_j)+z_j+1$. Between $f_j$ and $b_{j+1}$ the center advances by at least the sum of the two movements in block $j+1$. If that sum is at least $z_j+z_{j+1}+2$, the two closed bounding intervals are strictly separated. Plan.clear_later propagates this strict separation between any two groups in the section, using only the intervening joints. Plan.straight_ribbon combines the three height cases and constructs the five traces.

### Actual intervals

Plan.rail_ribbon checks the movement test on both complete rail interiors. Plan.marks_ribbon gives the portion between the two movements of a block. Instance.joint_margin proves the test throughout the printed mobile list. Inside a piece the movement sum is the two radii plus $4w$. The frame bridge pays at least $88Z+4w$ and each radius is at most $44Z$. A flexible movement has $J>10^6 Z$. Instance.straight thus gives an unconfined straight drawing for every nonempty interval in any programmed list, including Instance.frame_train from the first frame to the last. The full mobile list cannot simply be used in this straight form in the confined strip. The interpiece movements still have to turn and visit the assigned positions.

## Occupied regions and the axial approach

Use the local coordinates above. Plan.covers_interval encloses a straight section of complete groups in the union of

* the band $-H<y<4+H$ over the closed interval between its initial and final abscissas, and
* one square per group $j$, centered at $(X(\mathrm{startRank}(j)),2)$ with radius $z_j+2w$.

The low part follows from the projection bound. For a high point, the corresponding activation is in a group included in the section. The distance from the group origin to its activation along the center lane is at most $118N$, since each intervening center spacing is 118. This quantity plus the shoulder allowance fits in $2w$, as does the vertical excess $H+3$. A straight portion containing just the four marks has the sharper extent $-0.251w\le y\le4+0.251w$ and length $w+118(19g-5)$. Plan.mark_times proves the full duration on each of its five lanes by removing the two movements from the joint sum.

Suppose an incoming route for lane $r$ is confined to the line $y=r$ at or before the initial abscissa whenever it enters this union. At height $r$ every occupied site of the ribbon projects into the closed longitudinal interval. Hence the intersection is confined to the initial site, and this site belongs to lane $r$ alone. The exit version follows at the other end. Plan.only_port proves both tests and Instance.approach_of_axial specializes the entrance test to the [token splice](PASSES.md).

## Exact displacement and the pass spacing

In the mobile program write $E=5w+118\cdot93$. For a straight piece with radii $r_j$ and initial center $x_0$, group $g$ has center
\[
                 x_0-r_0+2\sum_{j<g}r_j+r_g+gE.
\]
This follows by adding the printed flight between successive centers. Instance.original_center proves the identity for printed pieces and Instance.destination_center for the retargeted token. Across frames the ideal left edge advances by the frame width plus $L$. The movement pair pays $88Z+L+4w$ between the two radius-$44Z$ terminals. Thus the excess at square $g$ of zero-based frame $i$ is exactly $(10i+g)E$ from the initial placement, with no rounding at each new frame. This is Instance.frame_center.

Use the largest even lattice spacing at most the manuscript value for $k=m+2q$ objects,
\[
        D_p=2\left\lfloor L/(32(k+1))\right\rfloor .
\]
Size.pass_round proves $16(k+1)D_p\le L<16(k+1)(D_p+2)$. This fixes one rounding convention for all passes. Set $U=1000(t+1)w$ where $t=40m-15q$. The generator has $10^{12}(m+1)^2w\le L$, while $k+1\le3(m+1)$ and $t+1\le40(m+1)$. Consequently $10000U<D_p$. Since $w\ge100$, $E\le120w$ and $nE+2w<U$ for $n\le t$. These are Size.pass_large and Size.excess_bound. They bound the total enlargement and drift over even the longest sequence of mobile groups.

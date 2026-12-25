# Long paths in the ordinary and sliding hexagons

## Verified outer boundary

Use coordinates relative to the slot line, with both L slots at $(0,0)$ and $(w,0)$. Write $a$ for the nonnegative magnitude of the leftward shift of the center, so $a=-z$ in Section 6. This letter is independent of the name of the first interior slot in the manuscript. Assume $K>0$ and $0<w\le R-a$.

Place the center at $(-a,-K-R)$. Descend $K$ steps from the first slot. Relative to the center, traverse the [rim](TriAPX/LongArc.lean) with integer time $q$ increasing from $-a$ to $6R-(a+w)$.

| Interval | Relative position |
|---|---|
| $[-a,0]$ | $(-q,R)$ |
| $[0,R]$ | $(-q,R-q)$ |
| $[R,2R]$ | $(-R,R-q)$ |
| $[2R,3R]$ | $(q-3R,-R)$ |
| $[3R,4R]$ | $(q-3R,q-4R)$ |
| $[4R,5R]$ | $(R,q-4R)$ |
| $[5R,6R-(a+w)]$ | $(6R-q,R)$ |

Successive formulas agree at common endpoints. Each step is a unit edge. Equality of two positions forces equality of the times on the same side or at a common endpoint. The two top portions could otherwise agree only at times differing by $6R$, which is excluded by the positive opening. All sites have gauge $R$ relative to the center. On the top line $y=-K$, the absolute horizontal coordinate satisfies $x\le0$ or $x\ge w$.

Ascend $K$ steps from the final point. Each descending or ascending segment is on or above the top line and can meet the arc only at its assigned endpoint. The two legs have distinct abscissas. [Shell.boundary](TriAPX/BoundaryLeg.lean) is thus simple and has length $6R-w+2K$. It avoids every site strictly inside the hexagon, and it avoids the vertical approaches with $0<x<w$ and $y\ge-K$.

[Outer.avoid and Outer.touch](TriAPX/RackBoundary.lean) apply this path to cut $7k$. The arc is below the short joins since $K=100J$. The legs use the two abscissas reserved for L. At height zero the only contacts with the slot-to-slot visits are the two intended endpoints, by the slot permutation.

[Outer.joined](TriAPX/LongClock.lean) concatenates both flanking visits with the path. The distance from the previous last H to the next first H is $6R-w+2K$ plus both socket margins and two steps. Since $w<J$ and each whole visit is shorter than $J/4$, the distance lies in $[6R,6R+4K]$. For fixed radius and rack it is independent of the shift, including both extreme values.

## Verified interior sweep

Write $x_l,x_r$ for the interior slots, with $0<x_l<x_r<w$, and $r=R-1$. The sweep starts at relative top coordinate $x_r+a$ and returns to $x_l+a$. Count the $2r$ traversed rows from the top starting with row zero. On row $i$ the number of nonreserved sites is $r+\min(i,2r-i)$. Their sum is $3r^2$. The first row starts partway along, losing $x_r+a-1$ sites. The reserved return contributes $2r$ sites and the top finish contributes $x_l+a$. Thus the expected site count is $3r^2+2r+1-(x_r-x_l)$. [SweepRow](TriAPX/SweepRow.lean) works with the shifted abscissas $A=x_l+a$ and $C=x_r+a$, allowing $0<A<C\le r$. At row $i$ the full interval runs from $L_i=\max(-r,-i)$ to $H_i=\min(r,2r-i)$. Use $[L_i+1,H_i]$ except at the top, where the interval is $[C,r]$. Traverse even rows to the right and odd rows to the left. From an even row the next visit starts at $H_{i+1}$, whose difference from $H_i$ is zero or minus one. From an odd row the corresponding difference is $L_{i+1}-L_i$, again zero or minus one. Hence both transitions are lattice steps.

For the clock, let $Q(i)$ be twice the sum of $H_j-L_j$ for $0\le j<i$. The [integer calculation](TriAPX/SweepCount.lean) verifies the increment directly for
$$
Q(i)=
\begin{cases}
  2ri+i(i-1) & i\le r,\\
  6r^2-2r(2r-i)-(2r-i)(2r-i+1)& i>r.
\end{cases}
$$
The [descent](TriAPX/Descent.lean) through row $i$ has length $Q(i+1)/2-C$. It starts with $r-C$ steps and each new row contributes one downward step plus the width of the nonreserved interval in steps. Distinct heights ensure disjointness, even for a top segment of length zero. The last row is odd, so the path ends immediately to the right of its reserved site.

Step left and follow the [return path](TriAPX/SweepReturn.lean). Each ascent has horizontal displacement zero or one. On the top line the return ends at $A<C$, avoiding the first segment. Including the step left and the last horizontal segment adds $2r+A$ steps. [Sweep.fill](TriAPX/SweepFill.lean) gives exact equality of the visited set with the disk minus the two indicated omissions. The total step count $3r^2+2r-(C-A)$ is independent of translation.

## From the first slot to the last

[Inset.path](TriAPX/InnerLegs.lean) starts at $(x_r,0)$, descends to $(x_r,-K)$, steps into the sweep, then leaves the sweep with one upward step to $(x_l,-K)$ and climbs to the slot line. The sweep lies strictly below the two vertical segments. It is inside the inner disk, while both vertical segments are in the opening of L. This proves disjointness from the entire L path. The length of G is
$$
 2K+2+3(R-1)^2+2(R-1)-(x_r-x_l)=3R^2-4R+3+2K-(x_r-x_l).
$$
In particular, omitting both end sites still leaves at least $3R^2-4R$ sites, since $x_r-x_l<w<J<K$. [RackInterior](TriAPX/RackInterior.lean) checks the two slots and direction at cut $6k$. At height zero only the intended visits can meet G. Below the line every short join misses both reserved columns and stays above the sweep.

[Outer.cut](TriAPX/RackCut.lean) chooses G at $6k$, L at $7k$, and the short path elsewhere. The visits are pairwise disjoint, as are the connectors. The only possible common sites between the two classes are the prescribed consecutive endpoints. For any collection of paths with these properties, [Spine.build](TriAPX/SpineBuild.lean) successively appends a connector and the next visit. At each append the common endpoint occurs just once. Induction retains a cover by the pieces so far, their last endpoint, and the trace of every completed visit. Writing $V_i$ for visit $i$, $C_i$ for the connector just before it and $|P|$ for a step count, the start times satisfy
$$
 t_0=0,\qquad t_i=t_{i-1}+|V_{i-1}|+|C_i| .
$$
This also proves that the time of the final endpoint and all visit times depend only on the lengths.

[Outer.core](TriAPX/RackCore.lean) applies this to the $8k$ visits. Each strip trace starts at its visit time plus the incoming margin and ends strictly before the end of the visit. Thus these intervals are strictly separated. Both long paths have lengths independent of the horizontal displacement. All strip times and the whole path length are therefore unchanged when sliding the hexagon at fixed rack and radius. [RackTime](TriAPX/RackTime.lean) subtracts consecutive H times in this actual walk. The difference equals the old outgoing margin, the new incoming margin, the connector length and two extra steps in total. This gives $[3,J)$ on a short join, $[6R,6R+4K]$ on L, and at least $3R^2-4R$ strictly intermediate times on G.

## External leads and clearance

Retain the relative slot coordinates and write $X,Y$ for the first and last slot abscissas. Then $-J<X<0<w<Y<J$. [RackRegion](TriAPX/RackRegion.lean) splits the path into the visits in $|x|<J,0\le y<J$, the lower connections in $X<x<Y,-K\le y\le0$, and sites in the large hexagon at $y\le-K$. Indeed every short join is strictly between the two free slots. The same holds for the four vertical approaches to the hexagon.

Put $e=25J=K/4$. From $(-e,l)$ descend to height $-J$, go right to abscissa $X$, then ascend to the first slot. From the last slot descend to height $-J$, continue right to $e$ and ascend to $(e,r)$. Here $l,r$ are arbitrary nonnegative heights. Each [lead](TriAPX/Lead.lean) is simple by its three straight pieces. They have disjoint horizontal intervals. Neither can touch the middle region or disk. Each can meet the visits only at its assigned slot, since its outer column has $|x|>J$ and the horizontal part has negative height. [Stubs](TriAPX/Stubs.lean) thus joins them to the core. The lengths are $l+27J+X$ and $r+27J-Y$.

Translate by $(0,-2K)$. [UnitTrace](TriAPX/UnitTrace.lean) carries every visit time forward by exactly the incoming lead length. [UnitZone](TriAPX/UnitZone.lean) and [UnitClear](TriAPX/UnitClear.lean) give two applications.

* With $l=r=2K$ the only sites on the baseline are the ports $(\pm e,0)$. All others are below it. Outside the disk the whole path lies in $|x|\le e,-3K\le y\le0$. Inside, the center is $(-a,-3K-R)$, so $|x|\le 2R$ and $y\ge-3K-2R$. The combined box bound uses $e\le 2R$.
* With $l=K,r=K+e$ and $a=0$, the disk satisfies $-y,x-y\ge3K$. Outside, only the two port columns can rise to $J-2K$ or higher. The left column has $y\le-K$ and the right one $x-y\ge K$. Equality at the corresponding upper endpoint gives exactly the two sites in the closed radius-$K$ ball. Everywhere $-y,x-y\ge K-e$.

For the [length estimate](TriAPX/NetClock.lean), subtract each long connector's full slot-to-slot length once it has been crossed. The remaining elapsed time at the end of visit $i$ is nonnegative and less than $(i+1)J$. Each new visit adds less than $J/4$ and each short connector less than $J/2$. The two leads together take less than $5K$ when $l,r\le2K$. With a further $2K$ for a bridge, the ordinary frame outside the two long H-to-H intervals therefore costs less than $8kJ+7K$.

For $k=1$ the two long connectors together have length strictly above $3R^2+2R+2K$ and at most $3R^2+2R+4K$, by their exact formulas. The rest of the local path takes less than $6K$. [UnitBudget](TriAPX/UnitBudget.lean) gives $2R^2<\lambda<4R^2$ already for $K\le R$.

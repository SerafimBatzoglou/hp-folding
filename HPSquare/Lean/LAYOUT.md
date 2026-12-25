# The mobile layout in lattice units

This is the Lean companion to the construction in [WELLS](../WELLS.md#packing-from-a-perfect-matching) and [PASSES](../PASSES.md). Use the coordinates of the empty mobile strip. Write $Z$ for one manuscript unit, $L=\lambda Z$ and $U=1000(t+1)w$ for the [proved error allowance](LANES.md). All displayed radii and lengths are in physical lattice units.

## Horizontal allocation

Index the frames by $f=0,\ldots,m-1$. Let their widths be $W_f$, and let $e(f,j)$ be the left edge of square $j$ in frame $f$, with $e(f,10)$ the last right edge. Lean uses
\[
 e(f,j)=800Z+\sum_{a<f}W_a+fL+\sum_{b<j}2r_{f,b}.
\]
The next frame starts $L$ beyond the last right edge. Every bar is at least $60Z$ wide. The last frame ends at $800Z+F+(m-1)L$ with $F$ the total width of all frames in lattice units.

For a source token, take its host frame and destination label from the assigned slot. Its supporting interval is one of $[1,3),[4,6),[7,9)$ in **square indices**, according as the destination is the first, second or third label of the frame. A cover gets the interval $[1,9)$ on its own unchosen frame. The assignment bijections make it impossible for a cover to share a frame. If two tokens share a frame their intervals have at least one whole intervening bar. On different frames at least the two terminals separate the intervals.

Write $[a,b]$ for the physical horizontal span of the assigned supporting bars. A token with destination parameter $u$ has support width $120Z+4u$ and width $120Z+4u-4L$. Place it at $[a+2L,b-2L]$. A cover has width $510Z$ and its support width is $W_f-176Z$. Inset it symmetrically by $(W_f-686Z)/2 \ge Z$. The arithmetic uses the actual widths from the matching instance. The endpoints $\ell,r$ are even lattice coordinates in both cases. The enlarged columns $[\ell-L,r+L]$ retain at least $60Z$ horizontal separation by Assignment.column_gap.

## Vertical allocation

The frame axis is $44Z+L/4$. The token bottom is $B=74Z+u+3L/4$, and the maximum radius is $13Z-u/2-L$. This is the end radius, and the other radii fit by the label bounds. For the cover $B=165Z/2$ and the radius is $17Z/2$. Add the radius to $B$ for the center height, and again for the top. In each case the center height is even and strictly between $86Z$ and $92Z$, and the top is at most $100Z-L$.

On a token support the frame radius is exactly $30Z+u$. A cover support has maximum radius $38Z$, since neither terminal is present. Thus each supporting square has ideal top at most $B-L/2$. These are Assignment.levels and Assignment.support.

## Why bars elsewhere cannot interfere

Expand a frame square's horizontal projection by $U$ at either end. The pass inequalities give $100000U<L$. Every point of the enlarged object column remains at least $L$ inside the supporting interval. By order of frame edges, any expanded square reaching the column must belong to its host frame and must be a supporting bar. Assignment.support_only proves this directly. No assumption about the order of visits or about a perfect matching is needed.

## Actual occupied lattice sites

Draw.Ribbon.carry transports all traces, their intermediate positions and allowed regions by one injective adjacency-preserving map. The frame row goes east at height $44Z+L/4$ on its center lane. Place its first center at $844Z$. By Instance.frame_abscissa the actual center of bar $g$ in frame $f$ is
\[
             e(f,g)+r_{f,g}+(10f+g)E
\]
where $E=5w+118\cdot93$. The enlarged square lies within the projection of that bar padded by $U$, with the same padding in height. For the shallow part use the first and last terminals to bound its horizontal span. The result includes all bridges between frames. All frame-row sites have $799Z<x<801Z+F$ and $L/5<y<89Z$. Assignment.train_under bounds their height in the column of object $i$ by $B_i-L/2+U$, including the shallow sites.

For each top object use the source start rank and number of groups. Use the retargeted plan for a token and the original plan for a cover. Draw west by a half turn so that the first square's eastern edge lands on the ideal right edge $r$. Each successive center moves left from its ideal location by exactly the accumulated excess. Hence the enlarged squares fit within $[\ell-U,r+U]\times[B-U,T+U]$, where $T$ is the ideal top. The same holds on the shallow portions, since the drift and the final group length are covered by the allowance. Assignment.mounted gives the actual clocks of the rendering, and Assignment.top_room covers every site of all five paths, including their endpoints.

Because $100000U<L$, the enlarged rectangles are contained in the respective columns, strictly below $100Z-L/2$ and strictly above the frame row in those columns. Assignment.train_separate and Assignment.top_separate give separation for arbitrary assignments. They concern the frame row and object interiors, including all internal junctions. The routes **between** the frame row and the objects and between different objects still have to be joined to these paths and checked against the same regions.

## Regions for all passes

Number the passes from 1 to $2k$ and let $a$ be the odd pass of a given object, in word order. Write $D$ for the even pass spacing from [LANES](LANES.md), $U$ for the error allowance and $L$ for $\lambda$ in lattice units. On pass $t$ put $v=tD$, $Y_t=100Z-L/2+v$. Then $D\le v<L/8$ and successive levels differ by more than $2U$.

Reserve the band $Y_t\pm U$ outside the columns. In a column $[\ell-L,r+L]$ always require $y\le Y_t+U$. Impose the following extra rules.

* For $t<a$ set $c=\ell-L+v$, $d=r+L-v$, $b=B-3(L/8)+v$. Below the band allow only $c-U\le x\le d+U$ and $y\ge b-U$. At **every** height with $c+U<x<d-U$ require $y\le b+U$.
* For $t=a$ allow sites below the band only in the visit rectangle from $\ell-L/2-L/16$ to $r+L/2+L/16$ and above or on $B-U$. This includes every occupied site of the mounted object.
* For $t>a$ stay in the band.

Suppose passes $t<u$ shared a point. It must lie below the band of $u$, in a unique column where $u\le a$. The rectangle for $u$ lies strictly inside the horizontal interval $(c+U,d-U)$ for $t$ and strictly above $b+U$. For an earlier dip this follows from $(u-t)D>2U$. For the visit it follows from $v<L/8$ and $100000U<L$. The height rule for $t$ gives a contradiction. This is Assignment.pass_separate. All bands clear the frame train, and even the lowest allowed point of a descent is above $B-L/2+U$ in that column. This proves Assignment.pass_train.

On the visit descent at $x=r+L/2$, the two adjustment paths use heights $98Z$ to $99Z$ and $93Z$ to $94Z$. Rotate the four numbered marks south from $96Z$ by $(s,t)\mapsto(x+t-2,96Z+s_0-s)$, where $s_0$ is their first longitudinal coordinate. The verified drop is $w+118\cdot52<Z$. Every site lies strictly above $95Z$. All three constructions stay within $L/16$ of the descending line, clear of the object and within its pass region. These checks place the components separately. Their connecting runs and the final movements on the prescribed word clocks still require proof.

## From regions to five actual paths

Cut a horizontal interval at $x,z$ with $x\le z$, avoiding the open interior of each column where this pass has an earlier dip. For eastward motion take the signed offset $e$ between $-2$ and $2$. On a column with sides $u,v$, verticals $c,d$, base $b$ and pass height $Y$, the polyline is
\[
 (u,Y+e),\ (c+e,Y+e),\ (c+e,b+e),\ (d-e,b+e),\ (d-e,Y+e),\ (v,Y+e).
\]
The five closed segments meet consecutively at the four displayed turns and have no other intersections within the lane. For $e<f$, the verticals of $f$ are strictly inside those of $e$, the lower horizontal of $f$ lies above that of $e$, and the upper runs of $f$ clear both verticals of $e$. The upper runs of $e$ end before reaching the verticals of $f$. Draw.Dip.walk and Draw.Dip.separate check all cases on lattice sites. The net horizontal contribution is $v-u$ and the two verticals add $2(Y-b)$ regardless of $e$.

Draw.Across.join glues crossings at a boundary line. Each lane uses that line only at its designated endpoint, so adjacent crossings meet only at matching endpoints of the same lane. Assignment.sweep takes the leftmost remaining dip by physical coordinate, crosses the preceding empty interval, follows the five polylines, then recurses with that column removed. All intervening straight portions, including later passes over already visited objects, satisfy the pass rules. The number of edges per lane is exactly
\[
 z-x + 2\sum_{i\ \mathrm{dipped}}(100Z-L/2-B_i+3(L/8)).
\]
The pass lift cancels in each depth. There are at most $3m$ terms of at most $26Z$ each. Between the two cuts $600Z$ and $F+1000Z$ the whole length is at most $1200(m+1)Z$, with parity $z-x$.

Assignment.return_sweep crosses the full interval for each even pass. Assignment.visit_sweeps crosses both intervals outside the visit column for each odd pass. All those endpoints are even in central coordinates. To go west, reverse the paths and use offset $-e$. The cuts at $600Z$ and $F+1000Z$ are internal junctions with room for the end turns beyond them.

## Links between consecutive visits

Assignment.shuttles supplies a simultaneous choice of all five-lane links from the **west boundary** of one visit column to the **east boundary** of the next. The terminals of the actual mounted object are farther inside. The approach and departure paths inside that column remain to be joined to the link endpoints.

Let $x=600Z$ and $z=F+1000Z$ be the gates. Put $c=400Z$, $d=F+1200Z$. Let $Y,U',V$ be the heights of the two consecutive visit passes and the intervening return, in traversal order, so $Y<U'<V$. With $e=r-2$ the lane offset, reverse the first sweep and use offset $-e$. The lane now heads west to $(x,Y-e)$. The left turn uses the vertical at $c-e$, then returns to $(x,U'+e)$. Take the eastward sweep at offset $e$ across the whole interval. The right turn goes from $(z,U'+e)$ to the vertical at $d-e$, then back to $(z,V-e)$. Use the reversed final sweep at offset $-e$.

Each turn has nested lanes. On the left a larger offset puts the vertical farther out and extends both ends of its vertical interval. On the right a larger offset does the opposite. The intervals of consecutive levels are long enough even when shortened by four. Open portions beyond the gates are disjoint from all the sweeps. The intersections on the gates are the indicated endpoints by the boundary condition in Draw.Tracks. The three sweeps are mutually disjoint by pass separation. Draw.through_sweeps verifies all junctions, including injectivity both within and between lanes.

In lattice edges the left and right turns cost
\[
  2(x-c)+U'-Y+4e,\qquad 2(d-z)+V-U'-4e.
\]
Thus they add $800Z+V-Y$ to the three sweep lengths, independent of the lane. This is even, and $0<V-Y<Z$. Assignment.shuttle_cost bounds each whole link by $4500(m+1)Z$.

For simultaneous disjointness classify every point strictly outside the two gates by its side. On the left its height lies between $Y-2$ and $U'+2$. On the right it lies between $U'-2$ and $V+2$. On either side the intervals of distinct links are disjoint. At and between the gates every point belongs to one of its three pass regions, including the endpoints of the turns. Distinct links share a pass only for successive links, on the common visit pass. One uses only the part at or east of the column's right side and the other uses only the part at or west of its left side. Since the column has positive width they cannot meet. This proves Assignment.shuttle_separate. The same argument excludes the open interior of each visit column **on its own pass**, including that object's marks and adjustment paths. Other passes are free to run below or above it. The frame train is between the gates and clears every pass. For a closed visit column on the visit pass, ShuttleRoom.ports proves a stronger statement. A common site must be the specific lane's west endpoint of the source column or east endpoint of the destination column. The intervening even pass cannot be a visit pass, and the portions beyond the gates cannot reach any column. The two westward sweeps pin the only remaining possibilities to their boundary endpoints.

### Independent finite check

Run `python3 -B check_shuttles.py` here. This regression uses compressed coordinates and all 872 physical orders for two through six objects. It constructs one center line per link without gate cuts, offsets its corners from the two incident directions, walks every lattice edge, and checks the endpoint identities, cost formula, pending-visit center lines and global absence of duplicate sites. The run checked 20,830 lanes, 22,245 dips and 58,372,200 site occurrences. It stresses spacing using close levels, short turns and small gaps. The full-size reservation check in `../check_passes.py` separately passed on 111 layouts with 80,796 turns. Both tests are external to the Lean proof.

## Paid paths inside a visit column

Assignment.visit_paths verifies the following calculation at the column endpoints. Use $a=\ell-L$, $b=r+L$, $V=\ell-L/2$, $X=r+L/2$. Write $Y$ for the visit height, $h$ for the object's central height, $E$ and $W$ for the abscissas of its mounted first and last H sites, and $M=w+118\cdot52$ for the numbered drop. Write $e$ for the signed lane offset. Throughout, distances count edges.

1. Start at $(b,Y-e)$, turn south at $(X+e,Y-e)$ and stop at height $99Z$. Use the first adjustment path to $98Z$, then go straight down to $96Z$. The cost outside that adjustment rectangle is
   \[
             b-X+Y-97Z-2e.
   \]
   Draw the numbered section from there to height $96Z-M$ with the original clocks.
2. Go down to $94Z$, use the second adjustment path to $93Z$, then go down to $(X+e,h-e)$. Go west to $(E,h-e)$. The cost outside this second rectangle, starting at the last numbered endpoint, is
   \[
             X-E+95Z-M-h+2e.
   \]
3. Leave the last H site at $(W,h-e)$ going west. At $(V-e,h-e)$ go north to $(V-e,Y-e)$, then west to $(a,Y-e)$. The total exit cost is
   \[
             W-a+Y-h.
   \]

Thus the first movement before a noninitial top object has exterior cost equal to the previous exit plus the intervening shuttle plus line 1. Line 2 gives the exterior cost of the second movement. For parity, every list step is even by Plan.legal_listStep. Plan.axis_even inducts on the central timer. The right edge and first radius in topOrigin are even. The numbered drop is even by the scale definition. For Size.Short add the fixed fan cost exactly once to each exterior cost. The first top object needs a separate link from the frame train.

For disjointness, at the upper eastern bend the vertical with larger offset lies farther east and begins lower. At the lower bend it also ends lower. Thus neither horizontal can cut through a different vertical. The western turns use opposite transverse shifts. Between the turns, the marks and fan paths have distinct height intervals. For a vertical connector at $X+e$, contact at the boundary height of one of these intervals is forced to the endpoint in that lane. This uses the inclusion of every lane's endpoint in its own support and exclusivity, even if a support contains other sites of that height. At the mounted body, pull the entry and exit through the half turn and use Plan.only_port separately on the two axial lines. Assignment.Shuttles.ports controls the junctions at $a,b$. Draw.Visit.Valid.parts proves that the three parts have no intersections except for the designated lane endpoints at their two consecutive junctions. Assignment.footprint_pass places all of them on the object's own pass.

To verify the allowance let $K'=(m+1)Z$. All columns are between the gates, whose distance is at most $1000K'$. Draw.Visit.Budget.outside bounds each of the three displayed costs by $1100K'$. Assignment.prefix_small bounds the preceding exit plus the intervening link by $8000K'$ using $1100+4500\le8000$. Thus either pure P movement has exterior length at most $10000K'$. Each fan has fixed cost at most $2Z$ by the bound on its transverse excursions. Their sum for one movement fits the base allowance $10^6(m+1)^2Z$. This proves Size.Short separately for each movement.

Instance.adjust_plain gives the first fan. Size.adjust with Assignment.bill_range gives the second. For a token the target is the payment derived from the two label durations. For a cover its own label makes the correction zero. Assignment.next_paths supplies both choices and all incidence conditions unconditionally for a visit after a preceding top object. The first visit uses Assignment.visit_paths with a prefix of even cost at most $8000K'$ per lane, constructed below. The [original-clock proof](PASSES.md#reading-a-mounted-visit-on-the-original-clocks) now covers the numbered section through the last mounted H.

### From the frame train to the first visit

For the first visit the prefix up to its eastern column edge consists of the frame exit, one right turn and the first westward sweep. With $R_f,H_f$ the last mounted frame H abscissa and its axial height, the cost before that sweep is $2d-R_f-z+Y_1-H_f-4e$. Here $d=F+1200Z$ and $z=F+1000Z$ are as in the turn proof.

To check the formula, extend the last frame H east to the gate. The length is $z-R_f$. The right turn adds $2(d-z)+Y_1-H_f-4e$. Use the reversed sweep from $z$ to the eastern edge of the first visit column. The result is even and bounded by $8000K'$ on each lane by Assignment.first_small, using the gate width and the sweep bound. It therefore pays for the actual prefix required by Assignment.top_row.

For clearance, the low portion runs below $46Z$. The whole of every pass is above $73Z$ by Assignment.pass_bounds. Apply Instance.train_axial on the low run. In the region strictly east of the gate, the climb stops before any later right turn begins. On the first westward sweep, a common point with any visit would have to belong to the first visit by pass separation. The sweep reaches only its eastern edge and every lane is pinned at that edge. A common point with an intervening shuttle would have to be on pass one and west of the first visit, which is impossible. Assignment.road_area formalizes this separation.

The actual descent and the climb with its sweep use exactly the one printed movement after Instance.trainEnd. Assignment.mobile_middle attaches them to both the frame train and the entire upper row. The result runs from the first H of the first frame to the last H of the last top object on the original clock. It carries an explicit bound on its support and the exact seam for the final departure.

### End movements

For the outermost two blocks put $s=(10g-1)118$, write $L_f$ for the first frame H abscissa, $D=F+1400Z$ for the last descent line, and $W_0$ for the full strip width. The two exterior lengths on entry from the left port are
\[
    409Z-s-2e,\qquad H_f-36Z-M+L_f-400Z+2e.
\]
For the final exit let $Y$ be the last odd pass height and $\delta$ the even step. After the last object's exit as in line 3, travel from its column edge $a$ to the left gate $x=600Z$, take the left turn, then run east and descend. All visits are complete, hence there are no remaining dips. The two exterior costs, excluding each adjustment interval, are
\[
  (W-a+Y-h)+(a-x)+(400Z+\delta+4e)+(D-x+Y+\delta-66Z+2e),
  \qquad 39Z-M+W_0-s-D-2e.
\]
These equations follow by adding the horizontal and vertical distances to the intersections of the offset axes. The first rising line has abscissa $400Z-e$ and the final descending line has abscissa $D+e$.

The independent comparison in `../check_passes.py` directly offsets and measures the full paths, then subtracts the straight length $Z$ of each reserved interval. It agrees with the formulas on 5,740 visit cost pairs and 1,110 end cost pairs, covering all 13,700 movement lengths in that suite.

### Left port and end ranks

The two ordinary runs both consist of 29 gaps. Indeed the mobile pitch is 3. From the rank just after the guard link through the first movement's starting rank, the difference is $10\cdot3-1=29$. At the far end the difference is $(39-29)3-1$ again. Every slot strictly inside either of these slot intervals has ordinary type, and the spaces between slots have ordinary type as well. This holds on every lane. For a clock $c_r$ starting at rank $a$, induction gives $c_r(i)=c_r(a)+118(i-a)$ throughout either run. Thus the physical length is 3422. Put each H at its exact clock position on a horizontal line. Every intermediate transverse adjacency holds.

The first outer movement pair has index zero. The pair at the other end has index $40m-15q$. To see that the latter starts at the last H of the last visit, evaluate the cumulative group count at object index $2m+2q$ (one past the last). There are $10m+15q+30(m-q)$ groups, also when $m=q$. Apply the next-mark rank identity. Both movements in either pair have duration $J$ on all lanes. The proof of the length and clearance of the four marks uses the group index directly and applies also when no following object exists.

For the initial rise rotate the west-south-west template by half a turn. This preserves the lane index. Use the adjustment intervals from $28Z$ to $29Z$ and from $39Z$ to $40Z$, with the marks beginning at $35Z$. The two lengths above are even and each is bounded by $10000(m+1)Z$. Choose the two adjustments independently for the exact remaining lengths. At each horizontal boundary with the marks, the movement uses just its own port. Since the full mark paths are mutually exclusive and contain their own endpoints, another lane cannot meet there. The two movements are disjoint by the positive height of the marked section.

The path from the left port lies between $25Z-2$ and $H_f+2$ and ends at $L_f=844Z$. At $x=0$ it contains only its respective starting port. At $x\ge600Z$ its only possible sites lie on the horizontal lines of height $H_f+e$. A meeting with the existing trace this low and this far west could only involve the train. Every train site is east of $799Z$. Apply Instance.train_axial to obtain exactly the common H on the same lane, even in the presence of an overhanging square. The last departure is above $73Z$ so its seam is unchanged. Assignment.mobile_left now runs from the left port through the last object's last H.

### Last return to the right gate

Every visit number is at most the last odd pass number. Hence neither the remaining part of that pass nor the following even pass can have an earlier-pass dip. Apply high_run on both. With $a$ the western edge of the last column, take a left return between the two heights up to abscissa $a$, then extend its upper line to the right gate $z$. The edge count including departure is
\[
  (W-a+Y-h)+2(a-400Z)+\delta+4e+(z-a).
\]
Here $W$ is the object's west port abscissa. The two straight portions, even where they overlap in horizontal projection, are on distinct passes. The extended turn lies in the zone for a shuttle starting with the last object. The proof of exclusion of earlier shuttles only uses membership of the two source objects, so it applies without a further destination. On the last odd pass, the only common site with the final visit can be its western column edge at the correct lane height. The trace preceding departure is strictly east of this edge wherever it occupies the last visit. The departure itself joins there.

The total is even on every lane. The extra return costs at most $2500(m+1)Z$, the departure at most $1100(m+1)Z$, so $4000(m+1)Z$ suffices. Assignment.prefix_run proves this route geometrically and Assignment.final_small bounds it. This entire prefix is above $73Z$ and reaches the right gate only at the final five ports. Wherever the earlier trace (through the last object's last H) reaches or crosses the right gate, its height is strictly below the final pass height minus two. For points on the gate itself this uses the strict pass separation with slack. East of the gate use the upper endpoint of each earlier right turn. The trace never extends past $F+1200Z+2$.

### Final descent and full mobile rectangle

Write $W_0=S-2400Z$, $z=F+1000Z$, $D=F+1400Z$, $d=L/16$ and $Y_*$ for the last pass height. Here $F$ is the physical frame sum, $L$ is the scaled gap, and all coordinates are lattice integers. From the exact printed span,
\[
W_0=F+1600Z+25w+118(A-31).
\]
The margin bounds imply $F+1600Z\le W_0<F+1601Z$, with $W_0$ even. In particular $D-d>F+1200Z+2$ and $D+d<W_0-3422$. This puts the full adjustment column beyond the earlier turns and leaves room for all 29 trailing ordinary spacers.

For each pure movement reflect the westward template across the vertical axis. Use template lane $4-r$ for physical lane $r$. The offset $e=r-2$ becomes $-e$ before reflection. This sends the incoming westward endpoint to $(z,Y_*+e)$ and its southward port to $(D+e,65Z)$. The marks themselves are drawn southward in physical lane $r$. This distinction matters because numbered spacers can have different lengths on different lanes.

Reserve the height intervals $[80Z,81Z]$ and $[40Z,41Z]$. The two lengths outside those rectangles, measured from the gate and from the last mark respectively, are
\[
(D-z)+Y_*-66Z+2e,\qquad
39Z-M+W_0-3422-D-2e.
\]
Both are even and at most $1000(m+1)Z$. Add the [return prefix](#last-return-to-the-right-gate) just to the first. In the auxiliary numbering this uses prefix length at $4-r$ for template index $r$. After reflection the involution recovers exactly the prefix length on the physical lane. Apply the independent adjustment theorem to obtain duration $J$ for each printed movement.

The prefix and upper bend both reach the gate only at the matching lane ports. All prefix sites are above $73Z$, so the combined movement still lies strictly above the mark section except at its ports. The second movement lies below it with the analogous port condition. The last 3422 edges join only the final five horizontal endpoints. Every point in the descent and final run lies at or east of the right gate. Where its abscissa is at most $F+1200Z+2$, its height is at least $Y_*-2$. The earlier trace through the last object obeys the opposite strict bound there. Only the prescribed common H on each lane remains between the two traces.

[Assignment.mobile](SquareHP/MobileDrawing.lean) joins the five complete walks. All sites have $0<y<100Z$ and $0\le x\le W_0$. Equality at a vertical boundary forces the corresponding port $(0,25Z+e)$ or $(W_0,25Z+e)$. This is the full mobile rectangle required by [RAILS](../RAILS.md#drawing-the-rails-and-leaving-a-free-rectangle). Its exterior, including the two guard links on each lane, is a separate task.

### Independent checks of the final movement

The coordinate replay in `../check_passes.py` passed on 111 layouts with 13,700 adjustments, including 1,110 pairs of end costs. The script offsets each center-line corner and measures the actual runs. Its comparison formula uses only the object and gate positions. As a negative control, Sanity.lean evaluates both extreme lanes through a toy descent and proves that using lane 4 of the reflected template for physical lane 4 would give the wrong length.

Six additional geometry stress cases passed with 1,880 adjustments, including 370 changed lane lengths. To reproduce these from the Lean directory run

    python3 -B - <<'PY'
    import sys
    sys.path.insert(0, "..")
    from check_passes import check, stats
    for m,q,chosen in [(12,12,set(range(12))), (24,1,{0}), (24,1,{23})]:
        frames = [(1,q+1,2*q+1) for _ in range(m)]
        tokens, covers = [], []
        for i in range(m):
            start = len(tokens) + len(covers)
            if i in chosen:
                tokens.extend(range(start,start+3))
            else:
                covers.append(start)
        for order in (tokens, tokens[::-1]):
            check(m, chosen, order+covers, {j:k+1 for k,j in enumerate(order)}, frames)
    print(dict(stats))
    PY

These stress repeated destination labels, the no-cover case and a single chosen frame at either end among 23 covers. The coordinate tests are independent of the Lean dependency graph.

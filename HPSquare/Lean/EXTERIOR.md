# Placing the rows between the guards

This is the realizing direction of [RAILS](../RAILS.md#drawing-the-rails-and-leaving-a-free-rectangle). The word, all clocks and the exceptions in the [mobile proof](PASSES.md#literal-h-indices-on-the-five-mobile-lanes) stay fixed. Coordinates here are integers in lattice units.

## Rail positions and bridge bands

Write $S$ for the span between the two inner guard columns, $Z$ for the unit, $w$ for the mark total and $K=1000w$. Here $K$ is the geometric lift in the drawing section of RAILS. The scale inequalities give $S\ge4000Z$, $Z>10000w$ and $w\ge100$. Define the two side heights and the two central heights by

\[
e_9=9+50Z+2K,\quad c_9=e_9-25Z,\qquad
e_{15}=15+50Z+4K,\quad c_{15}=e_{15}+75Z.
\]

Let $j=1050Z$. At an abscissa strictly between $j$ and $S-j$ reserve exactly the two central heights for the bridges. Strictly to the outside reserve exactly the side heights. At either boundary reserve both full closed transition intervals, $[c_9,e_9]$ and $[e_{15},c_{15}]$. These intervals are disjoint. [Board.tag](SquareHP/RailBoard.lean) assigns each site to the lower rail, bridge 9, mobile program, bridge 15 or upper rail by height relative to the two reserved intervals. It assigns bridge sites to the bridges themselves, including the four corners. This gives one separation test that works on either side of a jog and on the jog itself.

**Actual anchor positions.** Move the two already constructed straight rail ribbons so their center lanes start at $x=200Z$ at heights $6+25Z+K$ and $18+125Z+5K$. Plan.same_core puts the last H of each lane at $S-200Z$. At all ranks the central timer difference equals the central arm's elapsed time between the same two ranks. Both equal the sum of the printed center spacings. Thus the anchor offset lemma from the upper-bound proof also gives the physical abscissa of each anchor to within $[-26w,16w]$ of its station. The four stations are $500Z,900Z,S-900Z,S-500Z$. Even allowing $75Z+2w$ on both sides, each enlarged box lies strictly between a rail endpoint and the nearer jog. This is [Good.anchor_window](SquareHP/RailWindow.lean).

Every shallow rail site is within $2w$ of its center height. Even with the lowered or raised bridge in the middle, the $K$ lift differences suffice to place each such site strictly on the appropriate side. Tall sites belong to an enlarged anchor box, so only the side heights matter. A lower box reaches at most $6+50Z+K+2w$ and stays above row 3. An upper box reaches down to at least $18+50Z+5K-2w$. [Instance.mounted_rail](SquareHP/MountedRail.lean) gives both complete ribbons with every rank protected.

**Mobile placement.** Translate the five proved mobile paths by $(1200Z,25Z+3K+12)$. Their width is $S-2400Z$. On that entire horizontal interval both bridges are strictly in their middle portions. The translated paths have heights strictly between $25Z+3K+12$ and $125Z+3K+12$, so they receive the middle tag. Their ports have height $50Z+3K+i$ on row $i$. [Assignment.mounted_cores](SquareHP/MountedMobile.lean) gives one simultaneous placement for all 15 lanes, with no exceptions on the rails.

**Bridge paths.** Traverse the two side intervals and the middle interval horizontally and join them by verticals at $j,S-j$. Only the consecutive endpoints coincide, since the three horizontal projections meet just at their boundary lines. From $200Z$ to $S-200Z$ the count is $S-400Z+2|e_i-c_i|$. [Good.bridge](SquareHP/BridgeBands.lean) places each path in its own reserved band. Each side approach costs $200Z+e_i-i$. The sum of both approaches and the jog path is exactly the single printed spacer on the corresponding row. [CoreLinks](SquareHP/CoreLinks.lean) checks these two identities and all 30 links of the three programs.

## Between the inner guards

For each row $4\le i\le20$ put the vertical rise of the left approach at $a_i=100Z-i$. Run from $(0,i)$ to $(a_i,i)$, up to $i+h_i$ and across to the corresponding west port. Here $h_i$ is the lift of its band, shared by the five lanes of a program or specified individually for a bridge. The right approach is the exact reflection in $x=S/2$. These routes have the prescribed lengths even when traversed backwards. The length of each is its horizontal span plus the lift.

If $i<j$, then $0<a_j<a_i<200Z$ and $i+h_i<j+h_j$, by monotonicity of the lifts. To the left of $a_j$ the original heights separate the two routes. At $a_j$ and up to $a_i$ the lower route stays below the higher one, including both vertical segments. Beyond $a_i$ both have attained their strictly ordered final heights. This proves separation in each side strip, even on the boundary of a rise. [LinkSites](SquareHP/LinkSites.lean) also proves each route hits the vertical line of its own port only at that port.

On the closed strip $200Z\le x\le S-200Z$ every continuing approach receives its band's tag, as does the core it meets. Thus any two paths meeting there would belong to the same band. Within a five-row band the core already has exclusive lanes. An approach can touch the core only at its own port and the opposite approaches have disjoint horizontal ranges. [ThroughCore](SquareHP/ThroughCore.lean) glues the timed traces and accounts for both endpoint columns. Each bridge has only one lane. The four wall paths are mutually exclusive by the wall construction and stay at heights at most 3. All 17 higher paths stay strictly above 3, including in the side strips.

Set $b=G/2-1$ and $d_i=\mathrm{width}(i)-G/2$. The two inner guard H's have ranks $b,d_i$. For a wall or bridge these ranks are consecutive. In a five-row program they enclose the complete program and its two links. Sum the first $k$ printed intra-row spacings to obtain a clock for rank $k$ on each physical row, measured from the left irrespective of traversal direction. [Assignment.middle_rows](SquareHP/MiddleRows.lean) selects simultaneous injective traces between those ranks. Their supports are disjoint for distinct rows, their endpoints are $(0,i),(S,i)$, and the rank tables retain all prescribed body adjacencies except possibly at the assignment's sacrificed mobile ranks.

## Complete rows

Set $X=118b$. On every row, all printed spacings at indices $k<b$ and $k\ge d_i$ are 118. Indeed a special slot cannot occur before the first slot, and any slot beyond the final link has a slot number greater than $39+33t$, where $t$ is the local object count. Every test for a special slot then fails. For a wall or bridge the sole special spacer is at $b$. See [guard_spacing](SquareHP/GuardSpacing.lean).

Extend row $i$ horizontally to $(-X,i)$ and $(S+X,i)$. Use abscissa $-X+118k$ for the left guards and $S+X-118(\mathrm{width}(i)-1-k)$ for the right guards. The formulas agree with the middle at $b,d_i$. Equal distances from the appropriate end give vertical neighbors on every consecutive pair of rows, including across unequal widths. Between the two inner guards the table is unchanged. Thus [MiddleRows.columns](SquareHP/GuardColumns.lean) supplies all guard and body requirements for the same table.

A straight extension can touch the closed middle strip only at its own inner endpoint. That endpoint is already in the support of its middle trace, so disjointness there follows from middle exclusivity even if a wall path travels along the edge. Outside the strip the height determines the physical row. [GuardTraces](SquareHP/GuardTraces.lean) and [GuardSupport](SquareHP/GuardSupport.lean) establish unit steps and injectivity throughout.

Each actual path starts at height at most 20 and can gain at most its printed length in height. The length plus 20 is at most $E$ by the sum defining $E$, so every visited point has height below $R=2(E+1)^2$. Intersect the supports with this height bound. [Assignment.full_rows](SquareHP/FullRows.lean) gives the resulting simultaneous walks, the column certificate and the boundary property that every visit to either outer line has the height of that row.

## All exterior paths

Write $a=-X$, $b=S+X$. In order of the tape, walk east on rows $0,2,\ldots,20$ and west on rows $19,17,\ldots,1$. For $0\le i\le18$ put $r=R+20-i$. Follow the five straight segments from $(b,i)$ through
\[
 (b+r,i),\quad (b+r,20+r),\quad (a-r,20+r),\quad (a-r,i+2)
\]
to $(a,i+2)$. For odd $i$ use this walk in reverse. Its step count is
\[
 r+(20+r-i)+(b-a+2r)+(20+r-i-2)+r
 = S+2X+6r+40-2i-2.
\]
Between rows 20 and 19 travel east by $R$, south by one and west by $R$. Each free tail extends west by the printed tail length on its own row, 0 or 1. [ConnectorRuns](SquareHP/ConnectorRuns.lean) checks the order and counts for all 22 paths.

For $i<j$ the first arch has strictly farther side lines and a strictly higher top. Its right extension is below the lowest height of the second arch, and its left extension is below the second arch's left vertical and horizontal pieces. The left extension is on the opposite side of the slab from any right piece. This proves separation even when $i+2=j$. The turn stays closer than the nearest right vertical and strictly above every right extension. The tails are below all left extensions. [ArchOrder](SquareHP/ArchOrder.lean) checks the closed intervals.

Number each connector by the arm that follows it, with 0 and 21 the two tails. A row stays between $a$ and $b$ and below height $R$. Thus it can meet a connector only at a port on the corresponding boundary. Its own row number is determined by the height there. The order of the tape visits each physical row exactly once. Consequently [Rows.seam](SquareHP/ConnectorSeams.lean) identifies a meeting of arm $t$ and connector $k$ as either $k=t$ at the arm's entrance or $k=t+1$ at its exit.

## One fold on the printed word

Here and in [TapeInduction](SquareHP/TapeInduction.lean) the arm number $t$ is in tape order. Let $F_t,L_t$ be the word indices of its first and last H. Put $F_{21}=|w|-1$, the final P index. The first tail has $F_0$ steps, and the connector after arm $t$ has $F_{t+1}-L_t$ steps. These equalities follow from the original tick recurrence, so no join consumes an extra letter.

On arm $t$, let $c_t(k)$ sum the first $k$ spacings measured from the physical left port. The last clock value is $L_t-F_t$. Evaluate the row path at $j-F_t$ if $t<11$ and at $L_t-j$ otherwise. This preserves injectivity and unit steps, exchanging the ports in the latter case. By [the H clock identity](SquareHP/ArmClock.lean), for every H index $j$ on the arm the argument is exactly $c_t(k)$ for its true local rank $k$. [Rows.arm_timed](SquareHP/TimedArms.lean) thus realizes the table at every H, including ones whose transverse contacts are unprotected.

Inductively stop at $F_t$. The prefix has already traversed precisely the arms before $t$ and the connectors through $t$. Its support is contained in the union of their closed supports. The base is the first tail. The next arm can meet the union only at its entrance, since distinct rows are disjoint and connector $t+1$ is still absent. Append the arm. Connector $t+1$ is disjoint from all earlier connectors and can now meet the union only at the exit of arm $t$. Append it as well. In each append the two clocks use one common index for the shared port. No distinct indices can coincide across the two halves, because injectivity within each half forces any visit to that port to have the shared index. [Timed.combine](SquareHP/Timed.lean) also preserves both halves pointwise. Thus the invariant on the H placements extends to arm $t$.

At $t=21$ restrict this walk to the indices of the generated word. [Rows.place](SquareHP/WrittenFold.lean) supplies an injective nearest-neighbor fold with every prescribed H position. The endpoints remain free in the definition of a fold. Their particular positions are a choice for this existence proof.

## Both geometric bounds

Let $D$ be the ceiling, $q$ the class size and $m$ the list length. A matching $M$ has an assignment with at most $3(q-|M|)$ wrong labels. Combining the walk above with the [contact count](PASSES.md) loses at most $1752$ contacts per wrong label. [Instance.completeness](SquareHP/Realization.lean) therefore gives an actual fold with score at least $D-5256(q-|M|)$. A perfect matching gives optimum exactly $D$ by the upper bound.

[Instance.geometry](SquareHP/Geometry.lean) combines this with the [decoder](MATCHING.md) for the same word. Every fold of score $S$ satisfies $S\le D\le 20\,000\,000\,000m$, and its decoded matching has size at least $q-16000(D-S)-8\,003\,138$. The theorem takes just a balanced triple list. It has no hypothesis about a drawing, a decoder, or behavior of an optimal fold. Instance.manuscript_bounds derives the weaker constants of [APX Section 1](../APX.md#1-the-geometric-interface).

For a fold of ratio at most $1+a/d$ with $d>0$, multiply the construction inequality by $d$ and use $d\,\mathrm{OPT}\le(d+a)S$ and $S\le D$. This gives
\[
 d(D-S)\le d\cdot5256(q-|M|)+aD.
\]
[Instance.approx_loss](SquareHP/DecoderLoss.lean) substitutes this into the decoder estimate, and Instance.paper_loss gives the version with the manuscript constants. The running time of the two maps and the reduction to these lists from arbitrary APX problems are separate obligations.

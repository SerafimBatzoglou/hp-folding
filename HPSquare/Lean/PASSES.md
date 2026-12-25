# Realizing a matching in the one word

This is the Lean companion to [PASSES](../PASSES.md). All lengths below are integer lattice lengths. Write $L=\lambda Z$, $T=\tau Z$ and $R=(m+1)T$. The [matching input and word](MATCHING.md) are the same as in the decoder.

## Assigning pieces

Let $M$ be a feasible subset of triple indices. Choose a superset $S$ of exactly $q$ of the $m$ frames. A slot is a pair comprising a frame and one of its three token labels. This distinguishes different frames with repeated labels, even repeated triples. The slot count over any frame set $U$ is $3|U|$, since the three labels of a frame belong to distinct classes.

On the slots of $M$, projection to the second component is injective by feasibility and class separation. Reserve the tokens with exactly those labels. Deleting the reserved slots and their images leaves equal finite cardinalities. Extend the reserved injection by a bijection on the two complements. Match the $m-q$ covers bijectively to the unchosen frames. A wrong token maps under the inverse slot bijection to a slot outside $M$. Thus the number $b$ of wrong tokens satisfies
\[
                     b\le 3(q-|M|).
\]
This is Instance.assign. The bijections witness existence of a drawing assignment. The word generator has no matching argument.

## Spacers in a token

Work on any of the five mobile rows, in order of increasing rank. Let $p(a)$ be the base slot plus $3a$. Group $j$ starts at $p(29+33j)+1$ and ends at $p(43+33j)$. It spans 41 spacers. Exactly two positions, $p(31+33j)$ and $p(33+33j)$, are assigned activation lengths. The other 39 lengths are 118. The end rank equals $p(10+33(j+1))$. From there to the start of the next group are 58 spacers. There are two movements, four numbered marks with the original block index, and 52 ordinary spacers. The proof checks the quotient and remainder at every possible special slot, including the end link test. Plan.lane_sum sums these intervals in the literal program.

Five groups and four joints span $5\cdot41+4\cdot58=437$ spacers and therefore 438 H ranks. The preceding movement starts one rank earlier. Plan.window_width counts 438 **edges between ranks** from this extra endpoint to the last rank. The extra endpoint is kept.

## Exact change on each lane

For a printed token starting at group $j$, retain the original numbered marks. In each group the two activations together have a radius-dependent contribution of zero on the center row, $8r$ on an outer row and $2r^2$ on an inner row. Each intervening movement pair contributes $r+r'$ plus a fixed $4w$. Plan.print_cost derives the sum from the actual program. Plan.token_cost separates off the fixed terms, which include all the numbered marks.

The five radii for label $t$ are $a,b,c,b,a$ with $a=13Z-L-t/2$, $b=11Z+23t/2$, $c=12Z-20t$. These labels are multiples of eight. The adjacent sums total $94Z+5t-2L$. The sum of the radii is $60Z+2t-2L$. The squared sum is
\[
          2(13Z-L)^2+2(11Z)^2+(12Z)^2+2Lt+665t^2 .
\]
In particular the term in $Zt$ cancels. Strip.charge_diff factors the length at source label $x$ minus the length at destination label $y$ as
\[
 (x-y)\begin{cases}
  5 & \text{center},\\
  21 & \text{outer},\\
  5+4L+1330(x+y) & \text{inner}.
 \end{cases}
\]
Here $0\le x,y\le 3R$ and $0\le L\le R$. The slopes are in $[0,8000R]$. Hence the change $\Delta$ is even and $|\Delta|\le24000R^2<J/2$, using $J=100000R^2$.

The second movement before a token has printed length $J$. In the drawing give it length $J+\Delta$. Adding the lane cost at the destination radii now gives the exact printed distance including this movement. Instance.replacement locates both endpoints as actual H positions on the specified row, with this exact elapsed time in increasing rank order. The proof uses the reversed word index on the two backward rows. These identities specify how long the paths must be. Constructing all of the disjoint paths is a further obligation.

## Realizing the independent adjustments

Write $Q=Z/4$ and $d=L/1000$ in this section only. Both are exact integers with $Q\ge100$ and $d\ge1$. The generator has $Z=10^{12}(m+1)^6 T$, $T=100L$ and $T\ge10^{15}(m+1)^6$. Substitution gives
\[
     10\cdot10^6(m+1)^2 Z < J,\qquad 4000J\le LZ,\qquad J\le Qd.
\]
Thus for an even total base length $B$ including the fans, $0\le B\le10^6(m+1)^2 Z$, every even target $t$ between $J/2$ and $2J$ has the form $B+2k$ with $0\le k\le Qd$. Size.adjustment proves this in integer arithmetic.

Climb represents a unit-step injective path in a horizontal slab. Only the endpoint reaches the top level. Concatenation identifies that endpoint with the next starting point. All other sites in the two segments lie on disjoint levels.

Use coordinates with increasing longitudinal coordinate $y$. Start at $(i,0)$ for $-2\le i\le2$. At level 10 move the two outer lanes to $8di$, then at level 20 move the two inner lanes to $8di$. The center stays fixed. Reverse these shifts at levels $4Q-20$ and $4Q-10$ respectively, inner lanes first. The fixed cost is $4Q+2|8di-i|$. The first fan keeps each outer horizontal range outside the three inner offsets. During the inner fan the outer lanes stay at $\pm16d$. Draw.exclusive verifies separation by level for every pair of lanes.

Between levels $Q$ and $3Q$ use $Q$ successive pairs of horizontal levels. Spend $v=\min(k,d)$ of the remaining budget at the next pair. Walk $v$ steps right, one up, $v$ left, one up. The remaining budget fits the remaining pairs by induction. A choice of zero simply rises twice. The intervals $[8di,8di+d]$ are pairwise disjoint and the transverse extent is at most $17d<L/16$. Both endpoints of each full path retain the original offset.

Draw.independent constructs the five paths together, with injectivity across all lanes and all times, including their endpoints. Instance.adjust_plain and Instance.adjust_token connect them to the desired movement lengths and, for tokens, to the original word indices. Their remaining input is Size.Short for the lengths outside the rectangle. This requires even outside lengths and the stated upper bound after adding the fixed fan cost. The [mobile construction](LAYOUT.md#final-descent-and-full-mobile-rectangle) now supplies these bounds and verifies clearance at every adjustment.

## Recovering the lower bound from a drawing

The geometric obligation Assignment.Realizes asks for a fold of the printed word and a table of intended H positions indexed by physical row and local rank. The fold must agree with that table everywhere except the five mobile rows on the changed token intervals. Size.Columns requires unit vertical-neighbor distances along each guard column and along all five-row program columns outside these intervals. The right guards line up by rank from the right, accounting for different program lengths. The table can assign arbitrary values in the unused part.

For each wrong token, include every rank from the first group start through the last group end, inclusive. The preceding movement's initial H is outside this interval. Plan.risk_body keeps the interval in the mobile program. Plan.risk_sep separates intervals whenever their starting groups differ by at least five. Thus Assignment.risk_count gives exactly $438b$ ranks in the union, even when wrong tokens are consecutive.

Every odd-row H outside rows 11 and 13 at these exceptional ranks has two distinct prescribed neighbors. In a guard they are on the preceding and succeeding physical rows at the same rank counted from the relevant end. The only remaining odd-row ranks are internal to one of the three five-row lists, where both neighbors have the identical local rank. Each neighbor is an H of the word, and the spacer lower bound excludes consecutive indices. Each such H therefore has degree two. This uses only the prescribed positions on the retained part of the table.

Sum the deficits on the second color. Each unordered contact contributes exactly once to this side's degree sum. The damaged sites inject into $\{11,13\}$ times the exceptional rank set, and each costs at most two. Hence
\[
       D\le \operatorname{score}+4\cdot438b
          \le \operatorname{score}+5256(q-|M|)
\]
for an assignment from Instance.assign. Assignment.score proves the first bound. Instance.drawing_bound combines it with the assignment lemma **assuming every assignment is realized**. [Assignment.realized](SquareHP/Realization.lean) now supplies this premise for every assignment. Accidental contacts at displaced H sites need no control.

## Spelling a token at its destination

Instance.render copies the five radii and movement pairs of the destination into the corresponding source indices in a drawing plan. The fixed lengths, numbering and row program parameters remain those of the source. The copied internal movement sums are exactly those required by the copied radii. Instance.render_ribbon therefore constructs the [five straight paths](LANES.md) at the destination radii including all four internal blocks. Instance.render_duration identifies their edge counts with Instance.drawCost. For a token sent to its own label, Instance.render_self proves equality of the plans as functions.

Give the second preceding movement a simple path in each lane, of length $J+\Delta$ and ending at the prescribed first site of this token. Require that the five approach paths are mutually disjoint and that they meet the token regions only at their respective joining endpoints. These requirements form Instance.Approach. The following conclusions are proved under precisely these local requirements.

* With an unchanged label, the original and rendered clocks agree and the preceding length is $J$. Glue the traces at the common H time. All the original H sites keep their prescribed positions.
* With a changed label, first take the vertex list of the whole drawn lane and concatenate it with the preceding movement, identifying the joining vertex once. The edge count is exactly the difference of the two endpoint times on the original clock, by Instance.combined_time. Starting at the first endpoint, read the entire vertex list in order with this clock. There is a vertex at each original H time, even if it falls on what was drawn as part of a movement. The first and last vertices keep their original ranks. This is Draw.Run.reletter applied in Instance.splice_lane.

The combined regions remain disjoint between lanes. Assignment.token_spelling proves that every token rank outside the exceptional set used by Assignment.score has its intended position. Both endpoints of the combined portion are included, even when the last one was conservatively charged as lost. The approach is supplied in the mounted construction below, using the independent local adjustments.

## Reading a mounted visit on the original clocks

Draw.Spelled is a ribbon with a specified port in each lane at both ends. For every H rank outside the exceptional set, consecutive lane indices must give lattice neighbors. These are the mobile body adjacencies needed by Size.Columns. Draw.Spelled.join splices two such witnesses. Choose the first table on ranks through the common rank and the second table afterwards. At the common rank they agree. Draw.Touch makes it the only common site, and only on the same lane. The resulting trace is simple, exclusive between lanes and has the required adjacencies.

Apply this to the [paid approach and mounted object](LAYOUT.md#paid-paths-inside-a-visit-column). The following local proof works entirely in physical coordinates. Its geometric input is supplied by Assignment.visit_paths.

* The four numbered marks keep their original H ranks. Each column is a horizontal line of five adjacent sites after the southward turn.
* If the assigned label is unchanged, including every cover, the mounted table has the original clock. The second movement is exactly the one printed spacer before the first H of the object. Its only H ranks are its endpoints, both aligned. Join it to the mounted body using the entry contact test. The half turn sends each internal H column to a vertical line with lane order reversed in height.
* Otherwise the object must be a token. The actual approach run has length equal to its corrected payment. Append the run through the mounted body and count the endpoint only once. Instance.combined_time proves that the total length equals the original duration from the last numbered H through the last token H. Draw.Bundle.reclock puts the original H ranks on this one vertex list. Both endpoints are fixed. Assignment.changed_window proves that every intervening H rank is in Assignment.sacrificed, so no other adjacency is required here. This is the same relettering used by Instance.splice_lane carried out directly on the mounted coordinates.

Assignment.VisitPaths.core now joins the numbered portion to that second movement and body. The result runs from Instance.markIn to Instance.endAt. The printed spacer from there to the next markIn is of length $J$ in all five lanes by Instance.between_time, including across the token to cover transition.

## A simultaneous trace through all top objects

For every legal assignment, Assignment.all_visits constructs a ribbon of five paths from the first numbered section preceding a top object to the last H of the last top object. Its clocks are those of the generated word. All protected H columns are present and it is disjoint from the frame train. No initial route or associated cost is required for this interval.

Here is the proof. Fix the simultaneous [shuttles and visit paths](LAYOUT.md) in a VisitList. Group the sites into alternating sections and links.

* Section $i$ is the marked portion, the second paid movement and the mounted object. It lies strictly inside its own column on its visit pass. Distinct sections are disjoint by pass separation.
* Link $i$ is the departure from object $i$, shuttle $i$ and incoming descent for object $i+1$. The only common sites across each junction are the designated endpoints of the matching lanes. The two exterior parts are on distinct passes. Their edge counts together with the shuttle add to exactly $J$ in each lane, by the choice of the first adjustment path. These paths spell the single printed spacer between the two sections.
* To compare different links, their shuttles are disjoint and a shuttle can meet the departure only of its own source and the descent only of its own destination. Two parts in different visit regions are disjoint. If they are in the same visit region, the only remaining comparison is between that visit's arrival and departure, which are on opposite sides of the body. Thus even links with a common intervening object are disjoint.
* A link and a section meet only at the appropriate same-lane endpoint for the source or destination section. Inside a visit this is Draw.Visit.Valid.parts. A shuttle cannot meet the open interior of a column on the visit pass.

Draw.Series.assemble inducts over the sections in word order. The union built so far is contained in the sections and links already used. The next link therefore meets it only at the prescribed last endpoint, and the next section meets the enlarged union only at its first endpoint. Draw.Spelled.join applies twice. The rank interval starts at the first markIn and ends at the final endAt.

Assignment.top_row keeps both exterior attachments available. It accepts the cost to reach the first column edge, constructs the first descent with that cost accounted for, and verifies the incidence conditions for that descent and the final departure. For the inner trace alone one can choose any allowed prefix cost and discard the unused incoming descent. The [frame connection](LAYOUT.md#from-the-frame-train-to-the-first-visit) now provides the actual prefix and joins both rows. The [last return](LAYOUT.md#last-return-to-the-right-gate) and [descent](LAYOUT.md#final-descent-and-full-mobile-rectangle) attach the other end.

## Literal H indices on the five mobile lanes

The statement [Assignment.mobile_walks](SquareHP/MobileWord.lean) exposes the five walks directly. No drawing, path length or separation hypothesis is required of the assignment. All times between the first and last mobile H of each row are included. Consecutive times are unit steps. If two of these sites are equal then both their lane indices and their times agree. Both vertical sides are pinned to the prescribed five ports.

To reconcile the clocks with the single input word, take an H at tape index $i$ on arm $t$. Measure $i$ minus the first H index of the arm if $t<11$, and the last H index of the arm minus $i$ otherwise. Applying the exact schedule interval formula from rank zero to the H's rank gives the sum of the preceding row spacings in either case. [Program.arm_clock and Plan.printed_tick](SquareHP/ArmClock.lean) identify this value with the timer used in the construction. On the mobile rows this reads rows 10, 12 and 14 forward and rows 11 and 13 backward.

For each body rank and each of the five physical rows, Instance.mobile_rank gives a unique actual H of the generated word at that row and rank, and its clock lies in the constructed interval. Hence the adjacency assertion of mobile_walks supplies the four transverse edges of every protected column. Distinct rows give distinct H sites, and Program.apart_in_word rules out consecutive H indices. [The exterior construction](EXTERIOR.md#one-fold-on-the-printed-word) places all rows and joins the walks into a single fold, proving the full score bound.

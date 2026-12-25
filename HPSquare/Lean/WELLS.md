# Integer strip geometry for matching recovery

These lemmas operate directly on Strip.Packing from [the extraction theorem](PACKING.md). Lengths are in lattice units. Write $Z$ for the unit, $e$ for the error and $a$ for the minimum significant overlap. Assume $0\le e$, $120e<a$ and $7e<2Z$ when using the estimates below.

## Exact horizontal projections

For a retained piece let $v$ be the signed unit direction, $p_j$ the center of square $j$ and $r_j$ its radius. Taking the scalar product with $v$ in each tangency equation gives
\[
    v\cdot p_j-r_j = v\cdot p_0-r_0 + \sum_{i<j} 2r_i .
\]
Thus if the total width exceeds $100Z+2e$ neither vertical direction fits. For a horizontal piece the ordinate is constant. Each consecutive sublist then covers the entire half-open projection from its leftmost edge to its rightmost edge. Tangent.cover proves this by appending one interval at the appropriate end. Tangent.endpoints gives the actual end coordinates in terms of prefix sums. The half-open convention counts an integer tangency exactly once.

## Overlap and separation

A section consists of an interval, center height and lower bound on the radii that cover the interval. For each of at most 30 squares remove the first and last $e$ columns of its projection. Overlaps between these removed sets can only reduce their union. Each piece removes at most $60e$ columns. A common interval of length at least $a$ has more than $120e$ integer columns, so some column remains for both pieces. At that column the horizontal center difference of the two covering squares is strictly less than their radius sum minus $e$. Therefore different pieces must have vertical center difference at least the sum of their section radius bounds minus $e$.

For three sections it suffices to establish these gaps pairwise. The clean columns may be different. Ordering the heights and adding the two consecutive gaps and the two outer strip bounds shows
\[
                       2(r_1+r_2+r_3)\le100Z+4e .
\]
These are Packing.overlap and Section.three_height.

## Counting occupied columns

For each free piece restrict attention to its section minus its own removed columns. For a section of width at least $119Z+60e$ this leaves at least $119Z$ columns. At any such shared column the center heights for distinct pieces differ by at least $17Z-e$ provided their lower radius bounds are at least $17Z/2$. Those heights lie between $17Z/2-e$ and $100Z-17Z/2+e$. The length of that interval is $83Z+2e<5(17Z-e)$. Dividing the doubled offsets from the lower endpoint by $34Z-2e$ gives five possible integer bins. The gap permits at most one height in each bin.

Thus if $W$ contains the integer projections of all $f$ free pieces, then $119Z f\le5|W|$ by counting incidences. Packing.free_budget gives this inequality, improving the factor six in [the manuscript](../WELLS.md).

## Frame budget and free count

Assume the frame lengths add up to the strip width minus $4000Z$, each length is at most $689Z$, every surviving frame has a covered section of minimum radius at least $30Z$, and its center height lies in $[44Z-e,56Z+e]$. The full projections are within the expanded strip. If two frame projections trimmed by $a$ at each end share a column, then their original overlap is at least $a$. This forces a vertical gap of at least $60Z-e$, exceeding the available $12Z+2e$. Thus the trimmed projections are pairwise disjoint.

Write $d$ here for the number of discarded **pieces**. A discarded frame costs at most $689Z$, while each surviving trim costs at most $2a$. With $m$ frames and $2e+2am\le Z$, the complement of the surviving trimmed projections in the expanded strip has at most
\[
                     4001Z+689Zd
\]
columns. A small piece is free precisely when it survives but misses all these trimmed frame projections. Frames.meets gives a witness frame and a column of intersection for every other surviving small piece.

Given the width and minimum radius hypotheses of Packing.free_budget for those small pieces, Frames.free_count now gives
\[
         119Z f \le 5(4001Z+689Zd),\qquad f\le169+29d.
\]

## Counting disjoint triples

Suppose each remaining token and cover is assigned a home frame. Assume that a token belongs to the original triple of its home, that no two covers have the same home and that a cover and a token cannot have the same home. The triples are sets of three token labels. The assigned tokens of a full frame, i.e. one receiving three tokens, must therefore equal its original triple. As the home map is single-valued, the full frames give a matching.

Give each token weight one and each cover weight two. Before discards the weight is $3q+2(m-q)=2m+q$. Token and cover labels are disjoint, so the total lost weight is at most $2(d+f)$. Each frame receives at most two units plus one if full. If $h$ frames are full, we have
\[
    q\le h+2(d+f)\le h+338+60d .
\]
Inserting the [piece loss bound](PACKING.md) gives
\[
                    q\le h+8000s+4{,}001{,}738
\]
for HP score deficit $s$. If $672s\ge M$, Plan.high_loss already gives $q\le8000s$, so the empty matching suffices.

**Verification boundary.** Plan.Printed.recovery proves the low-loss implication. Its inputs explicitly include the Frames, SmallPieces and Placement conditions and the inventory and scale assumptions. We must still derive these for the actual matching programs. In particular the count does not establish the label test or the cover exclusions. The constants above strengthen the loss calculation under the indicated conditions.

## Selecting a home and testing intervals

For a finite linearly ordered set of input labels, Frames.home chooses the least surviving frame label whose trimmed span meets the piece. The fallback value for an empty candidate set is the piece's own index. Frames.home_hit excludes that case for every label left after the discards and free-piece test. Frames.Rules.place derives the Placement conditions from local tests against any intersected frame.

The following checks are verified as lemmas for covered sections. Connecting these dimensions to the actual generated inventory remains necessary.

* At an overlap of length at least $a$ with a frame section of lower radius $r$, an external piece of lower radius $b$ requires $r+2b\le56Z+3e$, using the frame's center height. This excludes both a terminal against any small piece and a divider against a token. The respective left sides are at least $61Z$ and $60Z$.
* Any piece hitting the trimmed frame and avoiding significant overlap with the two terminals lies within the interval between them up to $a$ at each end. For a token, avoiding the two dividers leaves one of the three well intervals up to the same tolerance. Section.Partition.slot lists the wells from physical left to right and allows their labels in either order.
* Let $L=\lambda Z$ and let $x,y$ be token and well labels in lattice units. A token fitting the well requires $4x-4L\le4y+2a$. Its end square overlaps the well significantly because that square has width at least $3a$. The height constraint then gives $y-x\le2L+3e$. With $120e<a\le L$ and distinct labels at least $100L$ apart, Packing.same_label forces equality.
* A cover has width $510Z$. Inside a core of width at most $513Z$ up to $a$ it leaves at most $3Z+a$ at each end. Two such covers and a divider of width $76Z$ have all three significant overlaps. So do one such cover, a well and a token end of width at least $25Z$ fitting that well up to $a$. In each case the doubled radius sum is at least $102Z$, contradicting the triple bound.

## Combined decoder

Diagram.Valid.recover in [DecodeDiagram.lean](SquareHP/DecodeDiagram.lean) applies the deterministic home rule to any labelled diagram satisfying the dimensions, section coverage, packing and inventory facts in [WellData.lean](SquareHP/WellData.lean), together with the inventory counts and width budget. It returns the matching property and $q\le h+338+60d$ for the actual set of full frames computed by Diagram.decode. Diagram.Valid.score gives the stronger HP loss bound above when supplied with the discarded-piece estimate.

To see why no assignment hypothesis is needed at this level, fix any surviving frame met by a surviving token. Diagram.Valid.interior and choose_slot give a well indexed by a member of that frame's original triple. Diagram.Valid.resolve equates the two numerical labels, then uses injectivity on the complete token set to recover the original element. In particular the token tip lies within the corresponding well up to $a$. Diagram.Valid.single uses the first physical divider to exclude two covers. Diagram.Valid.conflict uses the resolved tip to exclude a token with a cover. Together these give Frames.Rules for every possible hit. Consequently the least-label home choice obeys all the needed assignment conditions.

The current outstanding connection is to prove Diagram.Valid from the concrete piece lists and the Strip.Packing extracted from an arbitrary fold. In particular we still need the frame endpoint formulas for both directions and the integer scale choices. The kernel tests in Sanity.lean exercise the selector on an intentionally ambiguous pair of overlapping frames, deleting one or both, and on projections that just cease to meet when the trim is increased.

## Verifying the piece lists

The tagged inventory in [Inventory.lean](SquareHP/Inventory.lean) determines the lists, the diagram sections, and every label of the decoded matching. Inventory.Ordered.recover in [InventoryDecode.lean](SquareHP/InventoryDecode.lean) now derives all the section hypotheses of Diagram.Valid.recover directly from a packing. Its assumptions on the input are disjoint piece types, three distinct token indices per frame, numerical label bounds and spacing, the scale conditions, the inventory counts and the trim budget.

In lattice units write $L=\lambda Z$ and write $t$ for the scaled label. We use $Z$ divisible by four, $L$ even, and $t$ divisible by four. All radii are therefore even. The three list widths, computed by summing twice the radii, are
\[
   510Z,\quad 120Z+4t-4L,\quad 688Z+4(x+y+z).
\]
Here $x,y,z$ are the frame's three labels. Using $0\le1000t\le Z$, $0<a\le L\le Z/1000$ and $120e<a$, the lower token radius is at least $11Z$, the end diameter is at least $25Z$ and the token width is at least $119Z+60e$. The cover diameter is exactly $17Z$. Each frame width is at most $689Z$ and divisible by four. All three widths exceed $100Z+2e$, so horizontal orientation follows from the packing constraints.

In an input frame with indices 0 through 9 the two terminals are 0 and 9. The core, indices 1 through 8, has length at most $513Z$. Its slots start at 1, 4 and 7 and occupy two indices each. The dividers at 3 and 6 have width $76Z$. At the junction of consecutive indices the right edge of one projected square equals the left edge of the next in physical order. Use the four interior junctions at input indices 2, 3, 5 and 6 to join the slots and dividers. Reversing the direction exchanges both terminals and both dividers and puts the slots in the order $z,y,x$. The slot lookup stays keyed by the original token index. This proves the ordered partition in both cases. All coverage and height assertions use the very same centers that occur in the packing.

The remaining connection concerns the numerical input scale, physical word and matching instance. There is no longer a need to provide a diagram satisfying a separate geometric hypothesis.

# Checking planar separation on the backbone

Sections 2 and 5 of [the review](../REVIEW_APX.md) require disjoint regions and a shared enclosing strip. The proof below works with unit faces. The vertices of a face have integer coordinates and a face is indexed by its lower left vertex. The [enclosure argument](ENCLOSURE.md) gives a field for two aligned columns and a range of rows. For disjointness and containment, require the first column to have smaller rank on all rows and the row range to have height at least two. Call the resulting data a cell. Its region is the set of faces where its field is nonzero.

## A transfer principle

Say a face is seen if one of its edges belongs to the backbone. Call a field visible if both incident faces of every edge carrying a nonzero jump are seen. Pointwise operations on two visible fields give visible fields. If the two fields vanish far enough up and right, so does the result whenever the operation maps $(0,0)$ to zero.

A visible field vanishing far enough up and right and zero on every seen face vanishes everywhere. Otherwise a rightward ray from a nonzero face must encounter a jump. Both incident faces are seen, so both are zero, a contradiction. Thus one can check an identity involving two fields by checking the two sides of every backbone step. Right readings negate both values, so for a general identity one checks that simultaneous negation preserves the required implication. Examples include disjoint nonzero sets and inclusion of one such set in another. See Fold.Visible.zero, relation and disjoint.

For a height of at least two, every contact along a column has an endpoint incident to two successive column contacts. These point in opposite directions by Program.straight_through. The backbone must use the remaining pair of directions at this internal site. Hence **both** faces touching that contact are seen. This works at the first and last contacts as well. The only other possible jumps in each single-contact winding lie along backbone edges. Adding and subtracting the windings gives visibility for the cell field. The check of the four directions in Fold.flanked is by kernel evaluation.

## A step and a side locate the band

For a backbone step $t$ and a side $c$, each pair of successive rows $r,r+1$ on that side contributes $D_r-D_{r+1}$ as in [ENCLOSURE](ENCLOSURE.md). A nonzero summand means the step belongs to a row interval at $m=r$ or $m=r+1$. These intervals are closed at the earlier word position and open at the later. The word step identifies a unique such row $m$, even across different cells, because different rows lie on distinct arms. Between the two bands incident to $m$, at most one uses side $c$. This follows from the page switch for any contacts on successive pairs of rows.

Thus the reading is nonzero exactly when there is a band on this side of the cell and a step in its lower or upper interval. Such a band contributes $1$ or $-1$ and no other band contributes. Cell.Hit.unique proves uniqueness across cells. Cell.hit and Cell.Hit.read_ne prove the two directions. By the transfer principle every face value belongs to $\{-1,0,1\}$.

For either traversal direction, put the step in increasing local order. If the word runs forward, its coordinate is $t$. On a reverse arm its coordinate is $|w|-(t+1)$. The step belongs to the interval precisely when the coordinate is at least the left column coordinate and strictly below the right column coordinate. Cell.span checks the endpoint conventions. In particular adjacent intervals have no step in common.

## Consequences for the reduction

If a step and a side gave nonzero readings for two cells, their bands and physical rows would coincide. Cells on disjoint band ranges therefore have disjoint face regions, even when they share the boundary row. The same holds if on shared bands one cell ends no later in rank than the other starts. This includes adjacent cells with a common column. Conversely, one cell contains another if its band range includes the other's and its rank intervals include the other's on each common row. In that case every nonzero reading of the smaller cell forces a nonzero reading of the larger on the same side. Apply the transfer principle. The three statements are Cell.stacked, side_by_side and contains.

Program.interval_disjoint, halves_disjoint and lists_disjoint apply these results to the actual numbered five-row lists. The wall uses rows 0 to 2 and is disjoint from all three lists. Choose the same two global brackets for the wall and the strip on rows 6 through 18. Each global bracket occurs at a fixed local ordinal on the mobile list, independent of row. If a local interval contains a spacer between the guards on **any one** of the five rows, its two ordinals are between the global bracket ordinals. Otherwise the interval on that row would end in the left guards or start in the right guards. Monotonicity gives inclusion of rank intervals on every row, proving Brackets.trapped. Brackets.open_row separately handles the open intermediate subwalks of the strip.

This proves containment of the **whole nonzero face region** of each such local cell. The metric strip estimate, the existence of the large filled squares, and continuous paths inside trimmed regions are separate questions. No polygon connectivity result is used here.

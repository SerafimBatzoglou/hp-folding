# Contiguity and order for an unrestricted FCC fold

This gives the Lean proof of the order argument in [SEVEN §4](../SEVEN.md), conditional on the indicated **word** schedules. It uses the [channel theorem](CHANNEL_PROOF.md) for the fold. It never requires a supplied embedding of the visits. The word compiler and the classification of arbitrary nearby middles into the resulting strands are separate obligations.

## From the word to the physical rows

Index chronological rows by $0,\ldots,h-1$. The channel has $h$ cuts, including the last outgoing cut. Its first post has a second arm. Read this arm with reversed normal to construct the missing incoming cut at zero, on the same axial sign ([Channel.entry](FccHP/RowReading.lean)). This is needed for an excursion starting at the very first unit.

An observed middle has a real word index $x$ and a signed integer axial offset $i$ on row $s$. Write its *seat* as $(s,i)$. Suppose $|i|<n$ and the word gives an [Alphabet.Connects](FccHP/Connections.lean) join from a specified arm of $x$ to a center $y$. The physical cut matching supplies either a same-row turn or a crossing. A turn changes the axial offset by exactly one in absolute value. For a crossing the projections of the pair of origins and of the actual through are each in $[-1,1]$. Their difference is twice the change of axial offset. Thus $y$ lies inside the window in either case.

To justify that this is the actual $y$, apply Section.transfer to read the partner chosen by the matching. The starting arm of $x$ has a unique word partner among centers, including its signed tag. The turn and crossing tags differ. Consequently the given word join determines whether to stay on the row or proceed to the next row. [Cut.read_step](FccHP/ReadStep.lean) works also on the reversed cut. This prevents a fresh choice of chronological rows during a backward pass.

## Three passes

[Alphabet.Pass and Alphabet.Excursion](FccHP/Pass.lean) concern actual word indices on the **inclusive** interval of chronological rows $[l,r]$. Each pass uses a center at each row and the specified through joins. A backward pass is indexed in increasing chronological order using symmetry of the undirected word joins. Passes 1 and 2 close at $r$, passes 2 and 3 open at $l$, and the two forward passes use distinct indices at a given row.

From the observed first visit at $l$, follow the three passes in word order. Starting with $|i|\le b$, all seats are in radius $b+3(r-l)+2$ by [Channel.lift_three](FccHP/Excursion.lean). Each turn costs one step. This is also valid for $l=r$.

Here the stronger two-through theorem shortens the manuscript argument. At any two corresponding throughs, signed separation is exactly preserved, including at a skew cut. Apply this to the first two passes and the last two passes. Induction gives [Channel.separation](FccHP/Separation.lean) without any assumption on the intervening sites. Thus both differences $i_2-i_1$ and $i_3-i_2$ are constant throughout the interval. The closing and opening turns respectively give absolute value one. If the signs differed, $i_1=i_3$ on the first row, contradicting distinct indices and self-avoidance. Hence there is a single $d\in\{-1,1\}$ such that each row has seats
\[
                         j-d,\quad j,\quad j+d .
\]
The middle offset $j$ may vary with the row. This proves [Channel.excursion](FccHP/Contiguous.lean) for arbitrary lengths, also in the presence of unrelated turns at intermediate cuts.

## Finding neighboring strands

One may see **any** of the three passes first. Retrace word joins from it to the beginning. In the worst case go back from the third pass, cross the opening turn, follow the second pass to the closing turn, then go back along the first. This costs at most $3(r-l)+2$. Applying the previous result costs that amount once more. [Channel.recover_block](FccHP/Recovery.lean) uses margin $6(r-l)+4$. The recovered block itself extends at most two axial sites from the observed visit.

A [strand](FccHP/Strand.lean) is a family of sets of word indices, one per chronological row. Each row is either a singleton center or exactly the three visits of a word excursion on an interval containing this row. Each consecutive pair of rows has at least one through join in the word. This specification can be used before knowing which arm of a triple faces a neighboring strand. The [calendar](FccHP/Calendar.lean) has plus tags at types $2s$ modulo $216b$ for $b$ bits. [ChannelsAt.packet](FccHP/PacketOrder.lean) identifies it with the actual channel from a surviving type-zero plus arm.

From any visit, gain the whole row within two axial sites, then follow a through to a visit on the adjacent row at further cost one. Propagating in either direction costs at most $3h$ sites, with an extra $6h+4$ for inspecting an excursion at any stage. [Channel.track](FccHP/Track.lean) provides a complete solid interval in **every** row. A central packet starting at offset zero therefore fills intervals inside radius $3h+2$. Any strand touching it at even one section has a visit within $3h+3$. A channel radius of $12h+7$ suffices for all such inspections. [Packet.reference](FccHP/Visible.lean) bounds every such neighbor's row-zero reference by $6h+5$ in Cartesian maximum norm. With $h=108b$ this fits in the original exclusion radius.

## Persistent order

For two strands disjoint in word indices on every row, the intervals cannot overlap by injectivity. Compare any through of the first with any through of the second. Their order persists across the cut by exact separation, so the whole blocks stay in order. [Channel.persists](FccHP/Persistent.lean) transports this order between any two sections. [Channel.one_left and one_right](FccHP/Touching.lean) rule out two disjoint strands touching the same side of a third at different times. Otherwise one of the two would have to lie strictly between two consecutive positions at one of the contacts. This uses just the three strands. It does not assume every other lane has already been decoded.

Run `python3 -B excursion_windows.py` for independent enumeration of three-pass moves in open windows and of ordered pairs of disjoint blocks. If exact separation is weakened to order and individual unit displacements, the move from $(0,3,4)$ to $(1,2,3)$ passes both turn tests while leaving a gap. The real matching constraints exclude it.

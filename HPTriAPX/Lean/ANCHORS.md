# Recovering the wall contacts

This is the anchor argument in Section 5 and the joint loss account for Section 9. The [frame proof](FRAMES.md) supplies a registered cycle from the guard and patch data. Write $a<b<a'<b'$ for the endpoints of the two crossing frame contacts $A$ and $B$. The $X$ wall is between $a$ and $b$. The $Y_1$ wall is between $a'$ and $b'$. Both insert lists are between $b$ and $a'$.

## What is assumed about the word

Wall records each list in increasing word order and its insert copy in decreasing word order. Positions refer to block starts. At index $i$ both blocks have size $2\ell_i+1$ for the label $\ell_i$ from [the synchronization construction](SYNC.md). A marker of the same size anywhere in the word has to be on this wall or in its copy list. Labels can repeat within a list. Wall.Fits imposes the time and target bounds of the frame proof on all H indices in each wall block, spacing at least $200E$ between targets on the same wall and the insert interval condition on the H indices in the copy blocks. The second part of this note proves these conditions for an assembled word with ordered anchor lists.

## Recovering order

Fix one wall. Every scanned contact touching a wall block joins it to a block of equal size, hence to one of the two lists. A link within the wall is impossible. Distinct wall targets are too far apart by RoofData.cannot_touch, and the scan always uses distinct roots. Thus every scanned wall root appears as the first index of a pair $(i,j)$ linking wall block $i$ to copy block $j$. The actual contact can lie anywhere in the blocks.

On $X$, every such contact interleaves $B$. On $Y_1$, every such contact interleaves $A$. By [the page argument](PAGES.md) all links of a single list use the same page. Two distinct pairs cannot share either index, by disjointness of scanned roots. An inversion would make the two actual contacts alternate, since we read the insert backwards and order of roots gives order of H indices. This is impossible on a single page. Wall.Fits.alignment therefore gives an increasing partial matching of the label string to itself.

## One budget for both walls

For each wall of length $n$ with $m$ pairs, the number $b$ of indices missing the diagonal pair satisfies $3b\le4(n-m)$ by Code.label_accuracy. Coverage bounds $n-m$ by the number of unscanned roots on that wall. The two wall intervals are disjoint, so the sum of the two omission counts is at most the global bound $11D$ of Fold.extract, where $D=2\Delta$ is the doubled deficit. Altogether

$$
  3(b_X+b_{Y_1})\le 44D=88\Delta.
$$

Wall.chosen selects the least ranked scanned edge at a diagonal pair. Wall.ordered gives strict order of these edges' wall endpoints and reverse order of their insert endpoints. Wall.survives guarantees a contact for any group larger than the bad count. Roof.anchors combines the count with recovery of the actual contacts. In the registered chart each selected wall H is within $10E$ of its target, its mate within $10E+1$. The proof takes the successful output of Roof.recover, which exists for $22D<k$ under the hypotheses of the [frame proof](FRAMES.md).

# From the anchor lists to registered walls

These lemmas discharge the two Wall.Located conditions in [Plan](TriAPX/Plan.lean) and derive the simultaneous damage estimate on the assembled word. The input is the anchor and local disk data, including their locations in the near-to-far insert. A formula-specific construction of these data and a positive drawing remain separate obligations.

## Spelling and time

Write $f=1$ for the right list, read towards increasing abscissas, and $f=0$ for the left list, read towards decreasing abscissas. For each list, $x_i$ denotes the first socket encountered in this order. Use the deterministic synchronization code with offset 88 on the right and $88+b_s$ on the left, where $b_s$ is the code palette size. [AnchorList](TriAPX/AnchorList.lean) proves that equality of two labels determines the side. It need not determine the index.

An anchor of label $j_i$ has width $w_i=2j_i+4$. It traverses $2w_i$ steps between sockets and adds exactly $w_i$ steps compared with the straight wall. Both visits together contain $4j_i+6$ H letters, so the sum of the two wall delays is at most the nonguard H allowance $B_0$. Let $D_i=\sum_{h<i}w_h$ for each list. The delay is nondecreasing and $D_i+w_i\le B_0$.

Take the [third-frame schedule](PATCHES.md) with the two respective total delays. Denote the ends of the first and returning A rows by $t_A,t_{\bar A}$. Measured from the start of the third sector, the first socket times in [AnchorClock](TriAPX/AnchorClock.lean) are
$$
 u_i =
 \begin{cases}
 t_A+10+K+x_i-(m+w_A)+D_i &\text{right},\\
 t_{\bar A}+K-1+m-x_i+D_i &\text{left}.
 \end{cases}
$$
The right windows fit in $[m+2K,b]$, and the left windows in $[l,m-2K]$. Hence each wall visit stays at least two steps inside its gap. Ordered first sockets are separated by at least $200E$, so $u_i+2w_i<u_j$ whenever $i<j$ on a list. [AnchorText](TriAPX/AnchorText.lean) places the first H at $u_i+1$ and the last H at $u_i+2w_i-1$.

## Insert copies and disks

[AnchorPairs](TriAPX/AnchorPairs.lean) takes the near-to-far triples in the insert. These carry the same anchor identifiers, with increasing times within each list. The lists can interleave arbitrarily. If the last time of the insert is $s$ and it starts at word time $o$ in the reversed reading, a copy whose last H is at local time $t$ begins at $o+s-t$. The copies therefore occur in decreasing index order within each list. They lie in G, after every right anchor and before every left anchor.

[AnchorDisks](TriAPX/AnchorDisks.lean) reflects every local disk interval $[a,a+d]$ into $[o+s-a-d,o+s-a]$ and toggles the reading direction. Disk indices at each level already refer to the final word, so they decrease in the supplied near-to-far order. The interval reflection preserves nonoverlap, separation from every anchor H, and the required order on each level. The result satisfies the hypothesis for adding all three guard units.

[AnchorHost](TriAPX/AnchorHost.lean) and [AnchorWall](TriAPX/AnchorWall.lean) use the actual padded spelling. The guards have labels at most 88. Every disk label exceeds the maximum of the two anchor palettes. Thus every marker matching a wall label occurs among the wall and copy markers of that same list. The two Wall objects use these exact positions, including the reversal of the copy order.

## Timing in an arbitrary fold

Write $a,a',b,z$ for arbitrary sites of the A, return A, B and return P-star row intervals on the full clock. The return gap formula gives
$$
  |(z-a')-m|\le E.
$$
Indeed the gap is $m-w_P+2K+8+\delta_L$ and at most one row duration on either side is added. These durations and $w_P$ are at most $K$ and $\delta_L\le B_0$. Here $E$ is the Section 5 allowance, which dominates $1000(K+B_0)$.

For every H position $j$ of a wall marker, [AnchorTime](TriAPX/AnchorTime.lean) substitutes the socket times above, allowing the whole interval between the first and last H. On the right $a<j<b$ and
$$
 |(z-a'+1+j-a)-x_i|\le 5E .
$$
On the left $a'<j\le z$ and $|(z-j)-x_i|\le 5E$. The unknown selections of the contacts are covered throughout their row intervals. The common clock shift cancels. All copy H positions are strictly between the B and return A intervals. [AnchorLocated](TriAPX/AnchorLocated.lean) now gives both Wall.Located proofs.

[AnchorDamage](TriAPX/AnchorDamage.lean) runs the deterministic scan on any unrestricted fold with $44(U-S)<k$. The preceding registration and synchronization theorems imply
$$
 3(\#\mathrm{bad}_{R}+\#\mathrm{bad}_{L})\le44\,\mathrm{deficit}=88(U-S).
$$
In particular the total loss of correctly linked anchors is at most $30(U-S)$. At equality with the ceiling every anchor has a selected link to its own copy. [Sanity](Sanity.lean) checks this consequence without assuming distinct labels.

# The literal signed visit and composition of walks

[Grid.Traced.one and Grid.Traced.negative](FccHP/GridTrace.lean) realize the forward and reverse visits on the exact H/P lists produced by Alphabet.visit. The input assumption Visit.Fits identifies the previous marker gap with the incoming half length and the next gap with the outgoing half length. Both lengths are positive. The result records the two endpoints, all occupied sites, all H sites and the within-row HP edges used by [Grid.cost](FccHP/StackBound.lean).

## Indexing

Use the chart of the [stack grid](STACK_GRID.md). Let $l,a,r$ be consecutive marker positions, with $y,z$ the height and lane. Put $m=2(a-l)$. Indices in the compiled forward visit run from $0$ to $2(r-l)$. For $t<m$ put
$$
(X,Y,Z)=(l+\lfloor t/2\rfloor,y-1+(t\bmod2),z).
$$
At $t=m$ use $(a,y,z)$. For $t>m$ put $j=t-m-1$ and use
$$
(X,Y,Z)=(a+1+\lfloor j/2\rfloor,y+(j\bmod2),z).
$$
The three ranges are disjoint in $X$. Within a range, $X$ recovers the pair and $Y$ the parity. The step within a pair is $+Y$ and the step between pairs of the same arm is $+X-Y$. The two steps adjoining the middle are $+X$. [VisitTrack](FccHP/VisitTrack.lean) checks the integer formulas and the three FCC moves. [VisitPlace](FccHP/VisitPlace.lean) checks the first and final tips and reads the middle H.

## Exact sites and bonds

For each $l\le x<a$, look up the actual letters at indices $2(x-l)$ and $2(x-l)+1$. They are PH at heights $y-1$ and $y$. For each $a<x\le r$, the indices $m+1+2(x-a-1)$ and its successor give HP at heights $y$ and $y+1$. [VisitBonds](FccHP/VisitBonds.lean) proves that the specified marks belong to the fold. This accounts for the full horizontal H segment including the middle and covers the entire visit set by the specified mixed pairs and middle.

There are $r-l+1$ H letters and $2(r-l)+1$ letters overall. The two counts agree with the grid sets already shown to be included in the fold. Injectivity and finite cardinality imply equality in both cases, as proved by [VisitExact](FccHP/VisitExact.lean).

## Reversal and concatenation

[Fold.Subwalk](FccHP/Subwalk.lean) records inclusion of occupied sites, H sites and every HP mark. Any map of letter indices preserving the letters, sites and consecutive pairs in either direction gives these inclusions. [Fold.reversed](FccHP/TurnWalk.lean) maps $t$ to the last index minus $t$. There are inclusions in both directions. The pins exchange roles, and Alphabet.visit_flip identifies the resulting H/P word with the negative visit.

[Fold.combine](FccHP/JointSets.lean) concatenates two nonempty disjoint folded words across an FCC edge. The two index maps are inclusion and translation by the first length. They preserve the internal marks. Equality of the two site sets with the respective unions follows from the disjointness and the counts on the concatenated word. Hence [Grid.Traced.join](FccHP/GridTrace.lean) needs only disjoint sets of visit keys and a legal step across the join. The grid already supplies physical disjointness. Keeping every original mark suffices even if concatenation adds a mark.

## Check

Run `python3 -B visit_check.py` in the Lean directory. The test reads the positions and signed H/P letters emitted by [VisitCheck.lean](VisitCheck.lean) at the actual alphabet widths and independently splices portions of two infinite passages from [strips.py](../strips.py). It compares all 290,702 positions and letters for ten signed visits, including the wrap from marker 215 to marker 216. The general walk and both orientations are proved by Lean.

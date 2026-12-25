# Scoring strips and transferring a value gap

[Inventory.gap and Inventory.distinguish](TriAPX/ValueGap.lean) prove the two implications below from a numbered layout, a paired triple inventory on the same word and a drawing condition. [SingleGap](TriAPX/SingleGap.lean) discharges the geometric conditions for the generated one-level word. Source hardness and the machine-time analysis remain open in Lean.

## Contacts paid by a strip

For label $j$, let $u=2j+3$. On the two rows of length $u$ take the $u$ vertical edges and, in each of the $u-1$ gaps, the two horizontal edges and the rising diagonal. These [edges](TriAPX/StripEdges.lean) are adjacent in the triangular lattice. Their endpoint pairs are distinct, and the sum of coordinates increases on each edge. Thus we can count both directions without repeats, for $2(8j+9)$ directed edges.

Place each retained strip by any adjacency-preserving injection, provided its two rows are H sites and retained strips are pairwise disjoint. [Strips.lower](TriAPX/StripScore.lean) maps a directed edge to its placed source and step. These determine both endpoints, hence also the strip and the original edge. The disjoint union of these records is contained in the directed internal edges of the actual H set. Isolated H letters have no covalent HH edge, so the number of internal records is twice the score. We have proved a contribution of at least $8j+9$ per retained strip.

For paired triples with common labels, [the sum of the strip contributions](TriAPX/Release.lean) is exactly the word ceiling $U$. A full placement attains the optimum. If $u_0$ clauses fail and at most $4u_0$ pairs are omitted, the loss is at most
$$
    4u_0(8b+9) \le C_{\rm rel}u_0,\qquad C_{\rm rel}=8(4b+6),
$$
where $b$ bounds the labels. For a fold of score $S$ at approximation factor $1+a/c$, comparison with that witness yields
$$
    c(U-S)\le c C_{\rm rel}u_0 + aU .
$$
This bound needs no information about the disposition of the released sites.

## Fixed separation for one level

Let there be $n>0$ clauses and occurrence bound $d\ge1$. Assume a positive inverse source fraction $g\in\mathbb N$ and set the period $p\ge1936dg$. In the far case every assignment has $u\ge n/g$ failures. The [integer soundness estimate](TriAPX/GapLoss.lean) for the decoded assignment gives
$$
    np\le gup\le 82dg(U-S)p+968dgn.
$$
The final term is at most $np/2$. Cancel the positive $p$ to obtain $n\le164dg(U-S)$. With $C_U=8000(4b+6)$ and $K=164dgC_U$, the ceiling satisfies
$$
      U\le C_U n\le K(U-S).
$$
Thus $K\,\mathrm{OPT}\le(K-1)U$ by applying the bound to an attaining fold. The inventory proves $U>0$, and $K>1$. These stronger constants use the improved charging estimates. The period must be fixed before choosing the alphabet bound $b$.

In the satisfiable case the drawing condition gives a fold with no omitted pairs. Thus $\mathrm{OPT}=U$. If a fold approximates this optimum within $1+1/K$, its score obeys $KU\le(K+1)S$. The test $KS>(K-1)U$ must accept, since rejection would imply $K^2U\le(K^2-1)U$. In the far case every fold fails this test. The same predicate applies to both cases, using only the word, the score and the fixed constant.

## Realizing the two implications on the same explicit word

[TourCrown](TriAPX/TourCrown.lean) translates [the assembled path](TOUR.md) by $(0,-3K_f-R)$, with $K_f$ the frame scale. Its first site becomes $(-e,-K_f)$ and its exit has abscissa $e$ and globally minimum height. The height and diagonal bounds give $y\le-K_f$ and $x-y\ge K_f-e$. Equality in the height bound forces $x=-e$. These are exactly the clearances for the [hub and terminal paths](ASSEMBLY.md).

[TourCost](TriAPX/TourCost.lean) translates the guard scene, anchor traces and disk placements together, preserving every time and every disk direction. It extends this route through the ordinary frames and terminal runs. Each assignment $a$ now supplies a fold Single.realize of the same assignment-independent binary list Single.word. Single.cost gives
\[
 U \le S(\mathrm{realize}(a))+ C_{\rm rel}|\mathrm{failures}(a)|.
\]
If no clause fails, the upper bound on every unrestricted fold forces equality both for this witness and for the optimum.

[SingleGap](TriAPX/SingleGap.lean) combines this implication with [the generated negative bound](RAIL.md). GapParameters.separation quantifies over nonempty formulas with three distinct, increasingly indexed variables per clause and at most $d$ occurrences per variable. It gives both value implications with a common $K$, along with isolation and both inventory bounds. GapParameters.distinguish verifies the score test for every $(1+1/K)$-approximate fold. GapParameters.recover gives strictly fewer than $n/g$ failed clauses in the satisfiable case. These conclusions require no supplied layout, routes, timings, or geometric promise on the fold.

This is the mathematical transfer of a promise gap. Proving NP-hardness still requires the source gap theorem, the conversions into this formula class, and polynomial-time construction and testing in a computational model.

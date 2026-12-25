# Normalizing constraints and designated inputs

[Normalize.Source](FccHP/NormalizeIncidence.lean) carries $m$ indexed binary constraints on a finite vertex set, a common finite alphabet, and $N$ designated readings. A reading specifies a vertex and a function of its label returning a bit. The same vertex can occur repeatedly, including as both ends of an edge. Assume $0<N\le m$.

## Occurrences

Create two positions per constraint, one at each end. In addition create $R=\lfloor m/N\rfloor+1$ positions for each designated input, owned by its specified vertex. There are $M=NR$ such positions with $m\le M\le 2m$. The total number $n=2m+M$ therefore satisfies $3m\le n\le4m$. This regularizes how often inputs appear in the comparison tests, independently of their degree. Number all positions explicitly by products and a disjoint sum.

Use the two arbitrary permutations allowed by [Mix.regular](MIXING_PROOF.md) at degree $D=449^{12}$ before the four additional tag bits.

* The partner permutation swaps the two ends of each constraint and fixes each dedicated position, keeping the port number.
* The equality permutation groups positions by owner in increasing order, uses the [explicit degree-$D$ graph](EXPANDER_PROOF.md) on each list length, then transports back. [Normalize.wire](FccHP/NormalizeFibers.lean) makes this a permutation even with empty fibers.

Use only the forward, moving, nonglobal tags to test these families. On a partner step from a left position, impose the corresponding source predicate. On every forward equality step check that the labels coincide. All other predicates pass. The [endpoint equations](FccHP/NormalizeRules.lean) hold in the actual reversible walk. In particular, every satisfying assignment extends by copying its labels to all its positions. The total degree is $d=16D$.

## Rounding an arbitrary labeling

Decode by the most frequent label on each fiber, using a fixed listing for ties and a default on an empty fiber. Each losing label class has size at most half the fiber because its complement contains a winning class of at least that size. The cut inequality for its indicator bounds its size by the number of crossing directed ports. A disagreeing port crosses exactly two of the color cuts, and an agreeing port crosses none. Therefore the number of changed positions is at most twice the number of failed equality ports. This argument is [formalized for arbitrary finite alphabets](FccHP/NormalizeBoundary.lean). [Summing over the fibers](FccHP/NormalizeRounding.lean) preserves every port multiplicity.

Let $b$ be the number of failed directed constraints on the regular graph. Failed equality ports inject into these $b$ failures. So do source predicates that fail when read at their two individual positions, by selecting the single port numbered zero from the left position. Each additional source violation after decoding needs at least one changed position of that edge. Thus at most $3b$ decoded source constraints fail. At most $2b$ dedicated positions read a different bit after rounding, even when the reading maps are noninjective.

Write $\delta=b/(nd)$. Since $n\le4m$ and $M\ge m$, [Normalize.rate_cost and Normalize.marker_cost](FccHP/NormalizeFraction.lean) give both the decoded source failure fraction and the dedicated discrepancy fraction an upper bound of $12d\,\delta$. The port count is proved first for a symbolic degree, then specialized. This keeps the kernel from evaluating a concrete enumeration of $16\cdot449^{12}$ ports. The inequalities do not give a feasible practical graph size.

## Independent checks

Run `python3 -B normalize_check.py` after building. Python computes the owner lists, plurality, dedicated discrepancies and source failures. It also calculates both tagged destinations and the new port via independent modular arithmetic from expander_check.py. Lean agrees on all 236 positions in 12 systems, including repeated names, self-relations, distinct designated readings on a common vertex, unused vertices, and divisions with nonzero remainder. This check queries individual ports at the actual degree. It takes about two minutes locally.

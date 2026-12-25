# From an arbitrary packing to one FCC fold

[Tripartite.realization](FccHP/FiniteRealization.lean) proves the finite completeness estimate for any positive numbers of bits, packets and edges per kind. It works for every endpoint code, including constant codes. Write $N=216bp$ for $b$ bits and $p$ packets, $M$ for the maximum label, and $g-j$ for the size of a packing. There exists a fold of the prescribed word with
$$
4(U-S)\le 200000\big((j+\lfloor\sqrt g\rfloor)NM+gM\big).
$$
The left side is the integer deficit of [Fold.budget](FccHP/Boundary.lean). Existence is enough for comparison to the optimum. This theorem does not claim a time bound for constructing the witness fold.

## Keeping the word fixed

Each chosen AC edge gives the indices of an AB and a BC edge. Both maps are injective on the chosen set by edge disjointness. Extend them to permutations $L,R$ of all $g$ indices by pairing up the complements. [TileOrder](FccHP/TileOrder.lean) verifies that the following addresses are a bijection from the $g$ tiles with ten slots each to the strand numbers.

| Role at tile $i$ | Strand index, starting at zero |
| --- | --- |
| AB | $L(i)$ |
| AC | $2g+i$ |
| BC | $g+R(i)$ |
| Idle $t$ with $0\le t<7$ | $3g+7i+t$ |

[TileEntries](FccHP/TileEntries.lean) reads the original lists at these indices. A tile always receives its seven odd lanes. For a chosen AC edge the three graph lists occupy all even visits by the [seven-lane theorem](LANE_PROOF.md). The three lists at an unchosen edge have empty reservations and use private lines. A nonempty packet stream begins with a visit, so the private lines have two distinct ends. The occupied reservations are nonempty since a traced walk has an initial site. [ArrayPlan](FccHP/ArrayPlan.lean) transports the reservations to their strand numbers before applying the [single-chain theorem](PLAN_PROOF.md). It bounds the number of spare strands by $3j$. The permutations change the placements only.

## One count for the boundary and holes

Put $s=\lfloor\sqrt g\rfloor$ and $d=s+1$. This uses one extra row and column for perfect squares compared with [FINITE](../FINITE.md). Assign tile $i$ row $\lfloor i/d\rfloor$ and seven lanes beginning at $7(i\bmod d)$. The union $J$ of reservations lies in the box of dimensions $N,d,7d$ and has at least $7N(g-j)$ keys by considering only full tiles. [ArrayVolume](FccHP/ArrayVolume.lean) proves the lower bound by an injection from chosen edges, markers and lanes.

Extend that box by one in both directions on all three axes and let $E$ be its complement of $J$ within the extended box. Since $d^2\le g+2d$ and $s\ge1$,
$$
(d+2)(7d+2)\le 7g+64s\le71g,\qquad
|E|\le (7j+64s)N+142g.
$$
Delete from $J$ all keys within coordinate distance one of $E$. At most $27|E|$ keys are deleted. The whole unit cube centered at any remaining key lies in $J$, by symmetry of the distance and the one-layer extension. In particular all nine visits used by Grid.cost are present, including those on the parity-dependent adjacent rows. [KeyBoundary](FccHP/KeyBoundary.lean) uses the same finite-box lemmas as the soundness proof, here in the index space of visits.

The number of deleted visits plus the spare budget is at most
$$
27\big((7j+64s)N+142g\big)+3j\lfloor3N/2\rfloor
\le4000\big((j+s)N+g\big).
$$
Multiply by $24(M+1)\le48M$ and round the resulting constant up to 200000. [BoundaryCost](FccHP/BoundaryCost.lean) uses only natural-number inequalities.

## Same-word comparison

[Tripartite.reduction_word](FccHP/ReductionWord.lean) chooses the code before quantifying over packings, folds and scales. The word has the proved quadratic length bound. For a returned fold with approximation factor $1+a/b$, the comparison with any packing adds at most $24ah/b$ to the deficit allowance, with $h$ the H count. The theorem includes the explicit decoder and the unrounded exception inequalities. The [fields and packets](TOWER_PROOF.md) are constructed deterministically. See [the source reduction](THRESHOLD_PROOF.md) for the conditional circuit theorem and the remaining time obligations.

Run `python3 -B boundary_check.py` to check 1,052 arrays, including every subset of up to eight tiles for small marker counts, sizes on both sides of perfect squares, and 216-marker arrays. The direct nine-key test excludes 613,984 out of 1,069,761 visits. Even perfect packings can have excluded boundary visits.

# Approximation transfer for threshold circuits

[Threshold.Problem.Plan.ratio](FccHP/ThresholdMain.lean) and [Problem.easy](FccHP/ThresholdMain.lean) verify the numerical transfer in [Sections 4 and 5](../REDUCTION.md). They cover maximization and minimization, with nonnegative integer values and rational ratios strictly above one. A plan supplies the actual Boolean circuits, a reading of their witnesses, soundness of accepted witnesses and completeness for feasible thresholds. The [source compiler](SOURCE_PROOF.md) and [machine proofs](TIME_PLAN.md) supply the plan and running times.

## Thresholds and selection

Let $b\ge 2$ be an integer upper bound on the baseline ratio. Write $V$ for the baseline value, $R$ for the desired ratio. At $R\ge b$ just output HPPH and return the baseline. Otherwise choose a dyadic level $l$ as below, so $R\ge 1+2^{-l-1}$. Use $k=(b+1)2^{l+1}$ thresholds. This conservative choice makes $k$ monotone in $l$. Bernoulli's inequality gives $R^k\ge b$. It depends only on the source bound and the ratio.

At index $i$ require a feasible witness of value $x$ with $R^i V\le x$ for maximization, or $R^i x\le V$ for minimization. Each passing witness meets all earlier thresholds. From the [circuit-to-word theorem](VERIFIER_PROOF.md), every satisfiable prefix yields verified witnesses at its indices. [The decoder](FccHP/ThresholdSelect.lean) starts with the baseline, scans every output, checks feasibility and keeps the better value. It returns a feasible solution even on folds below the required approximation quality.

Here is a proof without identifying a last satisfiable index. Suppose the result of value $z$ fails against a feasible solution of value $y$. For maximization this means $Rz<y$, and for minimization $Ry<z$. The result meets threshold zero by selection. Whenever the result meets threshold $i$, the competing solution strictly beats threshold $i+1$. If this next index is in range, the whole prefix is feasible and selection must meet that threshold too. Iterating, the competitor strictly beats threshold $k$, contradicting the baseline guarantee and $R^k\ge b$. [Mode.guarantee](FccHP/ThresholdRatio.lean) proves the scalar statement and [Plan.transfer](FccHP/ThresholdTransfer.lean) applies it to the actual decoder. No objective value was divided out, so zeros need no special promise.

## The ratio function

Set $r_l=\mathrm{scale}(k,\mathrm{target}(16),l)$ using the count at level $l$. These are strictly increasing natural numbers. Write $u=R-1$ for the source excess. Match the following decreasing sequences by linear interpolation.
\[
 b,\ 1,\ 2^{-1},\ 2^{-2},\ldots \quad\longmapsto\quad
 2^{1-r_0},\ 2^{-r_0},\ 2^{-r_1},\ 2^{-r_2},\ldots
\]
Use slope one above $b$. Add one to the target excess. The first interval below $b$ uses level zero. The interval $(2^{-l-1},2^{-l}]$ uses level $l$. In either case target excess is at most $2^{1-r_l}$ and $R\ge 1+2^{-l-1}$. [Threshold.integral](FccHP/ThresholdDecode.lean) converts the rational bound to the integer folding comparison exactly.

[The interval search](FccHP/ThresholdLadder.lean) starts at the largest breakpoint and stops as soon as the lower breakpoint is strictly below the input. The denominator of a positive rational excess suffices as fuel since $2^{-d}<1/d$ for $d\ge 1$. It avoids computing later breakpoints. [The converter](FccHP/ThresholdMap.lean) is strictly increasing and positive on positive excesses. [Exchanging the two sequences](FccHP/ThresholdBreaks.lean) computes its inverse in both directions. This is a rational bijection, with no claim that the huge constants are practical.

Run `python3 -B threshold_check.py` for 910 forward and inverse comparisons on a smaller target sequence, 480 candidate selections, 6,720 exact threshold comparisons and 4,680 transfers in which the weakest available witness is supplied at each threshold. The tests include zeros, shared endpoints, and invalid candidates.

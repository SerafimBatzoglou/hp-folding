# Explicit constant-degree graphs for occurrence splitting

[Clause.Split.unrestricted_family](FccHP/SplitUnbounded.lean) removes the occurrence bound on the input formulas in the [one-word theorem](CLAUSE_PROOF.md). Its only input conditions are a nonempty indexed family and a positive clause count for each formula. The graph construction below discharges the cut premise in [occurrence splitting](SPLIT_PROOF.md). It supplies a direct proof of the expander ingredient of [SOURCE Section 1](../../HPAPX/SOURCE.md), using a zig-zag construction and a finite-field graph. The proof uses rational arithmetic.

## Walks and cuts

Represent a directed regular multigraph by a permutation $P$ of vertex-port pairs $X\times I$. A port $(x,i)$ leads to the vertex in the first coordinate of $P(x,i)$. Loops and repeated links are allowed. For a rational function write
\[
  Tf(x)=\mathbb E_i f(P(x,i)_1),\qquad E(f)=\mathbb E_x f(x)^2 .
\]
All means are uniform. A permutation preserves uniform measure and a walk preserves means. Say it contracts with constant $b$ if $E(Tf)\le bE(f)$ for every mean-zero function. This constant measures **squared** norm.

If $b=1/4$ and $|I|\ge8$, [Expander.expansion](FccHP/ExpanderExpansion.lean) gives the required cut property. Indeed, by the inequality for the square of a sum and then averaging,
\[
 E(f) \le 2E(f-Tf)+2E(Tf)
 \le 2\,\mathbb E_{x,i}(f(x)-f(P(x,i)_1))^2 + \tfrac12 E(f).
\]
Use the indicator of the smaller side of a cut minus its density $p$. Its energy is $p(1-p)\ge p/2$. The mean squared difference on the right is the fraction of ports crossing in either direction. That fraction is at least $p/8$, so the number of such ports is at least the size of the smaller side.

## A small graph with a proved contraction

Take the prime $q=449$ and $V=\mathbb F_q^8$. For $a\in\mathbb F_q$ set $d_a=(1,a,\ldots,a^7)$. A port $(a,t)$ at $x$ goes to $x+t d_a$ and keeps its label. Translation gives the inverse by subtraction. The operator is the average over $a$ of
\[
                L_a f(x)=\mathbb E_t f(x+t d_a).
\]
[Expander.Lines](FccHP/ExpanderLines.lean) proves that these line averages commute, preserve the mean and satisfy $L_a^2=L_a$. Indeed, translating the starting point by a multiple of $d_a$ only permutes the summands. Averaging the product $f L_a f$ along that line gives $(L_a f)^2$, which proves
\[
                E(L_a f)+E(f-L_a f)=E(f).
\]
Any eight distinct $d_a$ span by the Vandermonde determinant. A function fixed by the corresponding averages is invariant under translation by every multiple of each of the eight directions, hence under every translation. With zero mean it vanishes. See [moment_rigid](FccHP/ExpanderMoment.lean).

Here is the [projection count](FccHP/ExpanderCount.lean). For disjoint sets of directions $A,U$, and a mean-zero $f$ fixed on $U$, prove
\[
           \sum_{i\in A} E(L_i f) + |U|E(f) \le 7 E(f).
\]
When $A$ is empty this follows from $|U|\le7$ or the preceding vanishing result. Remove $a$ from $A$ and split $f$ into $g=L_a f$ and $h=f-g$. Both are mean-zero and fixed on $U$ by commutation. Apply induction to $g$ with fixed set $U\cup\{a\}$, and to $h$ with $U$. For every remaining $i$, the two projected energies add to $E(L_i f)$ by the same orthogonal splitting applied to $L_i f$. The extra fixed direction contributes exactly $E(g)$, the missing summand. Adding proves the inequality. With $U$ empty and all directions in $A$, the energy of their average is at most the average of their energies. [small_rate](FccHP/ExpanderSmall.lean) gives contraction $7/q\le1/64$.

## Keeping the degree fixed at every depth

Begin at one vertex with $q^4$ ports and the identity permutation. It contracts with constant $1/4$ since every mean-zero function vanishes. Suppose the current graph has this contraction. Square its walk, retaining both returned port labels. This gives $q^8$ ports and contraction $1/16$. Identify a port with a point of $V$ by its base-$q$ digits.

The new vertices are pairs of old vertices and squared-walk ports. A step uses two independently chosen small-graph ports. First move within the port labels by the small graph, then apply the squared-walk permutation, then take the other small step on the resulting port label. The returned ports make the entire map invertible. [Expander.zig_walk](FccHP/ExpanderZig.lean) verifies the walk identity on this exact permutation. The new degree is $(q^2)^2=q^4$ and the vertex count is multiplied by $q^8$.

For the [contraction estimate](FccHP/ExpanderProduct.lean), split any mean-zero function $f$ on the new vertices into its fiber averages and its residual, of energies $A,B$ respectively. Thus $E(f)=A+B$. The first small step preserves the averages and leaves residual energy at most $B/64$. After the middle permutation, the fiber averages are the squared walk applied to the original averages plus the averages of the transported residual. Their energy is at most
\[
                 2A/16 + 2B/64.
\]
The permutation preserves total energy, which is at most $A+B$. The last small step preserves the new averages and leaves residual energy at most $(A+B)/64$. The resulting total is at most $(A+B)/4$. This proves the induction. All identifications use explicit bijections, and [Expander.sequence_cuts](FccHP/ExpanderPrime.lean) verifies the cut property for every depth.

## Composition and limitations

At depth $t$ the order is $(449^8)^t$. The [padding proof](SPLIT_PROOF.md) converts these graphs to all orders with degree $D=449^{12}$. Thus [Split.cuts](FccHP/SplitUnbounded.lean) holds even at size zero. The formula theorem uses the same word and the same assignment recovery as before, including its quartic length bound at fixed parameters. No assumption about the original variable degrees is required.

After building, run `python3 -B expander_check.py`. Python independently computes the port map and its inverse using only modular arithmetic, digit operations and recursion. The Lean executable matches both directions on 392 queries across 14 orders at depths zero through four, including the boundary between active and unused port groups. This is a test of the implementation. The kernel proof applies to all orders and all cuts.

The fixed degree is far too large for an actual full reduction run. A port can be evaluated without listing all ports, and two recursive calls per level at logarithmic depth give polynomially many calls. The [walk estimate](MIXING_PROOF.md) also proves quantitative mixing on every positive order. [Witness protection](PROTECTION_PROOF.md) is verified separately. See the [assignment tester](TESTER_PLAN.md), [graph code](POLYNOMIAL_TIME_PROOF.md) and [machine proofs](TIME_PLAN.md) for their roles in the reduction.

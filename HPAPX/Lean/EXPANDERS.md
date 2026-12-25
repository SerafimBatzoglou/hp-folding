# A concrete expander family for every vertex count

[Mix.family_ok](CubicHP/AllSizes.lean) proves the required
[Expansion.Family](CubicHP/Ports.lean) for the explicit function
**Mix.family**. [BinarySource.from_assignment_tests](CubicHP/ExpanderReduction.lean)
uses it in the HP approximation theorem. This discharges the mathematical
expander assumption. The construction uses the zig-zag product with a
small graph defined by translations in a prime field.
All averages and squared norms below can be taken over the rationals.
[The machine proof](AMPLIFIER_MACHINES.md) constructs the actual tables
and computes projected ports at polynomial cost.

## The small graph

[MeanSquare](CubicHP/MeanSquare.lean) and [PermutationWalk](CubicHP/PermutationWalk.lean)
give the averaging identities. [LineAverage](CubicHP/LineAverage.lean)
constructs the projections.

Set $q=257$, $K=\mathbb Z/q\mathbb Z$, $B=K^8$ and $D=|B|=q^8$.
Give each vertex of $B$ the $q^2$ moves
$$
 x\longmapsto x+b v_a,\qquad
 v_a=(1,a,a^2,\ldots,a^7),\quad (a,b)\in K^2 .
$$
Each move is a permutation. For rational functions on a finite set
write $E(f)=\sum_x f(x)^2$ and use the corresponding sum inner product.
Write $P_a$ for averaging over $b$ in the displayed formula. Each $P_a$
is an orthogonal projection. Averaging twice adds two independent
uniform scalars, and reversing a translation negates $b$. The projections
commute because translations commute. The product for any eight distinct
directions averages over the entire space. Indeed their vectors form a
basis by the Vandermonde determinant, so the eight independent scalars
parametrize every translation exactly once.

For mean-zero $f$ this gives
$$
\sum_{a\in K} E(P_a f)\le 7 E(f).
$$
In [the Lean argument](CubicHP/Projectors.lean), split $f$ successively by the pairs $P_a,I-P_a$. These
are orthogonal splits. Commutativity ensures every later split preserves
the ranges and kernels from earlier splits. The resulting orthogonal
pieces sum to $f$. Each is fixed by the projections selected for it
and killed by the others. All pieces have zero sum since both operators
preserve the zero-sum subspace. If eight projections fix a piece it
must vanish, by the product property above. Each remaining piece
contributes its energy at most seven times to the left hand side.
Lean inducts on the remaining directions. It tracks which projections
already fix or kill the piece. [MomentSpan](CubicHP/MomentSpan.lean)
proves a fixed function is invariant under each corresponding translation
and hence constant if eight directions fix it. The proof uses injectivity
of the transposed Vandermonde matrix and finiteness to obtain surjectivity.

Let $H$ be the average of the $P_a$. By the squared norm inequality for
averages, $E(Hf)\le(7/q)E(f)\le E(f)/32$ for mean-zero $f$.
For arbitrary inputs it is a contraction because it averages permutations.
[SmallGraph](CubicHP/SmallGraph.lean) proves both estimates with the field
size left general until the last bound, where 224 elements suffice.

## The recursion

Start with a singleton and $D$ identity permutations. At each stage on
$V$, label the $D$ permutations $\pi_c$ by $c\in B$. Let $M$ be the
operator averaging $f(\pi_c x)$ over $c$. Maintain the invariant
$$
E(Mf)\le E(f)/16\qquad \text{when }\sum f=0.
$$
It holds on the singleton. Enlarge the space to $V\times B$. Let $P$
average within each label fiber, $L$ apply $H$ within each fiber, and
$R$ act by the permutation $(x,c)\mapsto(\pi_c x,c)$. Put $T=LRL$.
A step uses two independent small moves. The new graph uses $T^2$,
hence four such moves indexed by $(K^2)^4$, exactly $D$ permutations.
Group the eight coordinates in order to identify this set with $B$.

For mean-zero $f$ put $u=Pf$, $w=Lf-u$. Then $E(u)\le E(f)$ and
$E(w)\le E(f)/32$ by applying the small graph bound to $f-Pf$ in
each fiber. The function $u$ is constant on each fiber with zero
overall mean. Consequently $PRu$ is the old operator on the base
function repeated $D$ times, so $E(PRu)\le E(u)/16$. Also
$E(PRw)\le E(w)$. The fiber mean of $T f$ is $PRLf$ and the
remaining part is orthogonal to it. Thus
$$
\begin{aligned}
 E(Tf)&\le E(PRLf)+E(RLf)/32\\
      &\le 2 E(PRu)+2 E(PRw)+E(f)/32\\
      &\le (2/16+3/32)E(f)=7E(f)/32.
\end{aligned}
$$
All operators preserve the total sum. Applying this twice gives
$(7/32)^2\le 1/16$ as required. No symmetry of the large graph is
needed.

The [block projection](CubicHP/FiberMean.lean), [small moves](CubicHP/Within.lean)
and [zig-zag calculation](CubicHP/Zigzag.lean) prove the recurrence.
[Conjugation](CubicHP/Conjugation.lean) and [PowerGraph](CubicHP/PowerGraph.lean)
implement the renumbering. [FixedSeed](CubicHP/FixedSeed.lean) instantiates
the field, labels and graph generator, including a proof of primality.

## From powers of D to every vertex count

At a constructed size $N=D^j$ and for a set $U$ of size $s$, put
$f=1_U-s/N$. If $C$ is the number of outgoing ports from $U$ to its
complement, permutation invariance gives
$$
 C/D=E(f)-\langle f,Mf\rangle
 \ge (E(f)-E(Mf))/2
 \ge (15/32)s(N-s)/N
 \ge (15/64)\min(s,N-s).
$$
The first inequality follows by expanding $E(f-Mf)\ge0$. In particular
$C\ge\min(s,N-s)$. [CutEnergy](CubicHP/CutEnergy.lean) and
[CutCount](CubicHP/CutCount.lean) use the equivalent calculation for
the loss of indicator energy under averaging. The constant part cancels.

For a requested $n>0$ take the least power $N\ge n$, so $N<Dn$.
Number the vertices from zero in base $D$ and project by remainder
modulo $n$. Give vertex $i$ the $D^2$ ports $(a,c)$ with $0\le a<D$,
$c\in B$. If $i+na<N$, apply $\pi_c$ there and project the destination.
Otherwise use a loop. For a fixed destination there are at most $D$
lifts and exactly $D$ real incoming ports per lift before projection.
All padded loops are already counted among the outgoing ports. Thus
at most $2D^2$ distinct ports are incident to any vertex.

If $|S|\le n/2$, the preimages of $S$ and its complement both have
size at least $|S|$, since the projection is onto. Every outgoing
crossing of the preimage yields a distinct outgoing crossing port
of $S$. This proves the desired contract with port count $D^2$,
incidence bound $2D^2$ and inverse expansion $1$. For $n=0$ the port
domain is empty and the only cut is empty.

[SlotProjection](CubicHP/SlotProjection.lean) implements an injection on
the full port set. [PortDegree](CubicHP/PortDegree.lean) counts incidence
via its two endpoint projections. [ProjectedCut](CubicHP/ProjectedCut.lean)
proves the cut injection. [AllSizes](CubicHP/AllSizes.lean) chooses the
exponent by ceiling logarithm.

A permutation evaluation makes two recursive calls on the previous
level, with the other work polynomial in the digit length. Since
$2^j\le D^j=N<Dn$, explicitly listing every edge is polynomial in $n$
with absolute constants. This cost estimate also needs formalization.
The constants preclude direct large-scale tests of the full graph.

[Finite checks](check_expanders.py) test the numerical inequalities,
1,024 distinct-direction matrices and as many singular controls over
the proposed field. At dimension three over the field of size five
they enumerate the translations for every triple of directions. For
the quotient step they use smaller unrelated permutation graphs and
check the crossing counts for all 8,828 small subsets at sizes 1 to 13.
For a separate check of the actual generator, [EmitExpanders](EmitExpanders.lean)
evaluates 2,340 ports across 13 vertex counts, including sizes immediately
below and above powers of $D$. [An independent implementation](check_recursive.py)
uses integer digits and modular powers to reconstruct both destination
and outgoing label at every level. The cases include 1,108 live and
1,232 padded ports. The 1,632 distinct input ports have distinct outputs.

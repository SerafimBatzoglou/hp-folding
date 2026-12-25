# One HP word for a family of threshold tests

This is the Lean proof of the numerical and solution transfer in
[TRANSFER](../TRANSFER.md). It starts from a **supplied** family of
graphs and recovery functions satisfying [Source](CubicHP/ThresholdReduction.lean).
The assignment tester, graph construction and efficient computation of
all maps are separate obligations.

## What the theorem says

Fix positive integers $u>v$ giving the requested source ratio $u/v$.
A source [instance](CubicHP/Graded.lean) has a Boolean feasibility check,
a natural-valued objective, a choice of maximization or minimization and
a baseline answer of ratio at most $A$. All ratios are cross-multiplied.
For maximization an answer $y$ must be feasible and satisfy
$v\,\mathrm{value}(x)\le u\,\mathrm{value}(y)$ for **every** feasible $x$.
For minimization interchange $x$ and $y$ in this inequality.

The source graphs have maximum degree $\Delta$. For a satisfiable test
we require a perfect triangle packing and a function returning an
accepting witness on any packing missing $d$ of the $s$ triangles
with $qd<s$. Eventually choose a positive integer $q$ with $1/q$
at most the source extraction constant. A recovery function may return
the baseline on failure. There is no promise on unsatisfiable tests.

[Threshold.guarantee](CubicHP/ThresholdGuarantee.lean) chooses a code
family once for these constants, before the instance, the graphs and
all folds. It defines a single word and a function from an unrestricted
fold of this word to a source answer. The answer is always feasible.
A target ratio at most $1+2^{-r}$ guarantees the requested source
ratio. The more general [Threshold.transfer](CubicHP/ThresholdReduction.lean)
accepts any family satisfying the proved image bound, any sufficiently
large number of thresholds, and target numerator increment up to two
over denominator $2^r$.

## Tests and selection

Write $V$ for the baseline value. Test $i$ requires feasibility and
$$
 u^i V\le v^i\,\mathrm{value}(x)\quad\text{for maximization},\qquad
 u^i\,\mathrm{value}(x)\le v^i V\quad\text{for minimization}.
$$
Use $J=Av+1$ tests starting at zero. Multiplication by $u\ge v+1$
proves inductively $(v+j)v^j\le vu^j$. Hence $Av^J\le u^J$.
This [explicit count](CubicHP/ThresholdCount.lean) may exceed the
least one in the manuscript. It is fixed for each requested rational
ratio and is independent of the instance.

The baseline passes test zero. Passing a later test implies passing
every earlier test by multiplying through by the appropriate power
of $v$. Let $k$ be the last feasible index. In maximization every
feasible $x$ satisfies
$$
 v^{k+1}\,\mathrm{value}(x)\le u^{k+1}V.
$$
For $k+1<J$ this follows from failure of the next test. At $k+1=J$
it follows from the baseline bound and the choice of $J$. For any $y$
passing test $k$, combine this with $u^k V\le v^k\,\mathrm{value}(y)$
and cancel $v^k$. In minimization the corresponding inequalities are
$v^{k+1}V\le u^{k+1}\,\mathrm{value}(x)$ and
$u^k\,\mathrm{value}(y)\le v^k V$. Cancel $u^k$.
[LastTest](CubicHP/LastTest.lean) includes both cases and never divides by
an objective value. Thus even the zero case can use the same reduction.

The actual [selector](CubicHP/SelectAnswer.lean) starts with the baseline
and retains the better feasible answer when considering each candidate.
Induction proves it passes every test passed by any candidate. Only
the proof uses $k$. The encoder and the selector have no such input.

## Integer copy weights

Put $B=2^r$, $R=r^{100}$, $s_i$ the number of edges per type in graph
$i$, and $P=B^2+\sum_i s_i$. Form the integer targets and weights
$$
 z_i=P R^{J-1-i},\quad c_i=\lfloor z_i/s_i\rfloor+1,\quad x_i=c_i s_i.
$$
This version adds one copy even on exact division. Since
$0<s_i\le P\le z_i$, the actual weights satisfy $z_i\le x_i\le2z_i$.
For $R\ge2$, induction gives $R\sum_{e<t} R^e\le2R^t$. The exponents
$J-1-i$ are distinct. For indices strictly after $k$ they are all
below $J-1-k$. [Weights](CubicHP/Weights.lean) and
[ComponentMass](CubicHP/ComponentMass.lean) therefore give, with
$g=\sum_i x_i$ and $x=x_k$,
$$
 B^2\le g\le 4P R^J\le4R^J x,\qquad
 R\sum_{i>k}x_i\le4x.
$$
The upper bound is linear in the supplied total graph size up to
fixed constants. [ThresholdWord](CubicHP/ThresholdWord.lean) bounds
the emitted word length using this estimate and the compiler size
bound. An output length bound alone does not prove a time bound.

## Graphs and recovery

[Copies](CubicHP/Copies.lean) numbers edges of each type by threshold,
then copy, then local edge. [UnionGraph](CubicHP/UnionGraph.lean) tags
each vertex with its threshold and copy using injective natural number
pairing. All endpoint occurrences of one vertex are confined to one
copy, so the degree bound is preserved. The equalities at the corners
of a triangle force the three edges into the same copy. Consequently
local packings can be combined, and every packing restricts to local
packings with [exactly additive losses](CubicHP/UnionPacking.lean).

For comparison, use perfect packings through $k$ and leave all later
copies empty. Their entire cost is $j=\sum_{i>k} x_i$. For an approximate
fold the [graph comparison](FORWARD.md#approximate-folds-and-the-recovered-packing)
bounds the number $t$ missed by the decoded packing by
$$
 Bt\le C(g+Bj),\qquad C=(10^{50}+192\Delta)r^{28}.
$$
Choose $r$ so that $8qC<R$ and $8qC R^J<B$. Then
$2qCg<Bx$ and $2qCj\le x$. Multiplying the comparison by $2q$ proves
$qt<x$. This [strict inequality](CubicHP/Squeeze.lean) applies even
when the last index is feasible and $j=0$. If every copy at $k$ had
local loss $d$ with $qd\ge s_k$, these copies alone would contribute
at least $c_k s_k=x$ to $qt$. [GoodCopy](CubicHP/GoodCopy.lean) rules
this out. Applying the recovery functions to every restricted packing
therefore supplies a candidate passing test $k$.

One explicit [calibration](CubicHP/Calibrate.lean) takes $r=2^L$ with
$$
 L\ge4096+8q(10^{50}+192\Delta)+100J.
$$
Indeed $8qC<r^{29}\le R$. Also $8qC R^J<r^{29+100J}\le 2^{L^2}
\le2^r$, since $L^2\le 2^L$ in this range. Such constants serve only
to prove existence at fixed accuracy.

## Independent finite check

[EmitUnion](EmitUnion.lean) uses a deliberately tiny parameter to
exercise the actual graph assembly and restriction functions on three
different component sizes. [The Python checker](check_union.py)
enumerates all $35^3$ candidate triples, checks vertex ownership,
edge uniqueness and degree, and compares the packing in each of 21
copies to a direct calculation after deleting every fifth triangle.
Merging two B vertices in distinct copies leaves the triangle set
unchanged while violating the degree bound. This negative control
shows why the degree check is needed separately. The finite fixture
makes no expansion or approximation claim at its small parameter.

[The weighted union machines](UNION_MACHINES.md) implement this assembly
and the reverse enumeration for arbitrary request parameters and
positive graph sizes. The decoder applies recovery to every copy in
order. The existence of one sufficiently good copy is used in the
proof of the objective guarantee.

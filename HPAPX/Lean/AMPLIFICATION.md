# Direct recovery by reversing gap amplification

**Lean status.** All three steps and their composition are now proved.
[CircuitTransfer.recovery](CubicHP/CircuitTransfer.lean) gives a single
fixed amplifier with exact recovery for arbitrary satisfiable systems
of ternary Boolean tests. [CircuitTransfer.guarantee](CubicHP/CircuitTransfer.lean)
specializes the reduction to supplied threshold circuits. It requires
the source seed guarantee and a bound on feasible candidate lengths.
It uses no external tester, PCP theorem or expansion hypothesis.
[Uniform generation of the original threshold circuits](THRESHOLD_MACHINES.md)
is proved. [The iteration machines](ROUND_MACHINES.md) reduce the
amplification runtime to the one-round machine proofs. [Game machines](GAME_MACHINES.md)
reduce both one-round programs to normalized port lookup. [The complete machine proof](AMPLIFIER_MACHINES.md) supplies this lookup and proves both programs. Independent expert review is pending.

This is a second route to the [same source contract](CubicHP/TestSource.lean).
It specializes the gap amplification strategy behind the assignment
tester of [SOURCE](../SOURCE.md) to recovery. The original
[tester reduction](HOMOGENEOUS.md) is still available. The direct route
uses a decoder for the entire assignment after every round. It avoids
maintaining a particular set of input bits throughout amplification.

## What is proved in Lean

For a circuit with $m$ inputs and $g$ two-input gates, keep one bit per
wire. For each gate, impose its relation on the two incoming bits and its
output. Impose the final output value one using the same address three
times. Thus there are $m+g$ variables and $g+1$ ternary Boolean tests.
[CircuitProgram](CubicHP/CircuitProgram.lean) represents the computation
as a sequence in which a fresh result is prepended to the wire list.
[CircuitRows](CubicHP/CircuitRows.lean) and
[CircuitCorrect](CubicHP/CircuitCorrect.lean) prove that every accepting
input extends by these actual gate values, and projection of any
satisfying assignment gives an accepting input. Unused inputs, repeated
addresses and circuits with no gates are allowed.

A step sends a nonempty list of $l$ tests to $l'>0$ ternary tests with
both $l'$ and the new number of variables at most $Cl$. It must preserve
satisfiability. For every assignment with failed fraction $z<1/R$ on a
transformed YES instance it must return an original assignment with
failed fraction at most $z/2$. This is a pointwise decoder guarantee.

For the original $l$ take $j=\lceil\log_2 l\rceil$ steps. Completeness
propagates forward. The threshold propagates backward because each
successive error fraction is at most half the preceding one. After all
steps the original error count is at most $lz/2^j<1$. Thus it is zero.
The argument works also for $l=1,j=0$. Lean [composes the reverse
maps](CubicHP/AmplifyRun.lean) and [cancels intermediate row counts](CubicHP/AmplifyLoss.lean)
using integer inequalities. The [output row count](CubicHP/AmplifySize.lean)
is at most $C^j l\le(2l)^C l$ since $C\le2^C$. For the variable count
one can add the original number of variables to this bound. The proof
of size does not supply a running-time theorem.

[CircuitSource](CubicHP/CircuitSource.lean) feeds the decoded input
through the binary candidate representation. The threshold circuit
tests feasibility and the appropriate integer comparison. The resulting
[HP transfer](CubicHP/CircuitReduction.lean) uses the same word compiler,
expanders, tower labels and invertible ratio map as before. In this
route no witness error-correcting code is needed.

[EmitCircuits](EmitCircuits.lean) and [check_circuits.py](check_circuits.py)
cover all pairs of binary truth tables for three wiring patterns. The
checker recomputes every error count and projection for 12,288 full
assignments of 768 circuits, including repeated wires, aliases to an
earlier output and unused input bits. There are 1,536 satisfying extensions.

## Step 1. Put the tests on a mixing graph

Set $D=257^8$ and take the least $N=D^j\ge l$. Then $N<Dl$. The first
$l$ vertices are rows. A vertex label is a triple of bits intended for
the three occurrences in that row. Padding vertices carry the same
alphabet without tests. Construct the [occurrence expander](BINARY.md)
using these occurrences, with $D^2$ ports per occurrence. This uses only
the addresses. Ignore any signs. Every port has a destination occurrence
of the same variable, and the full mapping from (occurrence, port) to
(destination occurrence, destination port) is a permutation by the
[slot construction](EXPANDERS.md). On padding vertices use the identity.

Choose between two kinds of steps with equal probability.

1. Choose a uniform one of the three positions and a uniform occurrence
   port, and choose the forward permutation or its inverse uniformly.
   A forward constraint tests the source row predicate and equality
   of the bits at both selected positions. An inverse move uses the
   reversed predicate. On padding vertices always accept.
2. Take an unconditional mixing step on the $N$ vertices. One option
   is to choose independent uniform indices $i,j$ of the [power graph](CubicHP/FixedSeed.lean),
   apply $\pi_i$ followed by $\pi_j^{-1}$ and always accept. The reverse
   port uses $(j,i)$. The two kinds can be padded by independent unused
   port indices to have identical counts.

This gives a constant-size port set with an involution on vertex-port
pairs that interchanges the endpoints and reverses the test. Uniform
vertices are stationary. Satisfying assignments induce perfect labels.
Let $x$ be the fraction of failed directed ports. The number $b$ of bad
forward occurrence ports satisfies $b\le 4N(3D^2)x$. Round the bits
of each variable by majority. At most $b$ positions change by the
proved expansion bound with inverse expansion one. Each previously
invalid row already costs at least one failed forward port. Hence the
recovered fraction of failed original rows satisfies
$$w\le 2b/l\le 24D^3x.$$

Use normalized squared norm on vertices. Every permutation of the full
port set followed by averaging contracts the squared norm by Jensen's
inequality. In the unconditional step the operator is $MM^*$ for the
power graph operator $M$. It contracts squared norm by at most $1/16$
on mean-zero functions since $M^*$ preserves means and contracts norm.
The full step $P$ therefore has squared norm factor at most
$(1+1/16)/2=17/32\le(3/4)^2$ on that subspace.

### Lean proof of step 1

[FullPorts](CubicHP/FullPorts.lean) sorts the occurrences of each
variable and lifts the local permutation to a map on all occurrence
and port pairs. Equal outputs imply the same variable. Within its fiber
the local routing is injective, so both inputs are equal.
[PaddedPorts](CubicHP/PaddedPorts.lean) extends this map by the identity.
A finite scan implements the inverse. In [SymmetricPorts](CubicHP/SymmetricPorts.lean)
the forward and reverse orientations have exactly the same average
failure by reindexing. Thus if $b$ is the number of failed forward
ports the exact identity is
$$
x=\frac{b}{2N(3D^2)}.
$$
This is twice the lower bound used above. The proof retains the
conservative coefficient $24D^3$ to keep the same walk length.

[MixingPorts](CubicHP/MixingPorts.lean) retains both sets of port coins,
uses the selected move, and preserves the unused coins. The unconditional
step sends $(v,i,j)$ to $(\pi_j^{-1}\pi_i v,j,i)$. Averaging the two
operators gives the claimed norm bound. [OccurrenceGame](CubicHP/OccurrenceGame.lean)
verifies the actual two checks at every lifted occurrence.
[OccurrenceCost](CubicHP/OccurrenceCost.lean) injects the invalid rows
using the first position and port, and independently injects the broken
equalities using their original port numbers. Both images can overlap,
so we add their bounds. Any newly invalid row must contain a changed
occurrence. [NormalizedRate](CubicHP/NormalizedRate.lean) converts counts
to fractions with all nonzero denominators discharged.
[NormalizeFixed](CubicHP/NormalizeFixed.lean) instantiates
[Normalizer.amplifier](CubicHP/Normalizer.lean) using the explicit graph
family and the eight labels given by triples of bits.

## Step 2. Test predictions along a variable-length walk

Choose an odd constant $T=2t+1$, specified below. A new vertex label
is a table with one entry in the eight-symbol alphabet for each port
sequence of length $0$ through $t$. The intended entry is the label
of the vertex reached by that sequence. No consistency of a supplied
table is presumed.

Sample a uniform initial vertex, a walk of $T$ independent uniform
outgoing ports and an independent uniform length $L\in\{1,\ldots,T\}$.
Test only the two label tables at times $0,L$. For **every** split
$L=i+1+j$ with $0\le i,j\le t$, test the directed edge at position
$i+1$. Use the prediction of its tail obtained by following the first
$i$ ports from the left, and the prediction of its head obtained by
following the final $j$ ports in reverse from the right. The reverse
sequence uses the incoming port at each step. The test relation depends
only on the selected walk and the two table labels. Repeated vertices
and loops are allowed. The unused suffix ensures all tests are equally
weighted. Honest tables give perfect completeness.

At a vertex $v$, decode by plurality over the following experiment.
Choose a length uniformly in $0,\ldots,t$, walk that many steps from
$v$, and ask the terminal table for its prediction along the reversed
walk. Fix the smallest maximizing symbol. The probability of this
symbol is at least $1/8$. The distribution weights lengths equally,
so one must pad shorter walks by unused coins before counting votes.

Let $x$ now denote the base failure fraction of these decoded labels.
Let $X$ count splits in the sampled test for which the directed edge
fails on the decoded labels and both endpoint predictions equal those
labels. Let $Z$ be the number of failed base edges on the whole
$T$-step walk. Thus $X\le Z$ and $X>0$ forces test failure. For a fixed
split, condition on the middle directed port. The reversed prefix and
forward suffix are independent walks from its endpoints. This follows
by reversing the prefix with the port involution, a bijection for each
length. The middle port is uniform by stationarity. Summing over all
$(t+1)^2$ choices of $(i,j)$, each with weight $1/T$ from the length
choice, independently averages the two vote distributions. Therefore
$$
 \mathbb E X\ \ge\ \frac{(t+1)^2 x}{64 T}\ \ge\ Tx/256 .
$$

For two positions separated by $a$ intervening steps, the probability
of both edges failing is $\langle p,P^a p\rangle$, where $p(v)$ is
the fraction of outgoing ports violating a constraint at $v$. The same
fraction applies to incoming ports by the involution. The mean is $x$
and the centered squared norm is at most $x$. Cauchy-Schwarz and the
mixing estimate give at most $x^2+(3/4)^a x$. Summing diagonal and
off-diagonal terms gives $\mathbb E Z^2\le 9Tx+(Tx)^2$ since the
geometric series sums to four. If the new failed fraction is $y$,
Cauchy-Schwarz applied to $Z$ times the failure indicator yields
$$
 (Tx/256)^2\le y\,(9Tx+(Tx)^2).
$$
When $131072y<1$ it follows that $Tx\le18\cdot65536 y$, also when $x=0$.

### Lean proof of step 2

A shorter recurrence gives the same second moment. Write $m$ for the
binary mark of a failed directed edge. It is invariant under the
involution. Define $p(v)$ as its outgoing mean, $x$ as the mean of $p$,
$F_n(v)$ as the conditional expected number of marks on an $n$-step
walk from $v$, and $H_n$ as the unconditional second moment of that
number. [PortMoments](CubicHP/PortMoments.lean) gives
$$
F_{n+1}=p+PF_n,\qquad
\mathbb E F_n=nx,\qquad
H_{n+1}=x+2\mathbb E[pF_n]+H_n .
$$
For the cross term change variables to the reversed first edge.
The mark is unchanged and the continuation starts at the new tail.
The empty walk has zero count. These identities use the actual port
permutation and allow repeated edges.

Center a function by subtracting its mean. Using normalized squared
norms, the centered $p$ has energy at most $x$. The inequality
$(a+b)^2\le4a^2+\frac43 b^2$ and contraction give
$$
\operatorname{Var}(F_{n+1})\le 4x+\tfrac34\operatorname{Var}(F_n).
$$
Hence the variance is at most $16x$ for all $n$. For centered factors
apply $ab\le 2a^2+b^2/8$. This bounds the covariance by $4x$ and
$\mathbb E[pF_n]\le nx^2+4x$. The recurrence proves
$H_n\le 9nx+(nx)^2$ by induction. [PortVariance](CubicHP/PortVariance.lean)
uses sums of squares scaled by the common vertex count.
[PortHit](CubicHP/PortHit.lean) applies finite Cauchy–Schwarz.

[ReverseTape](CubicHP/ReverseTape.lean) and [WalkAverage](CubicHP/WalkAverage.lean)
prove the change of variables on the prefix as a bijection, including
the exact return ports. [WalkIndependent](CubicHP/WalkIndependent.lean)
and [WalkSplits](CubicHP/WalkSplits.lean) obtain the product of votes.
[WalkBudget](CubicHP/WalkBudget.lean) injects $(i,j)$ into
$(i+j,i)$, indexing the sampled length minus one and the marked edge.
Thus the sum charged to each path is bounded by the sum over lengths of
the rejection indicator times its mark count. This proves the required
lower bound directly on the cross term with the failure indicator.

[WalkGame](CubicHP/WalkGame.lean) uses a table indexed by the length
and a full sequence of $t$ ports, with unused positions in each address
set to the default port. Unused cells can take any value. The
[plurality decoder](CubicHP/WalkVotes.lean) uses the exact uniform mean
for each length before averaging over lengths. This equals counting
votes with unused random coins. [WalkSound](CubicHP/WalkSound.lean)
proves soundness on arbitrary tables. [WalkCompiler](CubicHP/WalkCompiler.lean)
combines the actual two stages and proves exact size factors per vertex.

## Step 3. A ten-query test for an arbitrary two-label relation

Let $B$ be the table alphabet from step 2 and $S=B\times B$. For each
vertex give a Boolean table $V$ indexed by all functions $B\to\mathbb F_2$.
For each constraint give a separate Boolean table $f$ indexed by all
functions $S\to\mathbb F_2$. Honest tables evaluate the supplied function
at the vertex label or at the ordered pair of labels. Both sizes are
constants independent of the original problem size.

For a test with relation indicator $r:S\to\mathbb F_2$ and endpoints
$u,v$, independently choose uniform $a,b,c:S\to\mathbb F_2$ and
$p:B\to\mathbb F_2$. All sums and products of functions are pointwise
over $\mathbb F_2$. Write $D_h f(c)=f(c+h)+f(c)$.
Check the conjunction
$$
\begin{aligned}
 f(a)+f(b)&=f(a+b),\\
 D_{ab} f(c)&=f(a)f(b),\\
 D_r f(c)&=1,\\
 D_{p\circ\pi_1} f(c)&=V_u(p),\\
 D_{p\circ\pi_2} f(c)&=V_v(p).
\end{aligned}
$$
The first row uses three addresses. The other rows share $f(c)$ and
each uses one translated address. The last two add one vertex address
each. Thus the arity is ten even when some addresses coincide. Perfect
labels give perfect Boolean assignments.

Consider one constraint with rejection probability $\eta<1/100$.
For each fixed $h$, define $g(h)$ by majority of $D_h f(c)$. For
independent uniform $a,b$, the additivity tests at $(a,b)$ and
$(a+h,b+h)$ together imply $D_h f(a)=D_h f(b)$. The disagreement
probability is at most $2\eta$. The minority probability is at most
the disagreement probability, so
$$\Pr_c[D_h f(c)\ne g(h)]\le2\eta\qquad\text{for every }h.$$
For any $h,k$ use $D_h f(c)+D_k f(c+h)=D_{h+k} f(c)$. With probability
at least $1-6\eta>0$ all three derivatives agree with their majorities.
Thus $g$ is additive. For uniform $h,c$, the derivative differs from
$f(h)$ with probability at most $\eta$ by the first row. Whenever
$f(h)\ne g(h)$ that conditional probability is at least $1/2$, so
$\Pr_h[f(h)\ne g(h)]\le2\eta$.

Consequently $g(ab)=g(a)g(b)$ except with probability at most $7\eta$,
using the multiplicativity test, two comparisons with $f$ and the
uniform derivative bound conditional on $a,b$. The discrepancy
$g(ab)+g(a)g(b)$ is bilinear. If nonzero it equals one on at least
a quarter of pairs. Indeed at least half the first arguments induce
a nonzero linear form, by translating with a fixed such argument.
Each nonzero linear form is one exactly half the time. Since $7\eta<1/4$
multiplicativity holds everywhere. Likewise the third test and the
derivative bound force $g(r)=1$.

Such a map $g$ is evaluation at one point of $S$. Expand $r$ in singleton
indicators. At least one singleton with $r=1$ must have image one by
additivity. Multiplying an arbitrary function by this singleton shows
that its image equals its value at that point. Thus the selected pair
satisfies the relation. The two projection tests imply that each incident
vertex table disagrees with evaluation at its selected label on at most
a $3\eta$ fraction of addresses. Distinct evaluations disagree on exactly
half of all addresses, by toggling one bit. Hence nearest evaluation
with any fixed tie rule recovers both labels. This argument covers a
loop with the same vertex at both ends. An empty relation has no good
edge table.

Decode all vertices by nearest evaluation. A failed edge can only come
from a block with $\eta\ge1/100$, so the failed edge fraction is bounded
by 100 times the failed fraction of ten-query tests. Convert these tests
by the existing [truth-table construction](TESTER.md) and use the
resulting clauses as ternary predicates. This gives
$$y\le K z,\qquad K=100\cdot2^{10}(10+2)=1{,}228{,}800,$$
where $z$ is the final ternary failure fraction. The factor is independent
of $T$, which allows the choice of walk length to be made last.

## Putting the step together

Take $R=131072K$ and
$$
 T=2\big(24D^3\cdot18\cdot65536\cdot K\big)+1 .
$$
For $Rz<1$, the estimates imply $2w\le z$. The [arithmetic proof](CubicHP/AmplifyConstants.lean)
works over the rationals with all three bounds as explicit arguments.
The constant alphabet, number of port sequences, table sizes and number
of local random choices are fixed once $D,T$ are fixed. The number of
rows and variables after the step is bounded by an absolute constant
times $N$, hence by an absolute constant times $l$. The decoder reads
the ten-query variables from the clause assignment, decodes nearest
evaluations, then plurality predictions, then occurrence majorities.
All sets involving a single local test can be exhaustively listed at
constant cost as a function of $l$. Port permutations and inverses can
be tabulated by scanning all ports. [The polynomial-time proof](AMPLIFIER_MACHINES.md)
includes the exact enumeration order and running time bounds.

## Lean proof of step 3

[Derivative](CubicHP/Derivative.lean) bounds the average pairwise
disagreement of the translated reads. [Stable](CubicHP/Stable.lean)
selects one read with at most average disagreement, which must equal the
unique majority for a good table. Selection is only needed in the proof.
[MaskedProduct](CubicHP/MaskedProduct.lean) proves the $7\eta$ bound
without treating $ab$ as uniform. [BilinearCost](CubicHP/BilinearCost.lean)
applies the translation bound twice to the discrepancy. The exact
[point evaluation](CubicHP/PointEvaluation.lean) and [decoder](CubicHP/DecodePoint.lean)
proofs require no promise that the relation is nonempty.

[TenQuery](CubicHP/TenQuery.lean) bounds each failed check separately by
the joint rejection indicator on the same coins. [TenQuerySound](CubicHP/TenQuerySound.lean)
and [GameRate](CubicHP/GameRate.lean) bound the error for every assignment,
even on an unsatisfiable system. A deterministic scan of the given
label enumeration resolves ties. The same table is used at all occurrences
of a vertex. [GameTables](CubicHP/GameTables.lean) proves that the ten
actual reads implement the displayed tests. [TernaryGame](CubicHP/TernaryGame.lean)
shows that the final ternary tests count exactly the failures of the
existing clause compiler.

For $v$ vertices, $e>0$ constraints and $b$ possible labels, let
$s=2^{3b^2+b}$ be the number of random tapes per edge. The [compiled
system](CubicHP/GameCompiler.lean) has $es\cdot 2^{10}\cdot12$ rows and
$v2^b+e2^{b^2}+es\cdot2^{10}\cdot11$ variables. All tapes are included.
The compiler is deterministic. Lean proves exact counts and preservation
of satisfiability, and bounds the recovered failure fraction by
$1{,}228{,}800$ times the ternary failure fraction.

The construction draws on the gap amplification, alphabet reduction
and local linearity-testing ideas behind the manuscript's source theorem.
The variable-length split test and the estimates here are given explicitly
so their hypotheses and use of the decoded assignment can be checked
without appealing to an external approximation-hardness theorem.

## Small independent checks of the step

[check_amplification.py](check_amplification.py) uses a two-vertex graph
whose port names are destination vertices. A reverse step must therefore
use the old vertex as its port. Across 256 systems it compares the direct
split count with the product of the independent vote counts, and checks
the second moment and the failure indicator inequality. It also scans
all 65,536 candidate edge tables for a binary label alphabet, eliminates
tables already rejected too often by additivity, and tests the remaining
linear forms for multiplication, relation and projection consistency.
It recovers 32 valid label and relation combinations. This small domain
has no nonzero multiplicative or derivative noise under the 1/100 cutoff,
so a general stability argument remains essential.

[EmitGame](EmitGame.lean) and [check_game.py](check_game.py) compare the
actual addresses emitted by Lean with independent bit-mask calculations.
One ordered edge permits only the pair $(0,1)$ and a self-loop permits
nothing. All 32,768 rows and 327,680 addresses were checked, including
coinciding addresses, along with all 1,024 predicate inputs and all 16
vertex tables for the nearest-evaluation decoder.

[EmitWalk](EmitWalk.lean) and [check_walk.py](check_walk.py) test the
actual Lean walk implementation. They cover 256 pairs of tables with
explicit padding, 512 plurality decisions and 12,288 tests with 3,456
acceptances. One unused bit per table varies freely. Each port names
its destination, so its reverse port is the old vertex.

[EmitNormalize](EmitNormalize.lean) and [check_normalize.py](check_normalize.py)
use three rows, repeated addresses, an unused variable and a padding
vertex. They compare 48 directed ports in both orientations, 3,072
predicate values, 64 unconditional steps and all 512 assignments to
the original occurrence positions. The small cycle tests implementation
details. The expander bound itself uses [the general proof](EXPANDERS.md).

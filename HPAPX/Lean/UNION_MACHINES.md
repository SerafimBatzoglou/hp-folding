# From threshold graphs to one weighted graph and back

[**Pins.union_source**](CubicHP/StackUnionAnswers.lean) is the machine
theorem for the disjoint union in the [threshold argument](THRESHOLDS.md).
For every APX approximation witness the uniform forward program writes
one tripartite graph. With the same request and source input, the
reverse program turns **any** triangle mask on that graph into the
ordered list of candidate solutions. It can also answer individual
queries with a presence bit. Time is polynomial at each fixed request.
The programs require no information about the feasible prefix.

## Exact counts

Let $J$ be the number of tests and $s_i>0$ the number of edges per
type in the graph of test $i$. Write $r$ for the calibrated parameter
and $R=r^{100}$. The [copy program](CubicHP/StackUnionSizes.lean) uses

$$
b=2^{2r}+\sum_i s_i,\quad
c_i=1+\left\lfloor bR^{J-1-i}/s_i\right\rfloor,\quad
w_i=c_i s_i,\quad g=\sum_i w_i.
$$

The extra copy is present even at exact divisibility. This is the
rounding in [Threshold.copies](CubicHP/Weights.lean). Each $s_i$ comes
from [the corresponding graph table](CubicHP/StackUnionFamily.lean).
To sum any initial segment, tabulate its unary entries, concatenate
them and count the bits. [Counts.sum and Counts.offset](CubicHP/StackCounts.lean)
also handle a sum with no terms.

[The request program](CubicHP/StackPrograms.lean) computes $J$ and $r$.
At fixed request the first exponential is constant, and every variable
power is bounded by $R^J$. [Repeated multiplication](CubicHP/StackSeedLimit.lean)
therefore has a parameter-only bound. Input-dependent sums, products
and division use polynomial unary arithmetic. These estimates prove
the required time bound, with constants far too large for practical
full instances. They make no polynomial claim in the request length.

## Edge addresses and vertex labels

For test $i$, copy $a<c_i$ and local edge $e<s_i$, set

$$o_i=\sum_{j<i} w_j,\qquad E=o_i+s_i a+e.$$

[**Unions.address_eq**](CubicHP/StackUnionIndex.lean) identifies the
original [serial bijection](CubicHP/Copies.lean) with the product index
inside the dependent sum of blocks of widths $w_i$. The sum index has
value $o_i$ plus the local offset by Mathlib's **finSigmaFinEquiv_apply**.
To invert it, search for the unique $i$ satisfying $o_i\le E<o_i+w_i$.
For a successful test, $E-o_i$ is a legal offset in that block and
maps to $E$. Injectivity forces this to be the original block.
This [argument](CubicHP/StackSigmaIndex.lean) also covers empty blocks,
which cannot pass the test. Divide the local offset by $s_i$ to recover
the copy and edge.

For each edge row read the original AB, BC and AC endpoint pairs.
Replace each vertex name $v$ by
$\mathrm{pair}(\mathrm{pair}(i,a),v)$, using the natural pairing
function of Mathlib. To compute $\mathrm{pair}(x,y)$ use $y^2+x$
when $x<y$ and $x^2+x+y$ otherwise. The nesting depth is two, so the
unary labels remain polynomial in the input length. The
[union table proof](CubicHP/StackUnionTable.lean) uses **Bundle.ends_edge**
to check that each tagged pair is the original pair at edge $E$.
[**Pins.combined_fast**](CubicHP/StackUnionProgram.lean) specializes
the program to the generated graphs and the actual calibration.

## Projection and candidate order

For one copy enumerate its $s_i^3$ edge triples, apply the forward
address formula to each coordinate and read the resulting bit of the
global mask in AC, AB, BC order. [**Sizes.project**](CubicHP/StackUnionMask.lean)
implements [Bundle.restrict](CubicHP/UnionTriangle.lean) by the
membership equivalence in **Bundle.mem_restrict**. A triple spanning
two copies disappears. A nontriangle internal to one copy stays in
its restriction. For genuine packings, every triple lies in a unique
copy and the [losses add exactly](CubicHP/UnionPacking.lean).

Apply [the graph decoder](GRAPH_MACHINES.md) to every restriction.
[**Sizes.collect**](CubicHP/StackUnionCollect.lean) takes the copies
in increasing order within each test and the tests in increasing
order. To concatenate lists, [**Table.blocks**](CubicHP/StackBlockTable.lean)
adds their row counts and concatenates just the self-delimiting
records. This preserves order, duplicates and empty candidates.
It also gives a length test for indexed queries. The pigeonhole
argument in **Threshold.good_copy** guarantees that a sufficiently
good copy occurs somewhere in the list. Finding it is unnecessary.
The existing [source selector](CubicHP/StackBest.lean) checks feasibility
and objective values in the required order.

## The remaining implication

[**Coded.Programs**](CubicHP/StackCodedGraph.lean) states two program
obligations. Each input contains a request and an encoded graph. For
an approximation bound $B$ the levels and tower labels are fixed by
the request.

1. Emit the binary letters of **Graph.codedWord** using those labels.
2. Given also a binary candidate, return a single false bit on failure
   of **Direction.decode**. On success return true followed by the
   membership vector of **Graph.decodeWord** on that walk.

[**Table.optional**](CubicHP/StackOptionalTable.lean) treats rejection
and a successful empty mask separately. Rejection makes the candidate
list empty and retains the source seed. On success **Coded.agreement**
identifies the ordered output with **Stack.listFor**. Consequently
[**Pins.of_graph_programs**](CubicHP/StackUnionBridge.lean) proves that
the two programs for each $B$ imply **Machine.APXHard**. This implication
still has a premise. The [walk verifier](WALK_VERIFIER.md) now handles
validity and coordinates. The graph-to-word and geometric extraction
machine proofs are outstanding.

## Independent checks

[EmitWeighted](EmitWeighted.lean) emits complete graph and response
tapes for seven small fixtures, including no tests, unequal sizes and
exact ties. It uses a diagnostic candidate containing the test number
and the full local mask. [The checker](check_weighted.py) builds the
tagged edges by nested loops and routes selected triples to owners,
independently of the address inversion and local lookup. It matches
357 edge records, 396,284 global mask bits and 260 answer rows. The
tests discard 332 cross-copy triples and retain 144 internal nontriangles
across the malformed masks. All six deliberate corruptions are detected.

Full tapes use $r=0,1$ to exercise the definitions at small sizes.
The positive-radius machine proof and the large-parameter approximation
theorem have their own hypotheses. A separate check computes the
targets backwards for 108 arithmetic cases up to $r=4096$, including
189 exact divisions and totals of up to 12,993 bits. The
[earlier graph test](check_union.py) also enumerates all 42,875
possible triples of a 21-copy union. These fixtures check the maps
and encodings independently of the general time proofs.

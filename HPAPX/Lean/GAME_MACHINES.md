# Machines for long codes, port walks and the majority decoder

The step in [the amplification proof](AMPLIFICATION.md) consists
of normalization, a walk on the normalized graph and reduction of
its label alphabet by a long-code test. This note treats the
machine cost of the last two operations in both directions and of
the final majority vote back to the original assignment.

[Games.compile_machine](CubicHP/StackGameBits.lean) and
[Games.decode_machine](CubicHP/StackGameLabels.lean) are polynomial-time
machine theorems for encoded games with a fixed numbered alphabet,
arbitrary numbered finite vertex sets and nonempty numbered finite
edge sets. The forward machine emits the full ternary problem.
The reverse machine takes the game and any assignment to the
compiled variables and returns every recovered vertex label in order.

[Rounds.fixed_step and all_rounds](CubicHP/StackFixedRound.lean)
reduce the two machine proofs for the actual amplifier to one
hypothesis, **Rounds.Local Normalize.fixed**. In the [definition](CubicHP/StackRoundPorts.lean)
the input is any supplied original ternary system. At any computed
vertex and fixed port of its normalized graph, compute the next
vertex, the incoming port and the whole two-label relation. The
program must work uniformly over variable systems in polynomial
time. [The normalized port proof](AMPLIFIER_MACHINES.md) supplies this
hypothesis. The final reduction to a single
HP word and the extraction of source candidates from walks also
require further machine proofs.

## Fixed data and varying indices

The fixed alphabet, all its Boolean functions, walk lengths, ports
and random tapes have sizes independent of the instance. They can
be extremely large. The vertices, edges and positions of tests
vary with the input. The program must be uniform in all of those
varying data.

[Selects](CubicHP/StackFinite.lean) says that a computed value $a$
can select the output of any fixed family of programs indexed by
its possible values. Given a computed unary index into a fixed
numbering of size $s$, successively test equality with $0,\ldots,s-1$.
After the first $i$ comparisons the correct branch is returned for
indices less than $i$, with the empty word as temporary default.
This proves selection at $s$. Two selections can be paired by
nesting them. A fixed function of a selection is another selection
by relabeling the branches. A finite table is obtained by starting
with the constant default and updating one entry at a time, pairing
the accumulated table with the new entry. The induction is on a
fixed finite set. Consequently we can apply even a complicated
fixed function of all its entries without a separate runtime bound
for evaluating that function on a variable-size domain.

[StackMixedRadix](CubicHP/StackMixedRadix.lean) handles a different
operation. An index for a pair $(i,j)$ with second range of size
$m$ has value $j+mi$. Unary division and remainder recover both
components when $m$ varies. A valid index implies $m>0$. For a fixed
numbered suffix the second component is also a selection.

## Ten queries and their ternary conversion

The [game encoding](CubicHP/StackGameBits.lean) is a pair of the
unary vertex count and a table of edges in the supplied order. Each
record gives the two unary endpoint numbers and the unary index of
the relation in the fixed numbering of words on pairs of labels.
The table supplies the edge count. The format refers only to these
numbers and can represent loops, repeated edges, and empty relations.

Let $B$ be the alphabet, $b=|B|$, $n$ the vertex count and $m$ the
edge count. There are $n2^b$ vertex cells followed by $m2^{b^2}$
edge cells. The index of a vertex cell is its word number plus
$2^b$ times its vertex number. The edge cell uses the analogous
formula with stride $2^{b^2}$ and offset $n2^b$.
[StackGameIndex](CubicHP/StackGameIndex.lean) proves these formulas
for the original numberings. Split the test number into an edge
number and a seed $(a,b',c,p)$. For relation $R$ the eight edge
words in order are
$$a,\ b',\ a+b',\ c,\ c+ab',\ c+R,\ c+p\circ\pi_1,\ c+p\circ\pi_2.$$
The last two queries use $p$ at the source and destination. The
sixth query uses the retrieved relation. All operations on the seed
and relation are fixed. [StackGameCells](CubicHP/StackGameCells.lean)
proves all ten addresses and the original Boolean judge.

The [clause conversion](CubicHP/Predicates.lean) works for $d$-ary
Boolean tests. Given a numbered output row, divide out the $2+d$
positions of a clause chain, then the $2^d$ input patterns. This
recovers the source test $i$, pattern $w$ and position. If the
source variable count is $m_0$, the auxiliary variable at chain
position $s$ is
$$m_0+s+(d+1)(\operatorname{index}(w)+2^di).$$
The first unit clause requires state zero of the chain to be true.
The other unit clause repeats this requirement on an accepted
pattern and forces the last state false on a forbidden pattern.
The transition at $k$ uses the current state, the queried source
variable and the next state, with satisfying bits $0,1-w_k,1$.
A unit clause repeats its literal three times.
[StackLiterals](CubicHP/StackLiterals.lean) and
[StackTestIndex](CubicHP/StackTestIndex.lean) check the exact order,
addresses and signs. For each of the eight assignments a ternary
predicate is true iff at least one bit equals its corresponding
sign. [StackTernary](CubicHP/StackTernary.lean) tabulates the result
for $d=10$ using the computed counts. It projects an arbitrary
assignment by taking its first $m_0$ bits.

For each vertex read all its $2^b$ bits from that prefix. Applying
the original nearest-evaluation decoder to this fixed table also
preserves its specified tie rule. [StackGameBack](CubicHP/StackGameBack.lean)
and [StackGameLabels](CubicHP/StackGameLabels.lean) tabulate the
result in vertex order. No test-consistency promise is used.

## Walks and recovery

Assume the local lookup described above. The [port walk](CubicHP/StackWalkPorts.lean)
follows any fixed list of ports. For the empty list it returns the
initial vertex and an empty list. Otherwise use the next vertex
for the first port, run the remaining list there, then **append**
the incoming port of the first move to the returned list. This
gives the incoming ports in reverse travel order, exactly as needed
for a return journey.

For a fixed walk parameter $d$ the trial index splits into a vertex,
a tape of $2d+1$ ports and a length index $k$. Its destination is
the endpoint after $k+1$ moves. For each split $(i,j)$ with
$0\le i,j\le d$ and $i+j=k$, read the relation after the first $i$
moves. The left prediction uses the initial $i$ ports. The right
prediction uses the incoming ports from the $j$ moves following
the tested edge. The test takes the conjunction over precisely these
splits. [StackWalkGame](CubicHP/StackWalkGame.lean) obtains the
whole relation on prediction tables by fixed finite selection.
[StackWalkCompile](CubicHP/StackWalkCompile.lean) feeds this indexed
game directly to the preceding ternary conversion.

To recover a label at a vertex, [StackWalkBack](CubicHP/StackWalkBack.lean)
uses the long-code decoder to obtain the prediction table at each
requested endpoint. For each length $i=0,\ldots,d$, average the
indicator of a label over all length-$i$ tapes, using the returned
incoming ports to read the prediction. Average these $d+1$ results
with equal weight. This respects the two separate averages even
though the number of tapes depends on length.
[StackWalkVote](CubicHP/StackWalkVote.lean) uses fixed finite
selection to compute the original rational averages and the original
winner with its exact tie rule.

## Vote over occurrences

[StackConcat](CubicHP/StackConcat.lean) concatenates records by
successively appending the indexed record. Every intermediate
string has length bounded by the whole encoded record stream.
[StackTally](CubicHP/StackTally.lean) counts a varying finite set
by enumerating the supplied numbering and appending one bit on a
hit and no bits on a miss. The length equals the sum of indicators,
which is the cardinality of the filtered set.

For each original variable $v$, enumerate the three positions in
every original row, without the padded rows. Count the positions
whose address is $v$ and the subset of those whose recovered bit is
zero. If the counts are $m_v,z_v$, output one precisely when
$2z_v\le m_v$. Ties and unused variables return one. Distinct
positions remain distinct when the row has repeated addresses.
[StackPositions](CubicHP/StackPositions.lean) and
[StackMajority](CubicHP/StackMajority.lean) prove this equals the
original occurrence decoder on every input. This gives the final
reverse assignment using only the local lookup, the [padded size](ROUND_MACHINES.md)
and the compiled assignment. The [iteration theorem](ROUND_MACHINES.md)
then applies to every round.

## Independent checks

[EmitGameRows](EmitGameRows.lean) uses two vertices, an asymmetric
relation and a loop. The compiled system has 402,653,184 rows.
[check_gamerows.py](check_gamerows.py) independently reconstructs
the input format and samples all twelve chain positions for all
1,024 ten-bit patterns at varying seeds, plus boundary cases on
both edges. The 12,624 row comparisons cover 37,872 addresses and
100,992 truth bits. All 256 possible vertex segments were decoded
with the remaining assignment set first to zero and then to one.
The checker reproduced all 512 encoded label tables by Hamming
distance. This samples the actual compiled system without allocating
its full unary encoding. Separate tests cover [all ten queries](check_game.py),
[the port walk](check_walk.py) and [occurrence rounding](check_normalize.py).
These are finite cross-checks. The resource claims use Lean proofs.

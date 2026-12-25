# Solution transfer on binary strings

[Binary.mathematical](TriAPX/BinaryTransfer.lean) starts from the
[definition of an APX machine task](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/CubicHP/MachineTask.lean).
Its only source data are the task and an approximation algorithm in
this definition. It proves the approximation implication and supplies
machines for the ratio and inverse ratio. [Binary.Maps.Effective](TriAPX/BinaryMaps.lean)
also requires uniform machines for the two string transformations and
polynomial time for each fixed ratio. [Binary.targetFast](TriAPX/TargetTime.lean) supplies both bounds for the instance map. [Binary.solutionFast](TriAPX/Hardness.lean) supplies them for the reverse map.

## Starting data and thresholds

An instance is a valid finite binary string. Feasibility, the objective
on feasible pairs and a feasible seed are computed by polynomial-time
single-tape machines. Feasible solutions have polynomial length. The
objective is a natural number. The seed has factor $A\ge 1$ for every
instance. All comparisons are with every feasible solution, in the
appropriate direction. This avoids dividing by an optimum that may be zero.

Given a rational request $x>1$, put $v=\lfloor A/(x-1)\rfloor+1$,
$u=v+1$ and $J=Av+1$. For $0\le i<J$ ask for a feasible solution of
value $b$ satisfying
$$
u^i a\le v^i b\quad\text{for maximization},\qquad
u^i b\le v^i a\quad\text{for minimization},
$$
where $a$ is the value of the seed. This uses one more test than the
sufficient bound in [the elementary comparison](SOURCE.md) for factor
$u/v$. It matches the verified [threshold circuit machines](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/THRESHOLD_MACHINES.md)
and their candidate format.

The seed passes test zero, and passing implies passing all earlier
tests. Let $j$ be the last attainable index. Failure at $j+1$ proves
the requisite bound on all competitors. If $j+1=J$, the same weak bound
follows from $A v^J\le u^J$ and the seed guarantee. Canceling powers of
positive integers gives factor $u/v$ for every witness at $j$. This
argument also applies when the seed or the optimum is zero.

## From the word to the witnesses

[CircuitBatch](TriAPX/CircuitBatch.lean) uses the [direct amplifier](AMPLIFIER.md)
on each circuit. There are no hypotheses about the existence of
suitable clauses, expanders or inverse maps. Apply [weighted recovery](WEIGHTS.md)
to the actual batch. Every test through $j$ has a perfect extension.
At each such level some copy decodes to few enough errors for exact
circuit recovery. Projecting the assignment to the circuit inputs and
reading the binary witness yields a passing solution.

The decoder enumerates every level and copy. It starts from the seed and
keeps a best feasible candidate. Its correctness uses the existence of
$j$ only in the proof. In particular it does not try to determine the
last attainable threshold. [MachineTransfer](TriAPX/MachineTransfer.lean)
obtains the circuits from the verifier and objective machines.

## One invertible ratio map

Use the companion's [piecewise linear interpolation](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/RATIOS.md)
with new constants $q=4L C(1)+2$ and $\Delta=0$, where
$L=164dg$ and $C(t)$ is the upper rate at the maximum tag for $t$ tests.
Let $r=\mathrm{parameter}(q,0,t)$. We have $r\ge t$ and $r\ge 4096$.
The tag is affine in $t$, so $C(t)\le r C(1)$. Thus
$$
4L C(t)t+2\le q r^2\le 8q\,10^{50}r^{28}< r^{100}.
$$
The release rate is at most the upper rate, so the radix is also below
$r^{100}$. The companion calibration bound gives
$8q\,10^{50}r^{28}(r^{100})^t<2^r$.
Consequently [RatioBudget](TriAPX/RatioBudget.lean) fits the full
triangular denominator $4L C(t)t\,\mathrm{radix}^t+1$ under $2^r$.

At $t=J$ the ratio map gives target factor at most $1+2^{-r}$ whenever
$v>1$. This suffices by the bound just proved, and $1+1/v\le x$.
For $v=1$, the seed already suffices and the decoder never worsens it.
[MachineRatio](TriAPX/MachineRatio.lean) verifies these implications,
including uniform computability of the order isomorphism and its inverse.
The constants are impractically large. No polynomial bound in the
requested precision is asserted.

## Binary instances and unrestricted solutions

A word uses bit one for H and zero for P. For a step the first two bits
00, 01 or 10 select horizontal, vertical or diagonal, and the final bit
selects positive or negative. Thus every solution has $3\max(0,n-1)$
bits for a word of length $n$. The decoder checks length, all triples,
injectivity and steps. Empty and singleton words use no steps.
[MoveBits](TriAPX/MoveBits.lean), [TranslateMoves](TriAPX/TranslateMoves.lean),
[DecodeMoves](TriAPX/DecodeMoves.lean) and [BinaryInstance](TriAPX/BinaryInstance.lean)
adapt the corresponding companion proofs. The diagonal is $(1,1)$ or
$(-1,-1)$. For every original fold the decoded positions are translated
by one common vector, hence the entire set of contact pairs is unchanged.
The binary comparison against every feasible witness is therefore
equivalent to the comparison against the unrestricted optimum.
On malformed strings the solution map returns the seed.

The time proof below follows the two maps through to their binary outputs.

## The weighted word machine

[ThresholdTime](TriAPX/ThresholdTime.lean) computes the number of levels
and provides random access to the seven-row expansion of each amplified
threshold. Only the requested approximation factor is fixed in each
polynomial bound. The algorithm itself accepts that factor as input.

[VariablePower](TriAPX/VariablePower.lean) and
[VariableProduct](TriAPX/VariableProduct.lean) bound the unary counters
for repeated multiplication. If there are at most d levels for this
request, each partial product is at most (1 + sum of all factors)^d.
This works even when some factor is zero. Thus
[BatchTime](TriAPX/BatchTime.lean) can use the actual number of levels t
to compute the copy count of level i as the radix to the power t−1−i
times the product of clause counts at all other levels.

[CopyTime](TriAPX/CopyTime.lean) and [CopyAddress](TriAPX/CopyAddress.lean)
rank a triple of level, copy and local index by counting earlier triples.
To invert this computation, sum each coordinate over the unique matching
triple. [PackedTime](TriAPX/PackedTime.lean) writes the combined formula,
preserving the sign and translating each variable to its own copy.

The palette must be available before writing the first disk. To break
this dependency, [DemandTime](TriAPX/DemandTime.lean) first works in the
host without the level coloring. For each clause and each of its 242 roles
it computes the address in the disk order. Search these incidences for a
user of the queried disk. Every disk has a user and all users have the
same level by independence of the copies. [ColorTime](TriAPX/ColorTime.lean)
proves that the rank used in the mathematical coloring counts exactly the
earlier disks of that level. Taking its residue gives the prescribed color.

[BatchDrawing](TriAPX/BatchDrawing.lean) therefore provides all inputs of
the [word program](WORDTIME.md). [TargetTime](TriAPX/TargetTime.lean)
identifies its binary output with the target map of the reduction,
obtains a uniform machine and specializes it at any fixed ratio.
Binary.of_solution_time reduces APX-hardness to the reverse program.

## Running the solution map

[TripleRead](TriAPX/TripleRead.lean) proves by induction on the required
number of moves that parsing to a specified list is equivalent to exact
length and equality at each three-bit block. For arbitrary input compute
a default zero step for a bad block, but separately require acceptance
of every block. [LocationTime](TriAPX/LocationTime.lean) and
[ParseTime](TriAPX/ParseTime.lean) give signed coordinate access by
summing each prefix. All these programs can run on rejected strings.

[WalkTest](TriAPX/WalkTest.lean) proves that length, block validity,
injectivity and unit steps together are equivalent to successful decoding.
Every accepted output has exactly the prefix-sum coordinates.
[WalkTime](TriAPX/WalkTime.lean) checks these conditions by ranging over
positions and pairs. Conditional composition runs a branch only on its own
domain. This matters because the geometric readout requires a genuine fold.

Binary.DecoderTime specifies the geometric part of that program. Given a drawing
and random access to the positions in any fold of its word, produce each
Boolean variable of the specified decoder on request. There is no score
promise. Here is how that suffices.

* [CopyReading](TriAPX/CopyReading.lean) sends a local query through the
  variable address of its level and copy. The old variables occupy the
  initial segment of the seven-row packet formula. Read just those values,
  convert Booleans to bits and write a full input state for the reverse machine.
* [AnswerTime](TriAPX/AnswerTime.lean) proves that the companion machine
  on this input gives exactly the answer used by the triangular reduction.
  The identification holds for every assignment.
* [SelectionTime](TriAPX/SelectionTime.lean) tabulates each level in copy
  order, flattens the tables in level order and proves the resulting count
  and indexed access, including out-of-range lookups. Thus
  [ReadTime](TriAPX/ReadTime.lean) can run the verified incumbent comparison
  algorithm on precisely the list used by the mathematical transfer.
* [ReturnTime](TriAPX/ReturnTime.lean) generates the target to determine
  the required length, runs the walk test and returns the seed on failure.
  On success it supplies the coordinates to the geometric decoder and uses
  the recovered assignment as above. Binary.of_decoder packages this
  implication for all APX machine tasks.

## The geometric reader

[RootTime](TriAPX/RootTime.lean) starts at index i. If there is an H
two steps earlier, move there. Otherwise stay. The root is unchanged,
and after n steps either the root has been reached or the current index
plus n is at most i. The unary state is always at most i. Running i+1
steps therefore implements the specified recursive function on every
query, even at a P. [BlockTime](TriAPX/BlockTime.lean) counts each block
by testing the H positions against this root.

[EdgeTime](TriAPX/EdgeTime.lean) numbers all pairs of indices.
[ContactTime](TriAPX/ContactTime.lean) checks the letters, separation
and adjacency, counts the contacts and computes the doubled deficit.
For a candidate, the roots must be distinct markers with equal sizes.
[ScanQuery](TriAPX/ScanQuery.lean) keeps a candidate exactly if every
competitor sharing either root has at least its rank. The search is
repeated inside the appropriate guard intervals or at the two designated
marker roots. [PickTime](TriAPX/PickTime.lean) finds the unique least
rank there. The proof uses the same ordering as the soundness argument.

[SpliceTime](TriAPX/SpliceTime.lean) finds the two intervals determined
by an overlapping pair of contacts. Comparing the second endpoints
determines the traversal direction. [RimTime](TriAPX/RimTime.lean)
supports signed cyclic times. Before taking a remainder modulo a positive
length L, add L times the negative part of the time. This gives a
nonnegative dividend and preserves the residue. For each coordinate
[CenterTime](TriAPX/CenterTime.lean) finds the earliest vertex attaining
its minimum. These minima need not occur at the same vertex. Adding
the radius to both gives the exact center used in the proof.

[GateQuery](TriAPX/GateQuery.lean) tests the four local pairs.
[ReferenceTime](TriAPX/ReferenceTime.lean) uses the third frame and the
returning patch endpoint, which are the only roof data needed by the
readout. [AxesTime](TriAPX/AxesTime.lean) computes all four sampled
positions, quantizes the differences and transforms the gate center
to the prescribed chart. [VariableRead](TriAPX/VariableRead.lean) proves
the resulting strict comparison gives the specified bit. If the deficit
is too large or a gate pair is missing, the bit is false.

[VariableColumn](TriAPX/VariableColumn.lean) routes unused variables
to the designated first literal, preserving the full assignment.
[ReadBridge](TriAPX/ReadBridge.lean) uses the static guard intervals and gate
marker addresses to implement this full decoder.

## From the drawing to the two address programs

**Guard intervals.** Each of A, B and the patch has one early and one
late interval. [BoundaryTime](TriAPX/BoundaryTime.lean) computes the
origin by adding the spelling's initial padding to the span of the two
ordinary frames. The six patch rows have known start and finish times.
Adding the origin to each endpoint yields exactly the intervals of the
last frame and patch, including their marker extents. The same dimensions
give the guard count, tolerance, roof radius and gate radius.

**Gate markers.** For a particular gate, use the local [eight-visit
order](TriAPX/EightOrder.lean) and the word generator's insertion data.
At a triple with local position a and label b, the local position in
a reversed insertion of span s is $s-(a+4b+6)$. The original position
a applies in the forward direction. Add the insertion start, the
host padding and three positions to reach the central H block's first H.
[InsertQuery](TriAPX/InsertQuery.lean) proves that existential search
over this insertion alone recognizes precisely its eight markers.

[VisitRank](TriAPX/VisitRank.lean) numbers the eight visits by increasing
host position. For a forward insertion visit i has rank i. For a reversed
insertion it has rank 7−i. Strict ordering and coverage give a bijection
between the smaller ranks and the earlier marker addresses.
[EndpointTime](TriAPX/EndpointTime.lean) therefore finds any prescribed
endpoint by testing membership and counting earlier markers. This uses
the same orientation bit that selects the early and late visits.
[GateAddress](TriAPX/GateAddress.lean) instantiates the computation with
the actual catalog occurrence, including its global shift.

## Conclusion

[Hardness](TriAPX/Hardness.lean) combines the machines with the mathematical
comparison. In Binary.unrestricted the source solution is feasible even on
invalid tapes. For **every** unrestricted fold f of the target word and every
requested rational factor r greater than one, the hypothesis
$\mathrm{OPT}\le g(r)\,S(f)$ implies the comparison at r against **each**
feasible source solution. The direction of the inequality depends on whether
the source maximizes or minimizes. All uniform machines and both fixed-factor
polynomial bounds refer to those same maps. This proves Binary.apxHard.
Together with [Decision.fixedGap](NP.md) it yields TriAPX.hardness.

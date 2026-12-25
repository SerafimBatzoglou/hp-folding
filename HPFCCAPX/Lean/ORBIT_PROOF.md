# Iterating a polynomial-time machine on graph tables

[GraphTape.machine](FccHP/GraphTapeMachine.lean) reduces the time proof
for the full proximity amplification to a single-round algorithm. For a
fixed positive scale t, it suffices to give one total polynomial-time
binary machine that maps each encoded system B to the encoding of B.step t
when 0 < N ≤ B.tests. The conclusion computes the encoding of
B.amplified t from the binary system alone. The [graph row proof](GRAPH_ROW_PROOF.md) reduces that step to two arrays.
[Issue.step and Limit.total](AMPLIFICATION_PROOF.md) now provide the step
and a total raw amplifier with explicit control of malformed inputs.

## A controller for unequal intermediate strings

[Orbit.Plan](FccHP/OrbitPlan.lean) describes the actual binary payload
at each iteration i. Its start machine produces a control bit followed
by the first payload. Its single round machine takes the current payload
and produces the next one with its control bit. A true bit means continue.
The point (x,i) in the type of the round machine specifies the input and
correct output for the proof. Only the current payload is on the tape.
The programs receive no unencoded parameters.

[The controller](FccHP/OrbitDevice.lean) erases the control bit, moves
right, and either stops on the payload or starts the round machine there.
On halting it preserves the current cell and returns to the control
state. A round can move its output head arbitrarily and change the
length. The TM0 output specification guarantees a clean tape with the
head on the first output bit. This restores the invariant, including
for the last round.

Suppose the original size is L. Let C(L) bound the round count, S(L)
the bit length of each round input, and P the time polynomial for one
round. [Orbit.run](FccHP/OrbitRun.lean) and Plan.machine prove the time
bound, excluding the initial preparation and its single switch,

    C(L) · (P(S(L)) + 3) + 2.

The bound always refers to the original input size, including when the
initial machine outputs a very short string. The proof permits zero
rounds. It does not iterate a polynomial bound on output size.

[Orbit.Process.iterate](FccHP/OrbitRepeat.lean) handles a common special
case. Pair the unary number of remaining rounds with the payload. Keep
the count while processing the payload using [Keep.right](KEEP_PROOF.md),
decrement it, prepend the next control bit and finally remove the
counter. No knowledge of the number of rounds is needed by the payload
algorithm.

## The actual binary graph

[GraphTape.round](FccHP/GraphTapeFields.lean) proves the exact reading
law including an arbitrary suffix. The three unary dimensions are N,
the number of variables v and the number of tests m. These are followed
by the two endpoint arrays, the predicate table, the N designated
addresses and the reading table. Each index uses at most v bits.
Endpoints may repeat. Each predicate uses all 256 bits and each reading
uses all 16 bits. The finite symbol numbering is the one used by
[Materialize](FccHP/MaterializeTable.lean).

For s = v + m and N ≤ m, [GraphTape.length](FccHP/GraphTapeLength.lean)
bounds the entire bit length by 3s² + 275s + 3. The header alone has at
least s bits. If the initial length, including the clock, is L, every
intermediate system has size at most

    M = (2L)^(Iterate.exponent t) · L.

This follows by applying the established overhead per round, bounding
the round count by the final count, then using the ceiling-logarithm
growth inequality. [Seed.fits](FccHP/GraphTapeBound.lean) gives the
uniform bit bound 3M² + 275M + 3. This is polynomial for a fixed scale.
[GraphTape.stored](FccHP/GraphTapeAmplify.lean) checks that the payloads
agree with the previously verified materialization after every round.

## Computing the count

[Halve.start](FccHP/HalveHeader.lean) extracts the third unary field
from the binary input. On a test count m, start with residual m and
counter 0. Replace residual r by ⌈r/2⌉ and increment the counter while
r > 1. [Halve.rank](FccHP/HalveCount.lean) proves that i plus the ceiling
binary logarithm of the residual equals the original ceiling logarithm
throughout the run. The residual is at most m. The count is at most m.
[Halve.machine](FccHP/HalveMachine.lean) implements these operations by
the general controller. In particular m = 1 requires no halving. The
resulting counter is paired with the unchanged graph, giving the precise
input of the repeated graph algorithm.

## Checks

Run `python3 -B orbit_check.py`. [OrbitCheck.lean](OrbitCheck.lean)
exports the control table, prepared headers and all successive halving
frames for test counts from 0 through 130. Python checks them against
bit lengths and direct division by powers of two. The separate sparse
tape interpreter supplies scripted rewrites of growing and shrinking
payloads and verifies the complete tape, time and halt position. The
tests covered 131 headers, 785 halving rounds and 137 controller runs
with 77,536 steps. They do not simulate a graph step.

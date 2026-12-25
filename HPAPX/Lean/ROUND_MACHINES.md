# Polynomial time for iteration and reverse decoding

[The mathematical amplifier](AMPLIFICATION.md) has a fixed one-round
transformation on nonempty ternary Boolean systems. It sends $P$ to
$F(P)$ and has a total assignment map from $F(P)$ back to $P$. There
are two distinct machine results here.

* [Rounds.full_shape and source_shape](CubicHP/StackAllSizes.lean)
  compute the exact dimensions after all rounds of the **actual**
  amplifier. This uses only the input dimensions. In particular the
  result applies to every original source threshold, with uniformity
  in the request and polynomial time at each fixed request.
* [Rounds.iterate](CubicHP/StackRoundDecode.lean) proves that
  polynomial-time machines for a single round in both directions
  suffice for all rounds. It applies the original amplifier and
  decodes an arbitrary full assignment. [Pins.fixed_programs](CubicHP/StackAmplified.lean)
  composes this result with the [threshold machines](THRESHOLD_MACHINES.md).
  The one-round hypothesis **Rounds.Machines Normalize.amplifier.step**
  is reduced [here](GAME_MACHINES.md) to normalized port lookup and
  [discharged for the actual amplifier](AMPLIFIER_MACHINES.md). The
  definition [Machines](CubicHP/StackRoundMachines.lean) requires
  ordinary polynomial-time finite-support machines on the specified
  binary encodings. Knowing the dimensions does not give the predicates,
  addresses or decoded bits.

## Count the rounds and compute padding

For $r>0$ rows use $t=\lceil\log_2 r\rceil$. The binary encoding
of $r-1$ has exactly $t$ bits since its length is at most $i$ iff
$r-1<2^i$. [StackCeiling](CubicHP/StackCeiling.lean) proves this by
induction on the positive binary representation and a separate zero
case. One row gives no rounds.

The normalization stage pads $r$ rows to the smallest covering power
of a fixed radix $D>1$. For a positive index $j$ the condition
$$0<\left\lfloor(r-1)/D^{j-1}\right\rfloor$$
is equivalent to $j\le\lceil\log_D r\rceil$. Search up to $r$ for
the greatest such index, returning zero if none exists. This suffices
since $r\le2^r\le D^r$. The [radix program](CubicHP/StackRadix.lean)
computes the quotient by repeated floor division. Every intermediate
quotient is at most $r-1$, even at indices far above the desired
logarithm. Only after finding the exponent does the program construct
the covering power. It is at most $Dr$.

For the fixed one-round construction, the numbers of tests and
variables are that covering power multiplied by the two respective
constants [System.rowFactor and System.varFactor](CubicHP/WalkCompiler.lean).
They depend only on the fixed ports, alphabet and walk parameter.
[StackNormalSize](CubicHP/StackNormalSize.lean) uses these identities
to obtain a program for the next pair of counts. The constants are
extremely large. Their independence from the input is what permits
the polynomial bound. The exact pair of counts can therefore be
iterated, starting with the original counts and using the space
bound below. This gives **full_shape**.

## Bound every intermediate representation

Write $v$ for the input variable count, $C$ for the fixed one-round
growth bound and $P_i$ for the system after $i$ rounds. Since every
output has a positive row count and at most $C$ times the preceding
row count, $C$ is positive. For $0\le i\le t$,
$$C^i\le C^t\le 2^{Ct}=(2^t)^C\le (2r)^C.$$
Thus the row count and variable count of every $P_i$ are at most
$M=v+(2r)^C r$. The separate $v$ handles the initial system with
arbitrarily many unused variables. The [prefix bounds](CubicHP/StackRoundSize.lean)
follow from [Amplifier.count and bound](CubicHP/AmplifyRun.lean).
Both $r$ and $v$ are given in unary in the encoding. Their polynomial
combination $M$ is again a polynomial-time unary count.

A pair with first string of length $a$ and second of length $b$
uses $2a+1+b$ bits. Each ternary test uses three unary addresses,
three separators and eight truth bits, at most $6M+11$ bits in all.
The [record bound](CubicHP/StackProblemSize.lean) gives at most
$$2M+1+(2M+1+M(2(6M+11)+1))$$
bits per serialized system, including the two counts. An assignment
uses at most $M$ bits. These bounds govern every visited state of
both loops. They avoid composing a runtime polynomial with itself
a growing number of times.

## Implement the two loops

For a requested prefix $i\le t$, the forward loop starts at the
encoded $P$ and applies the supplied one-round machine $i$ times.
[The bounded fold](CubicHP/StackFold.lean) uses the preceding space
estimate and the single polynomial bound for one call.

For decoding start with an arbitrary assignment $y_t$ to $P_t$.
At each index $i=t-1,\ldots,0$ recompute $P_i$ from $P$ with the
prefix loop. Pair its encoding with the current assignment $y_{i+1}$
and apply the supplied one-round reverse machine. The result is
$y_i$. There are $t$ reverse calls and $t(t-1)/2$ forward calls.
This approach stores only the current assignment between reverse
steps. Both loops have a fixed polynomial bound on all their
intermediate encodings.

[The assignment trace lemma](CubicHP/StackRoundTrace.lean) proves by
induction that these equations give exactly the original composed
decoder. It extends the shorter trace by setting the last assignment
to the given final assignment. Each index has its own assignment
type. The trace is a witness in the correctness proof. The program
receives no trace. [Fast.reverseFold](CubicHP/StackReverseFold.lean)
uses the difference between the loop bound and the elapsed count.
It sends the previous index to the step machine only when that
difference is positive. At zero it keeps the current assignment,
so no call needs an invalid index. With one row this returns the
input assignment unchanged. No part of the algorithm tests
satisfiability or promises a bound on the number of failed rows.

Finally [StackAmplified](CubicHP/StackAmplified.lean) invokes the
iteration theorem on each actual source threshold. For the reverse
machine it projects the result to the original input and recovers
the candidate using the first enabled length, exactly as in
[Amplify.candidate](CubicHP/CircuitSource.lean).

## Independent checks

[EmitRounds](EmitRounds.lean) constructs a small amplifier whose
round doubles the row count and changes the number of variables to
one plus the old row count modulo six. An assignment guess is
checked and repaired if necessary. This test fixture uses exhaustive
search as a fallback. It tests composition and has no role in
the runtime result. [check_rounds.py](check_rounds.py) reconstructs
the schedule independently, counts serialized bits directly from
the addresses and reverses the maps on every final assignment for
starting row counts 1 through 24. It compares 113 systems and 264
assignments, including 69 changes of variable count and 128 repairs.
The separate radix test compares 2,064 input pairs with repeated
multiplication, including zero, one, exact powers and their neighbors.

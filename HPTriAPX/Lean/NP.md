# Fixed-gap hardness from every NP language

**Proved in Lean.** [Decision.fixedGap](TriAPX/FixedGap.lean) proves
Decision.FixedGapHard. There is a single integer $K>1$ such that for
every NP language the reduction computes one HP word in polynomial time,
using one bit per letter. Its H letters are isolated and its ends are
polar. With $h$ H letters and $r$ alternating blocks, its positive
ceiling $U$ satisfies $2U+r=4h$.

* On a YES input a fold attains $U$.
* On a NO input every unrestricted fold has score at most $(1-1/K)U$.

[Check.binaryGap](Sanity.lean) separately restates the theorem with
the explicit existential and universal fold quantifiers, using
attainment of the maximum and the bound on every individual score.
The gap is absolute. Its size is a consequence of the construction,
with no claim of a useful numerical hardness factor.

## Formula source

[Decision.sortedHard](TriAPX/SortedHardness.lean) proves the following.
For every language in the pinned single-tape definition of NP and every
input encoding in that definition, there is a polynomial-time map to
a nonempty list of sorted signed clauses. Each clause uses three distinct
variables. The occurrence bound $d$ and gap denominator $g$ are absolute.
On YES inputs all clauses can be satisfied. On NO inputs every assignment
fails at least a $1/g$ fraction. The terms include the actual polynomial-time
machine witness through the final list, with no circuit, PCP or verifier
construction supplied by the caller.

## From an NP verifier to a scored instance

Write $s$ for the input tape. The definition of NP gives a polynomial
$p$, a polynomial-time verifier and acceptance by some witness of length
at most $p(|s|)$. The original objects need not be uniquely encoded.
[VerifierBits](TriAPX/VerifierBits.lean) defines a Boolean predicate on
the tape by the finite simulation of the verifier at its stated time
bound. The circuit observation theorem identifies its value with the
original verifier for every input and witness. It therefore depends only
on the bits. The same original machine computes this predicate on the
promised encoded inputs.

[VerifierTask](TriAPX/VerifierTask.lean) defines a maximization task.
Every string of length at most $p(|s|)+1$ is feasible. A nonempty
candidate scores two exactly when the verifier accepts its tail.
Every other candidate scores one. The empty candidate is always a
factor-two seed and cannot score two. Either first bit is allowed, so
a genuine empty witness can be presented as a one-bit candidate.

The length comparison, feasibility and score evaluation are implemented
with verified stack programs and compiled to polynomial-time single-tape
machines. On a valid source tape a preimage is chosen in the proof of
the verifier call. The program just pairs the actual tape with the tail.
It never has to search for the preimage. The polynomial record is marked
noncomputable in Lean because it uses the abstract polynomial semiring.
The computation claims are proved by machine constructions.

## One test and a fixed precision

Use the [threshold construction](TRANSFER.md) with request $2$ and
coarse factor $2$. Consider only index one. For any positive denominator
$v$ its inequality reads
$$
v+1 \le v b,
$$
where $b$ is the score of the candidate. This holds precisely at score
two. [VerifierTest](TriAPX/VerifierTest.lean) proves the equivalence,
including the length bound and the empty-witness case. The flags and
payload of the threshold circuit represent every feasible candidate and
always decode to some string. [VerifierCircuit](TriAPX/VerifierCircuit.lean)
therefore proves that satisfiability of the compiled system is equivalent
to membership in the original language.

[VerifierTime](TriAPX/VerifierTime.lean) fixes the ratio and test number
in the uniform machine programs. Consequently generation of the ternary
system, its amplification and its bounded occurrence transformation
all take polynomial time in $|s|$.

## The actual sorted formula tape

[FormulaTape](TriAPX/FormulaTape.lean) uses a unary variable count and
a length-delimited table of clauses. Each literal is a unary address
paired with a sign bit. The verified table primitives construct the full
list from a length and an indexed row program.
[PacketTime](TriAPX/PacketTime.lean) divides the output row index by
seven, fetches the parent clause and selects the row by the remainder.
The proxy and padding addresses use addition and multiplication of unary
counts. These programs give polynomial time through the [seven-row
conversion](AMPLIFIER.md). The same argument applies uniformly to
the APX threshold family.

## From formulas to binary words

[Decision.source](TriAPX/DecisionBridge.lean) gives a fixed $K>1$ and,
for every NP language, a polynomial-time formula map. Composing it
mathematically with the one-level word gives the two promised cases
$\mathrm{OPT}=U$ and $K\,\mathrm{OPT}\le (K-1)U$. The word has isolated
H letters, positive ceiling and exactly $2U+r=4h$, eliminating the
possible floor in integer division. All these assertions are simultaneous
for that same map.

[Program.decisionWord](TriAPX/FixedGap.lean) proves the polynomial
time of the last transformation. All four [clock programs](WORDTIME.md)
are derived from the formula encoding. The text query is run at every
output index to write the literal word. Decision.fixedGap applies
Decision.of_word_time to that theorem, composing the machines in the
pinned single-tape model. No machine hypothesis remains.

The construction uses the pinned [direct amplifier](AMPLIFIER.md)
and the [elementary synchronization algorithm](SYNC.md) in place of
external existence theorems from the manuscript. The [APX proof](TRANSFER.md) adds efficient solution recovery for a
**family** of thresholds.

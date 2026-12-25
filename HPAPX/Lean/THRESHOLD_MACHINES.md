# Machines for all source thresholds and recovery from arbitrary assignments

For a task $T$ with an APX witness $A$, take the two enumerated
machines $H$ for feasibility and value supplied by
[the source construction](MACHINES.md#direct-simulation-of-the-original-apx-machines).
The program [Pins.table_fast](CubicHP/StackThresholds.lean) takes
a rational factor $r>1$ and a valid source input $x$. It outputs the
[binary record table](TABLES.md) of **all** ternary systems
obtained by compiling the original threshold circuits, in order.
**Pins.uniform** gives one machine for all requests.
**Pins.polynomial** gives polynomial time in the source input size
at every fixed request. The statement uses the actual APX
algorithms. No gate-generation hypothesis remains.

In the other direction, [Pins.candidate_fast](CubicHP/StackRetrieval.lean)
takes the request, source input, a valid threshold index and a bit
assignment to that system. It recovers the exact variable-length
candidate used by the original decoder, in polynomial time for fixed
$r$. The assignment can violate arbitrarily many constraints. The
candidate may then be infeasible. The [selection procedure](INDEXED.md)
separately checks feasibility. These results reach the systems **before**
amplification. [The amplifier machines](AMPLIFIER_MACHINES.md) extend
these results through all amplification rounds.

## Emit the score test

Use the [stable numbering](LAYOUT.md) in which a new gate after
$m$ wires has number $m$. The [scaled cutoff procedure](SCALED_SCORES.md)
supplies a binary number $c$, a bit width $w$ and an interpretation
function. The [bounded simulator](SIMULATION_GATES.md) gives the
observation of output digit $i$ as a block of $q$ gates with a
designated output. The cost is independent of $i$ and the initial
wire count. We must preserve the original gate list even when some
gates do not contribute to the final result.

If $\lfloor c/2^w\rfloor>0$, the comparison of a $w$-bit score with
$c$ is always true. The original circuit discards all observations
and returns a single constant-true gate. Otherwise emit the
observations in descending digit order, starting digit $i$ at
$m+(w-1-i)q$. Append constant true at $m+wq$. For each $i$ from
zero through $w-1$ append a gate reading the designated output of
observation $i$ and the previous result at $m+wq+i$. For digit $b$
and previous result $a$, this gate is $\neg b\land a$ when bit $i$
of $c$ is zero and $\neg b\lor a$ when it is one. An unequal high
bit decides the comparison, while equal high bits preserve the
previous result. The final output is $m+wq+w$, including $w=0$.

[Layout.series](CubicHP/LayoutSeries.lean) proves the list identity
by induction. Adding a highest digit shifts every old observation
by $q$ and appends one comparison gate. [Pins.retained](CubicHP/StackSeries.lean)
generates the two lists by reverse and forward tabulation respectively.
The output index for each observation comes from that block's own
generator. Deciding which list to generate uses the binary suffix of
$c$ and takes no loop of length $c$.

For each prefix length, emit first the feasibility simulation, then
the comparison, constant false, the interpretation gate ignoring its
second input and the conjunction with feasibility. The interpretation
handles both objective directions including zero seed value. Since
the value machine is clocked, the circuit is defined even for an
infeasible prefix. In this case the conjunction rejects it.
[StackOneLength](CubicHP/StackOneLength.lean) constructs this block
for arbitrary initial wire count. For feasibility cost $u$ its price
is $p=u+4+w(q+1)$ with a retained scan and $p=u+4$ otherwise.

## Preserve the first enabled flag

Let $N=n+1$ be the number of lengths, including zero. Each flag is
an input wire. Starting with $m$ wires, emit branch $i$ at
$D_i=m+i(p+1)$ and conjoin its result with flag $i$ at $J_i=D_i+p$.
Run these branches in increasing order. At $D_N$ emit a fresh
length-zero branch for the fallback if no flag is enabled.

Now process flags in decreasing order. At
$$R_i=D_{i+1}+p+(N-i-1)(p+3)$$
write the conjunction of the negated flag and the suffix result at
$R_i-1$. Then write the disjunction of $J_i$ and $R_i$.
Indeed the suffix consists of one fallback and $N-i-1$ complete
choices, each adding $p+3$ gates. Its result is the last wire since
each branch ends with a conjunction and each choice ends with a
disjunction. Thus when flag $i$ is enabled the earlier branch wins,
regardless of any later flags.

[Layout.choose_step](CubicHP/LayoutSelectStep.lean) proves this
decomposition for a single choice. [Layout.choose_split](CubicHP/LayoutSelectRows.lean)
inducts on the suffix of the list of indices. If the consumed prefix
has length $i$, the next index has value $i$. Moving that element to
the prefix places its positive branch before the suffix and its two
finishing gates after the suffix. This proves the reverse order
and the total count $p+N(p+3)$.
[Pins.selector_rows](CubicHP/StackSelector.lean) tabulates the
resulting lists with polynomial-time unary address calculations.
The original $2n+1$ inputs have numbers $2n-i$ for input $i$.

The [count and output formulas](PINS.md) now give the complete block
and therefore the indexed reader. The [constraint compiler](TABLES.md)
computes every ternary predicate and its three addresses. Tabulating
over the computed number of thresholds finishes the forward machine.
The [stack compilation theorem](STACKS.md) transfers the polynomial
bounds to the finite-support Turing machine model.

## Recover without a consistency promise

For a threshold circuit with $G$ gates the compiler puts the $G$
auxiliary values first. Drop exactly this many bits using the
computed count. The remaining $2n+1$ bits consist of $n$ data bits
and $n+1$ flags in increasing index order, independently of every
gate value. This is [Fast.from_compiled](CubicHP/StackUnpad.lean).

For flags $s$ of length $d$ take the largest $j\le d$ for which
$s[d-j]$ is true, with missing bits false and empty search giving
zero. For a positive answer take length $d-j$, otherwise take zero.
Every genuine hit has positive offset, and maximizing the offset
selects precisely the earliest hit. The proof
[Stack.chosen](CubicHP/StackLengthFlag.lean) compares with the
original first-success search. [StackTake](CubicHP/StackTake.lean)
implements the bounded search and prefix operation. The length is
at most $n$, so taking that many bits of the projected assignment
cannot include any flags. This proves equality with the original
extraction even on missing or conflicting flags.

## Independent finite check

[EmitThresholds](EmitThresholds.lean) uses the proved row
decompositions with short observation blocks whose output deliberately
precedes their last gate. [check_thresholds.py](check_thresholds.py)
constructs the expected rows by a separate recursive traversal, checking
both addresses and four truth bits. It evaluates the emitted rows on
all assignments for $0\le n\le4$ against direct prefix feasibility and
integer comparisons. Widths run from zero through four and cutoffs
from zero through $2^w+1$, with both interpretation directions and
the special zero-product case. The run covers 615 selectors, 35,475
gates, 83,886 evaluations and 682 recovered inputs, including 31
with no flag and 522 with conflicting flags. In 120 selectors a
nonempty scan disappears. The fixture isolates the assembly logic.
[Separate tests](SIMULATION_GATES.md#independent-check) exercise the
machine layers. The general claims and resource bounds use the Lean proofs.

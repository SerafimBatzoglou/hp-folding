# The machine-level target and the circuit simulator

[Machine.APXHard](CubicHP/MachineMaps.lean) is the target proposition.
[Machine.Hardware.transfer](CubicHP/SourceTransfer.lean) gives correct
maps and polynomial lengths for every APX source in this model, with
no extra machines for threshold decisions. [Machine.Stack.transfer](CubicHP/StackPrograms.lean)
adds the [two uniform ratio machines](RATIO_MACHINES.md). [The final certificate](CERTIFICATE.md) proves **Maps.Effective**
for the same maps.
[Machine.Stack.of_programs](CubicHP/StackPrograms.lean) states the remaining
implication for the instance and solution programs.
[Machine.Stack.of_accessors](CubicHP/StackAccessors.lean) further
reduces this to [one indexed letter and one indexed candidate](INDEXED.md). The earlier [padded threshold route](CubicHP/CheckTransfer.lean)
is optional.

## Exact model

[MachineTask](CubicHP/MachineTask.lean) uses the finite-support
single-tape machines of the pinned lean-np-complete package.
Each input bit is a nonblank tape symbol. The output begins at the
head when the machine halts, with the rest of the tape blank.
The time bound for a polynomial machine is a polynomial with natural
coefficients evaluated at the input bit length. The imported interfaces
are in [TM0](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/TM0.lean)
and [Classes](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/Classes.lean).

A task gives a set of valid input strings, Boolean feasibility on
candidate strings, natural objective values, and one optimization
direction. Running-time obligations apply to valid instances. The
feasibility machine must handle every candidate. The value machine
is required on feasible pairs only. A polynomial bounds every feasible
candidate length. An APX witness additionally gives an integer $B>0$,
a polynomial-time seed function, feasibility of that seed and its
$B$-approximation guarantee. Source validity is a promise. Allowing
arbitrary sets of valid strings includes tasks with decidable validity.
The promise does not include a bound on the computation time of the
reduction itself.

Instance-candidate pairs are encoded by doubling the instance portion,
writing 1 before each instance bit, then one separator 0 and the
candidate bits. Natural objective values use the Mathlib binary
encoding. A rational request greater than one is encoded by pairing
its positive reduced numerator and denominator. These encodings are
injective. The HP instance and solution encodings are the ones proved
in [BINARY_HP](BINARY_HP.md).

The reduction has an order isomorphism on rational factors greater than
one. It must have machines for that map and its inverse and also for
the instance and solution maps with the ratio given as input. At each
fixed ratio, separate polynomial time bounds must hold for the two
maps. The target word is always a valid binary input. The solution
map must return a feasible source answer on every feasible walk and
meet the requested ratio whenever the walk meets the transferred ratio.
Both objective directions use inequalities valid at zero.

[Scale.setup](CubicHP/StackSetup.lean) proves fixed-ratio polynomial
generation of the [scaled cutoffs and other arithmetic inputs](SCALED_SCORES.md)
to the direct circuit compiler. [The threshold machines](THRESHOLD_MACHINES.md)
generate its complete output and recover candidates from assignments.

## Boolean circuit simulation

[WireExpr](CubicHP/WireExpr.lean) compiles an expression with two-input
Boolean operations into a straight-line sequence. Each new wire is
prepended, with an embedding of the old addresses into the new array.
The continuation sees the embedding and the result wire. By structural
induction each operation emits exactly one gate. For a binary operation
first compile the left expression, then compile the right expression
using the relocated inputs, and combine the two outputs.

[WireBatch](CubicHP/WireBatch.lean) computes a list of outputs in this
fashion, retaining the original inputs for each expression. After
compiling one result the output dictionary is updated at its index,
and the existing addresses are relocated. The invariant distinguishes
indices in the list from all untouched entries. The exact cost of
one batch is the sum of its expression costs. [WireDevice](CubicHP/WireDevice.lean)
uses this to prepend a layer of wires to a circuit. Fan-out to later
layers is by reference, so the sizes add.

[HaltTape](CubicHP/HaltTape.lean) uses a total transition which leaves
a halted configuration unchanged. Induction on the number of actual
TM0 steps gives the same state. If a computation halts within $t$
steps its final tape is unchanged at step $t$ of the total transition.
All states reached are in the given finite support.

Fix a list covering this support, with $s$ entries. A window of radius
$n$ has $s+3(2n+1)$ computed indicators. There is one for each listed
state and three for each position from $-n$ to $n$ relative to the
head, corresponding to blank, zero and one. At a valid configuration
the active state and head symbol select one transition. For each
output indicator, OR the branches for every state and head symbol.
Each branch computes the enabling conjunction and conjoins it with
the output specified by the transition. Duplicate entries in the
support list cause no issue. Exactly one state-symbol **value** is
enabled. Its output is either a constant or a single input wire.

For a move to the left the new position $i$ reads the previous
position $i-1$. A right move reads $i+1$. A write changes just position
zero. A halt leaves each wire value unchanged. Thus the previous window
of radius $n+1$ suffices to compute the full next window of radius
$n$. [HeadWindow](CubicHP/HeadWindow.lean) and
[WindowUpdate](CubicHP/WindowUpdate.lean) prove these identities against
the actual TM0 tape operations. [WindowObserve](CubicHP/WindowObserve.lean)
iterates them, retaining a final radius $n$ to inspect any desired
output cell in this range.

[InitialTape](CubicHP/InitialTape.lean) makes the initial tape from
hardwired bits and selected input wires. Each indicator costs at most
one gate. Let $k=3s$ be the number of transition branches. Compiling
each later indicator costs at most $1+4k$ gates, including the initial
false value for the OR. [MachineCircuit](CubicHP/MachineCircuit.lean)
bounds the full count by
$$
(t+1)(s+3(2(n+t)+1))(1+4k).
$$
In particular a Boolean answer requires only the final head, so $n=0$.
[PairedTape](CubicHP/PairedTape.lean) supplies the paired input with
the instance fixed and all candidate bits free. The expression for
gate count becomes a polynomial in $t$. No computation takes the
optimal source value as input.

## What this discharges

Suppose each padded threshold test of a fixed ratio is given by a
polynomial-time Boolean machine. Fix its finite state enumeration once.
The paired input length is $2|x|+1+(2L(|x|)+1)$ for candidate bound
$L$. Substitute it into the time polynomial and then into the gate
polynomial. The sum over the fixed finite set of threshold indices
bounds the gate count of every generated circuit.
[CheckMachines](CubicHP/CheckMachines.lean) proves exact truth values
and the polynomial count, and [CheckTransfer](CubicHP/CheckTransfer.lean)
gives the computed maps, their correctness and their length bounds.
Polynomial witnesses are used only in the proofs of these bounds.

## Direct simulation of the original APX machines

[SourcePair](CubicHP/SourcePair.lean) takes the two machines from the APX
hypothesis and hardwires a finite state list for each. Their existence
requires only finite support. These lists are chosen once per machine,
outside the input and accuracy parameters. The simulation works for
any such enumerations. It makes no calls to a hardness theorem.

For an input $x$, let $n$ be the given polynomial bound on candidate
length. For each $0\le j\le n$, use the first $j$ data wires as the raw
candidate, and hardwire the paired input prefix representing $x$. The
actual input length is at most $s=2|x|+1+n$. Use the feasibility and
objective time polynomials evaluated at $s$, denoted $a$ and $b$.
The gate budget is fixed even for candidates on which the objective
machine has no correctness or termination obligation.

[PrefixMachine](CubicHP/PrefixMachine.lean) proves the feasibility bit
correct on every branch. On a feasible candidate the score machine
halts with the natural value $y$ in binary, least significant bit first.
The pinned machine library proves that at most $w=s+b$ bits are present.
[WireOutput](CubicHP/WireOutput.lean) reads each of the $w$ positions
using one bounded simulation, treating blank as zero. The circuit
discards the comparison result on infeasible branches. Thus no property
of the score machine is required there.

Let $A$ be the seed value and $u,v>0$ the integer powers used by this
threshold. For minimization, accept $uy\le vA$ by testing
$y\le\lfloor vA/u\rfloor$. For maximization, $uA\le vy$ is automatic
when $uA=0$. Otherwise negate $y\le\lfloor(uA-1)/v\rfloor$.
These constants use only the source instance, fixed threshold and seed.
All comparisons in [WireThreshold](CubicHP/WireThreshold.lean) are
integer comparisons.

[WireDigits](CubicHP/WireDigits.lean) interprets the actual Mathlib
binary encoding. [WireCompare](CubicHP/WireCompare.lean) compares a list
of digits with a constant $c$ using a single accumulated bit. The
invariant for the unread value $q$ and accumulator $z$ is
$q<c$ or $q=c$ and $z$ is true. Start with $z$ true. Strip a low bit
$e$ of $q$ and replace $c$ by $\lfloor c/2\rfloor$. For even $c$
the new accumulator is $\neg e\land z$, for odd $c$ it is
$\neg e\lor z$. This follows by distinguishing the four possible pairs
of low bits. With no digits left the answer is true for positive $c$,
and $z$ otherwise. Each output-bit circuit is used only once.

[WireSplice](CubicHP/WireSplice.lean) composes two completed circuits,
preserving the first result wire through the second circuit. The cost is
the sum of their counts plus one gate for the combining operation.
[SelectMachine](CubicHP/SelectMachine.lean) uses
$(c\land x)\lor(\neg c\land y)$ to choose the first marked length
and falls back to the zero-length branch. Each flag $c$ is a free input
wire. This agrees with the padded representation on every assignment,
including all-zero and multiply marked lengths.

For the two machine constants write $L_i(k)=(s_i+3(2k+1))(1+4k_i)$,
where $s_i$ and $k_i$ are their state-list and branch counts. The
feasibility device costs at most $U=(a+1)L_1(a)$, and each output bit
costs at most $V=(b+1)L_2(w+b)$. A single branch costs at most
$P=1+4+w(V+1)+U$, including the final feasibility gate. The whole
selector including its fallback costs at most
$P+(n+1)(P+3)$. [SourceGateCount](CubicHP/SourceGateCount.lean)
expresses this as a polynomial over the naturals, independent of
threshold index and seed value. [SourceTransfer](CubicHP/SourceTransfer.lean)
then applies the previously proved binary reduction and polynomial
word bound.

## Effectiveness proof

The ratio machines, calls to the source procedures, numerical cutoffs
and final selection are proved. [The flat generator](LAYOUT.md) gives
the exact gate sequence, wire references and compiled constraint data.
[Two polynomial-time machines](TABLES.md) compile encoded gate records
into constraints and recover the source input assignment. [The count and
pin algorithms](PINS.md) compute the exact list length and final slot.
[The machine simulator](SIMULATION_GATES.md) now generates every
ordered block of state and tape gates. [The complete threshold
programs](THRESHOLD_MACHINES.md) assemble the score comparison and
selector, generate all original ternary systems and recover the candidate
from any assignment to one such system. [The amplification programs](ROUND_MACHINES.md)
compute the exact dimensions and reduce the two complete iteration
machines to a single forward and backward step. [The game machines](GAME_MACHINES.md)
reduce that step to normalized port lookup. [The complete amplifier
machines](AMPLIFIER_MACHINES.md) prove this lookup and both directions
through the amplified ternary systems. [The bounded-occurrence
machines](BOUNDED_MACHINES.md) extend both directions to the actual
signed formulas used by the matching construction. [The matching
machines](MATCHING_MACHINES.md) generate the complete triple tables
and recover candidates from arbitrary selections. [The graph
programs](GRAPH_MACHINES.md) generate all the tripartite graphs and
recover a candidate from any triangle mask for one graph. [The union
machines](UNION_MACHINES.md) generate one graph and tabulate candidates
for every copy in order. [Pins.of_graph_programs](CubicHP/StackUnionBridge.lean)
reduces the remaining task to [two graph programs](CubicHP/StackCodedGraph.lean)
for the actual HP word and the optional decoded triangle mask. They
must handle variable requests uniformly with polynomial time at each
fixed ratio. [The HP verifier](WALK_VERIFIER.md) now supplies
polynomial-time decisions on arbitrary candidate strings, exact
scores on valid folds and signed coordinate access. By
[Coded.of_checked](CubicHP/StackCheckedFold.lean), proving the word
program and geometric extraction on valid folds suffices.
[The slice machines](SLICE_MACHINES.md) prove geometric extraction
given the layout. [Coded.of_layout](CubicHP/StackSliceBridge.lean)
leaves generating the word, endpoint bits and absolute packet positions.
[The word machines](WORD_MACHINES.md) generate the word and positions
from the graph, dimensions and endpoint bits. [Coded.of_tags](CubicHP/StackTagBridge.lean)
leaves the uniform computation of the packet count, width and explicit
tower label bits. [The cascade machines](CASCADE_MACHINES.md)
compute these from a local symbol program. [Coding.of_symbols](CubicHP/StackSymbolBridge.lean)
leaves the task of proving [SymbolProgram](CubicHP/StackCodeDigit.lean)
for every approximation bound. [The field programs](FIELD_MACHINES.md)
cover coordinate arithmetic in both towers, repeated squaring and
inverse generator powers. [The symbol programs](SYMBOL_MACHINES.md)
compute the exact evaluations, port and padding order at all depths.
[BinaryTower.symbols](CubicHP/StackTowerSymbolProgram.lean) therefore
supplies the premise of **Coding.of_symbols** for every bound.

## Independent simulation checks

[EmitMachine](EmitMachine.lean) emits the individual wire addresses and
four truth-table bits of each generated gate. [check_machine.py](check_machine.py)
checks these addresses against the number of available wires before
each gate, evaluates all four input assignments in parallel, and
compares with the expected symbol at each time. The example is an
eight-state machine which reads two bits, erases the second, returns
to the first position, writes the XOR and halts. Empty inputs, blanks,
constants, repeated wires and swapped inputs are included. The test
covers 49 circuits at times zero through six, 196 runs, and 260,288
gates in total. The largest circuit has 12,803 gates.

[EmitComparison](EmitComparison.lean) and [check_comparison.py](check_comparison.py)
evaluate 2,560 compiled comparisons against direct multiplication, with
both directions, zero seeds, all four-bit scores, and thresholds outside
the representable score range. All 256 combinations of a four-bit
length selector and a Boolean result table are also checked.

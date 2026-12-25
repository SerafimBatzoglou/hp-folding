# From stack programs to the machine obligations

The target is [Maps.Effective](CubicHP/MachineMaps.lean). The six fields
require finite-support single-tape machines with exact binary outputs.
The following lemmas turn this into four program constructions. The [two ratio programs](RATIO_MACHINES.md) are now proved. The
instance and solution programs remain open.

## An exact control-flow simulation

[StackCode](CubicHP/StackCode.lean) uses four binary stacks. The data
stack contains the input. Two stacks provide scratch space. The fourth
holds a saved frame. A program can skip, push, compose or read. A read
removes one bit if present, distinguishes an empty stack from each
possible bit and runs the chosen branch. A flag associated with that
same observation determines whether control then returns to the read.
Charge one step per command dispatch, including sequence dispatch and
each read, plus the cost of all executed subprograms. The relation
`Run` records exact terminating traces. It imposes no global termination
assumption.

**Lemma.** A terminating trace of cost $t$ from a plain input to a
plain output runs on one fixed finite TM2 in $t+1$ steps.

**Proof.** Use a list of pending commands as the program counter.
[StackLabels](CubicHP/StackLabels.lean) collects a finite set for a
program with fixed continuation $r$. Include the program followed by
$r$. For a sequence $p,q$, add the labels of $p$ with continuation
$q::r$ and those of $q$ with continuation $r$. For a read, add the
labels of its three branch bodies. A repeating branch receives the
list beginning with the original read as its continuation. This
recursion visits only strict subprograms and never unfolds a loop.
Include the empty list as the halt label. The compiled addresses
default to that label outside the set. Every executed dispatch has
a proved membership, so the fallback is irrelevant.

A TM2 statement executes each dispatch. Popping into an optional
Boolean distinguishes the three cases. Reset this register before
jumping. Induction on the trace shows that starting at $p::r$ gives
control to $r$ after precisely the charged cost, with the asserted
stack contents. For the repeating case concatenate the body trace and
the recursive trace after the initial pop. At top level the empty list
executes one final halt. The input and output stacks coincide. The
other three stacks are empty at each endpoint and the register is
reset. See [StackSteps](CubicHP/StackSteps.lean) and
[StackMachine](CubicHP/StackMachine.lean). ∎

## Exact binary output, including trailing zeros

**Lemma.** A fixed program producing the reversed word $y11$ on
its data stack gives a single-tape machine producing $y$ exactly.
A polynomial bound on the stack trace gives a polynomial time
bound on the single-tape run. Arbitrary terminating traces also
give a uniform computability result.

**Proof.** Use the pinned lean-np-complete package's checked
`computable_of_raw_decode_generic` and `toTM0WithRawDecoderAny`.
The packed stack simulation reads the output in reverse, and its raw
decoder removes trailing false bits. Its hypotheses require at least
two bits ending in true. Appending two true bits before reversal
ensures both conditions for every $y$, including the empty word.

[TrimMarker](CubicHP/TrimMarker.lean) gives a five-state TM0. On $x1$
it seeks the first blank, moves left, erases the last bit, moves left
and rewinds through the remaining bits to the blank preceding the
word. One step right restores the head. This takes $2|x|+5$ steps.
When $x$ is empty, the rewind already starts on a blank. Apply this
machine twice. Composition in the package uses the output-length
bound from the preceding machine to obtain its polynomial.

For unbounded running time fix the TM2 program once. On each singleton
domain a terminating run supplies a constant polynomial equal to its
step count. The compiler produces the same TM0 transition function,
initial state and finite support on every such restriction. Lean checks
this by definitional equality with the result on the empty domain.
Thus the individual run proofs establish the specification of one
uniform TM0. See [StackBridge](CubicHP/StackBridge.lean). ∎

## Subroutines and approximation requests

[Acts](CubicHP/StackSize.lean) requires a program to work over **every**
saved frame, returning the frame unchanged and emptying both scratch
stacks. The time bound is independent of that frame. Every stack
grows by at most one bit per dispatch. In particular, if the input has
length $n$ and the budget is $P(n)$, the output length is at most
$n+P(n)$. Hence composition with a routine of budget $Q$ costs at most

$$P(n)+Q(n+P(n))+1.$$

[Fast](CubicHP/StackFast.lean) requires a single such program on a
promised family of inputs. For each parameter, one polynomial must
bound all runs sharing the parameter. A constant parameter gives
ordinary polynomial time. Taking the entire input as parameter only
requires uniform computability. For output, drain the data stack onto
the first scratch stack, then onto the second, then back to data.
These three reversals followed by two pushes give the required
reversed marked word, in $6|y|+12$ steps including sequence dispatches.
[StackFinish](CubicHP/StackFinish.lean) proves this bound exactly.

For the two ratio directions use the ratio itself as parameter.
For the instance and solution maps use the rational request as
parameter and the full paired word as input. At a fixed ratio $r$ a
finite prelude can push the fixed prefix encoding $r$ and its
delimiter onto the supplied data. This costs twice the prefix length
plus one. The time bound on the enlarged input is still polynomial
in the original length. The uniform machine instead receives the
paired data directly. Thus [Stack.effective](CubicHP/StackReduction.lean)
implies all six fields from these four programs. The statement
`Stack.sufficient` still takes an implementation hypothesis.

## Independent finite check

[EmitStack](EmitStack.lean) serializes the marker machine's transition
table and the syntax of the output and fixed-prefix routines.
[check_stack.py](check_stack.py) interprets them separately in Python
for all 8,191 words of length at most 12. It checks a nonempty saved
frame during preloading, scratch cleanup, exact step counts, head
position and the complete nonblank tape after each marker removal.
This finite test covers the local programs. The checked theorems
supply the arbitrary-length proofs and the TM2 simulation.

## Pairing, conditional calls and iteration

The pair $[x,y]$ writes each bit $b$ of $x$ as $1b$, then a zero
delimiter, then the raw $y$. Pairs can be nested without a separate
length convention. The following costs count all sequence and branch
dispatches. They are independent of the old frame.

**Pair formation.** Suppose routines $p,q$ take $x$ to $y,z$ in at most
$i,j$ steps respectively. [StackFork](CubicHP/StackFork.lean) constructs
a routine taking $x$ to $[y,z]$ in at most $26|x|+14i+j+31$ steps.

To see this, first copy $x$ onto the frame in marked form while
retaining $x$ on data. Run $p$ over that frame. Exchange the saved $x$
with $y$ by splitting off the marked prefix onto work, reversing $y$
onto the other scratch stack, marking it as it returns to the frame,
then restoring $x$. Run $q$ over the new frame. Lastly collect $y$ onto
the front of $z$ with its delimiter. The three operations cost
$8|x|+7$, $5|x|+6|y|+13$ and $7|y|+7$ respectively. Add the two
subroutine costs and four dispatches and use $|y|\le |x|+i$.
The [underlying routines](CubicHP/StackSwap.lean) restore the entire
prior frame even if their inputs are empty. Splitting a pair and
discarding one component gives [either projection](CubicHP/StackPair.lean).
Reversing the saved first word back onto the second without a
delimiter gives concatenation.

**Conditional.** Pair a one-bit decision with the original input,
consume the three prefix bits and call the selected program. Its
polynomial need only hold on the subtype reaching that branch.
The sum of both polynomials plus seven bounds the dispatch and
selected call. This [rule](CubicHP/StackBranch.lean) also permits
finite lookup by successive comparisons with constant words. The
empty table case has an empty input promise. Any fixed finite type,
including the supported states of a TM0, admits an injective naming
by words of length at most its cardinality.

**Iteration.** Let $s_i$ be the successive encoded states. A single
program on a reached state $s_i$ must return a leading continue bit
$i<n$ followed by $s_{i+1}$. It sees only $s_i$. In particular the
time $i$, the stopping index $n$ and the proof of reachability are
unavailable as hidden inputs. Suppose the initial cost is at most
$P$, the stopping index is at most $L$, all visited inputs have
length at most $S$ and a step has polynomial budget $Q$ in its own
input length. Then [Fast.iterate](CubicHP/StackIterate.lean) computes
$s_{n+1}$ within

$$P+(L+1)(Q(S)+1)+5.$$

Indeed, push one initial continue bit. Each continuing read costs
one plus a step. There are $n+1$ such reads since the final step
itself emits the stop bit. A last read consumes the stop bit and
skips, leaving just the result. Include the two sequence dispatches
and the push. This covers immediate stopping.

## Calling the original machines

**Equivalence.** [StackEquivalence](CubicHP/StackEquivalence.lean)
proves that ordinary polynomial time on a promised family is equivalent
to a stack program with constant parameter. Ordinary computability is
equivalent to a stack program with the entire input as parameter.
The preceding compiler supplies one direction. Here is the converse.

Store each half of the single tape from the head outwards, including
the head on the right. Remove exterior blanks only. The equivalence
relation defining a one-sided infinite tape identifies two lists when
one extends the other by finitely many blanks. Two representatives
with no final blank must therefore agree. When prepending a cell,
suppress it precisely when it is blank and the remaining list is empty.
This convention preserves [canonical representatives](CubicHP/StackCells.lean)
when popping, moving or overwriting. A present zero remains a
nonblank cell.

A configuration contains a supported state and the two halves. A
left move pops the left and prepends its old first cell to the right.
An empty half reads as blank. A right move is symmetric. A write
replaces just the first cell on the right. These [operations](CubicHP/StackTape.lean)
agree exactly with TM0, preserve support and increase total stored
cell count by at most one. Induction on a terminating TM0 trace
identifies the first halt and, by uniqueness of the representatives,
the exact right half at that halt.

[StackSide](CubicHP/StackSide.lean) uses a presence mask and a payload
track, encoding a blank by two zeros. The supported state name and
the first cell select one of finitely many transition branches. The
[step program](CubicHP/StackTransition.lean) emits a continue bit and
the next configuration, or a stop bit and the right payload at halt.
For a machine with $m$ supported states, input length $d$ and time
bound $t$, the encoded configuration length is at most
$2m+6(d+t)+5$. Thus the iteration bound applies. Without a common
polynomial, the same program works with the actual time of each
input as a constant for that input's parameter.

**Application.** [StackSource](CubicHP/StackSource.lean) now gives
calls to the source approximation, feasibility and integer objective
machines on any supplied computed arguments in their promises. The
seed's score is available because its approximation guarantee implies
feasibility. On arbitrary candidates, a guarded computation returns
zero for an infeasible candidate and calls the score machine only
on the feasible subtype. Feasibility is separately available, so a
genuine objective of zero can still be distinguished from rejection.
This proves the source subroutine calls. The production of the actual
HP word and full solution remains open.

The independent stack interpreter also checks 16,129 pairs of words
of lengths up to six, 254 conditional calls and 4,191 loops.
[EmitTape](EmitTape.lean) and [check_tape.py](check_tape.py) compare
all five tape operations from 729 canonical pairs of halves of
length at most three with a sparse doubly infinite tape.

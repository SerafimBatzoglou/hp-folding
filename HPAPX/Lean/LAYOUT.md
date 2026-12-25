# The exact flat threshold circuit

[Layout.family](CubicHP/LayoutThreshold.lean) proves equality of the
flat generator with the ordered gates and output of the actual circuit
for every source witness, ratio, input and valid threshold index.
[Layout.constraints](CubicHP/LayoutThreshold.lean) identifies the
three addresses and the predicate of every resulting constraint.
Both statements compare entire data structures or arbitrary entries,
so no satisfiability assumption or restriction to legal witnesses is
needed. The [numeric setup](SCALED_SCORES.md) supplies the integer
parameters and Boolean tests. The [threshold machines](THRESHOLD_MACHINES.md)
prove polynomial time for this generator at each fixed ratio. The [downstream machine proofs](TABLES.md)
start from the encoded blocks.

## Numbering wires once

The original [circuit](CubicHP/CircuitProgram.lean) has $m$ live
wires, addressed by $0,\ldots,m-1$. Adding a gate prepends a wire at
index zero. Every previous address $i$ becomes $i+1$. Instead store
the natural number
$$s_m(i)=m-(i+1).$$
Then $s_{m+1}(i+1)=s_m(i)$, and the new wire has number $m$.

A block consists of a list of triples $(l,r,f)$ and one output number.
Here $f$ is the two-input truth table. Starting with $n$ wires, the
$j$th row reads $l,r$ and creates wire $n+j$, with $j$ starting at
zero. [WireLayout](CubicHP/WireLayout.lean) lowers an original circuit
by replacing each address by its number at the time it is used. By
induction on the remaining gates, the list has exactly the original
gate count $G$, both inputs at row $j$ are below $n+j$, and the final
output is below $n+G$. This includes a circuit with no gates.

The [original compiler](CubicHP/CircuitRows.lean) prepends one
ternary constraint per gate. The map on the original inputs preserves
their wire numbers. At a gate this follows by applying the inductive
claim to its continuation on input $i+1$. At the output it holds by
identity. Thus the three wire numbers at gate row $j$ are
$(l,r,n+j)$ and the test on $(a,b,c)$ is $f(a,b)=c$. The final row
uses the output number three times and tests $a=1$. Convert every
number $s$ back to the final assignment address $n+G-(s+1)$.
[LayoutRows](CubicHP/LayoutRows.lean) proves these formulas by
induction, separately handling row zero and every successor row.

## Composition

A generator takes a starting wire count $m$ and the stable numbers of
its named inputs. A variable emits no rows and returns its input
number. For a binary expression generate its left block $L$ at $m$,
then its right block $R$ at $m+|L|$ with the same input numbers.
Append exactly one gate reading their outputs. Its number is
$m+|L|+|R|$. Here $|L|$ counts the rows in $L$.

The original expression emitter takes a continuation whose input type
depends on the number of emitted wires. To establish the formula, fix
an arbitrary continuation that lowers to a prescribed tail whenever
the count, original wire numbers and expression result agree. Prove
that the whole expression lowers to the stated rows followed by this
tail. A variable calls the continuation immediately. For a binary
expression first apply the left induction hypothesis, then the right
one. Both preserve the input numbers. The final gate reads the two
specified results and creates exactly the number expected by the
continuation. [LayoutEmit](CubicHP/LayoutEmit.lean) proves the claim.

A similar induction on a full circuit shows that splicing its result
into a continuation concatenates the two lists. Consequently
joining two Boolean devices uses the same binary construction,
converting input bits to Booleans and the result back to a bit.
[LayoutSplice](CubicHP/LayoutSplice.lean) proves the rule for
arbitrary input numberings, which is needed when a subdevice starts
in the middle of a larger circuit.

## Shared layers and the actual selector

For a whole [layer](CubicHP/LayoutBatch.lean), keep the old input
numbers fixed throughout. Start a new table of output numbers with
the designated default. At each list entry $i$, generate its
expression at the current count, advance by its row length and
overwrite just the entry for $i$. Induction on the list using the
expression lemma proves that both rows and final output table agree
with the original compiler. A repeated name uses its last occurrence.
A variable writes the corresponding old number even when the count
does not change.

[LayoutWindow](CubicHP/LayoutWindow.lean) applies this rule to the
initial tape and the shrinking head-centered window. With $t$
transitions and final radius $w$, start at radius $w+t$, emit one
update layer for each smaller radius through $w$, then read the
selected pin. The original finite state enumeration and transition
table are unchanged.

For the [score comparison](CubicHP/LayoutChoice.lean), start with a
true accumulator. Step $i$ joins the observed output digit with the
previous accumulator using the comparison operation at
$\lfloor c/2^i\rfloor$ for cutoff $c$. The inductive invariant
identifies the original recursive scan with $i$ digits consumed,
$t$ remaining, shifted digit function, shifted cutoff and this
accumulator. Division by two proves the step. At $t=0$, if the
remaining cutoff is positive the returned device is just constant
true. The flat generator therefore drops the entire accumulated block
in that case. In particular it does not include any unused digit
simulations in the gate count.

Apply the final direction test, join it with feasibility, and use
the first enabled prefix length with the original length-zero
fallback. Induction on the selector list uses three joins per
entry, preserving the order and multiplicity of all subdevices.
[LayoutThreshold](CubicHP/LayoutThreshold.lean) instantiates the
result on the exact paired source bits and variable candidate prefix.
The generator starts with the reversed input numbering. Equality
with the original list transfers its [polynomial gate bound](CubicHP/SourceGateCount.lean)
directly. The row count bounds the output size but does not give a
running-time bound for generating it.

## Independent comparisons

[EmitLayout](EmitLayout.lean) emits the flat blocks and, separately,
the original compiler's addresses and truth tables. The
[Python check](check_layout.py) recomputes every expected address
and all eight truth values of every ternary row. Its 184 circuits
include scaled comparisons, all four-bit selector result tables and
repeated names with mixed variable and gate expressions. There are
4,416 checked addresses and 11,776 truth values.

In layout mode [EmitMachine](EmitMachine.lean) emits each original
dependent circuit alongside the flat generator for the same tape
pattern and time. The checker translates each old address at the
live width and compares both inputs, the full gate truth table and
the final output number. All 260,288 gates across 49 machine layouts
matched. The ordinary simulation check separately evaluates the
underlying machine example on all four input assignments.

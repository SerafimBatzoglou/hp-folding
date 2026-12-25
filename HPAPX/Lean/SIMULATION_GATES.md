# Generating the bounded machine simulations

[StackDevice](CubicHP/StackDevice.lean) proves **Pins.simulate**. For
any one of the fixed source machines, suppose we can compute the
source bits, candidate length bound, selected prefix length, window
radius, time limit, starting wire count and observed cell index.
Then we can compute the complete encoded gate block testing the
specified symbol at that cell. The program is uniform, with a
polynomial time bound for each fixed approximation request. It
emits the exact [flat compiler](LAYOUT.md) output. The claim holds
independently of whether the simulated machine accepts, or even
halts within the specified time.

## Variable collections of blocks

A useful operation is concatenation of all the rows of a table of
tables. With the [binary encoding](TABLES.md) write $L(P)$ for the
number of bits of an encoded table $P$. We have
$L(P\mathbin{+\!\!+}Q)+1=L(P)+L(Q)$, since concatenating the two
payloads replaces two count delimiters by one. A nested table uses
$2L(P)+1$ bits of payload per inner table $P$. Consequently each
flattened prefix fits within the entire nested table. This inequality
also holds for the empty prefix and for a sequence of empty tables.

[StackFlatten](CubicHP/StackFlatten.lean) constructs the flattened
table by a counted loop. At index $i$ append the inner table in
position $i$, taking the empty table when the clock makes its final
visit at the length. The prefix bound supplies the required space
estimate. [StackStreams](CubicHP/StackStreams.lean) combines the
loop with valid-index tabulation. To concatenate in reverse order,
query index $n-(i+1)$ at visit $i<n$. This reverses the order of the
subblocks while retaining the row order within each one.

## Initial tape

The physical input to the initial layer is a list of constant bits
followed by a variable prefix of a candidate. For source bits $a$,
put $p=P(a,[])$, including the delimiter. Let $d$ be the candidate
length bound and $j\le d$ the selected length. The original input
wire count is $N=2d+1$, which need not be the starting count of this
particular simulation. For radius $w$ at cell $i$ use the following
cases in order.

1. For $i<w$ use blank.
2. Otherwise put $r=i-w$. When $r<|p|$, use the constant $p[r]$.
3. When $r\ge |p|$ and $v=r-|p|<j$, read stable number $N-1-v$.
4. At all later positions use blank.

All cases cost one gate. The constant cases read number $N-1$
twice and ignore the values. A variable case repeats its variable
address and tests the first bit against the requested symbol.
[LayoutInlet](CubicHP/LayoutInlet.lean) proves that these cases are
exactly the original signed lookup on the paired tape.
[StackInlet](CubicHP/StackInlet.lean) implements them by unary
comparisons, subtraction and inspection of a binary suffix.

## Transition gates

[StackExpr](CubicHP/StackExpr.lean) treats an expression as a
generator for every supplied starting count. A variable needs
only its number. For a gate, generate the left expression first.
Its computed row count advances the start of the right expression.
Append the gate with the two result numbers and the four truth bits.
Induction on the fixed transition list gives the original nested
disjunction in this same order.

For each state-symbol pair, the two inputs of the enabling test
are the preceding state pin and preceding head-symbol pin. The
state output is a constant. A tape output for a halt reuses the
middle pin at the preceding radius. Left and right moves use the
left and right pins. A write uses a literal exactly when the cell
index equals the new radius, and otherwise reuses the middle pin.
These are the original [head-centered shifts](CubicHP/HeadWindow.lean).
The [wire formulas](PINS.md) implement all their input numbers.
[StackTransitions](CubicHP/StackTransitions.lean) handles the cases
of the fixed machine and [StackNext](CubicHP/StackNext.lean) assembles
each transition expression.

## Whole layers and shrinking radii

The new layer's output directory is only written during the batch.
All inputs are taken from the previous layer. Thus the incoming
default for the new directory has no effect on the emitted list.
[LayoutGroups](CubicHP/LayoutGroups.lean) proves this by induction
and splits the batch into the state list and one block of three pins
per cell. The price of each preceding cell is already known. The
computed starting counts therefore support independent generation
and concatenation of all columns in increasing order.
[StackLayer](CubicHP/StackLayer.lean) and
[StackWindowLayers](CubicHP/StackWindowLayers.lean) give the two
whole-layer algorithms, including duplicate state entries.

Let $n$ be the final radius, $t$ the number of updates, and $Z$ the
wire count after the whole simulation. Let $U(n,i)$ be the sum of
the update lengths at radii $n,\ldots,n+i-1$, given by the proved
quadratic formula. The update of radius $n+i$ begins at
$Z-U(n,i+1)$. Its inputs were created in the immediately preceding
layer, whose starting count is obtained by subtracting that layer's
length. The preceding layer uses initial prices exactly when $i+1=t$.

[LayoutSlices](CubicHP/LayoutSlices.lean) proves that concatenating
these blocks for $i=t-1,\ldots,0$ gives the ordered update list.
The induction removes the largest radius first. The remaining
updates have the same final count and use update prices at their
first step. At $t=0$ the update list is empty.
[StackSlices](CubicHP/StackSlices.lean) computes these offsets and
uses the reverse concatenation rule. Prepending the initial layer
and supplying the proved final output number finishes the simulation
program.

## Independent check

[EmitPins](EmitPins.lean) in layers mode emits the decomposed
initial gates and update lists. [check_layers.py](check_layers.py)
rebuilds the circuit in emission order using signed positions,
literal transition cases and a dictionary of previous outputs. It
uses no price, starting position or last-occurrence formulas. The
64 simulations include empty and nonempty sources, candidate prefix
lengths zero through three, zero through three updates, both orders
with and without a repeated state, and a nonzero offset before the
simulation. All 108,976 records matched in both addresses and all
four truth bits, including 282 variable tape gates. Every output
number matched. This tests the encoded mathematical lists. The
program and runtime claims use the Lean proofs.

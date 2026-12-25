# Binary tables and two circuit machines

[StackCompile](CubicHP/StackCompile.lean) proves two unconditional
polynomial-time single-tape machine theorems. For every encoded
circuit, **compile_machine** writes the original compiler's complete
ternary system. Given a circuit and any assignment to that system,
**projection_machine** writes the input assignment in the source
order. The latter needs no satisfaction guarantee. Both use the
[finite-support TM0 model](MACHINES.md#exact-model) and the proved
[stack simulation](STACKS.md).

These machines take an encoded circuit as input. The [threshold machines](THRESHOLD_MACHINES.md)
generate these circuits from an arbitrary APX instance.
[StackCompileSource](CubicHP/StackCompileSource.lean) states the exact
connection to that task. The [exact count and output position](PINS.md)
reduce that construction to one gate at a supplied valid index.

## A binary record table

Write $P(a,b)$ for the existing binary pairing. It writes each bit of
$a$ preceded by one, then a zero delimiter, then $b$ unchanged.
Its length is $2|a|+1+|b|$. Write $U(i)$ for $i$ ones. For a list
$L$ of binary strings put

$$R([])=[],\qquad R(a::L)=P(a,R(L)),\qquad
T(L)=P(U(|L|),R(L)).$$

The empty list has a one-bit encoding. A single empty record produces
a different four-bit encoding. Nesting a new record on the left of
the existing data increases the length by exactly twice the new
record length plus one. By induction $R(L+L')=R(L)R(L')$ where
$+$ denotes list concatenation. If the list has $q$ records of
length at most $w$, its data length is at most $q(2w+1)$.
[StackRecords](CubicHP/StackRecords.lean) implements the count,
singleton and concatenation operations.

To open a record, inspect whether any bit exists. For empty data use
the one-bit word $P([],[])$ in place of the data before applying the
two projections. This returns an empty head and empty remainder.
Otherwise the projections give the exact first record and the
encoded tail. Iterating the tail $j$ times only shrinks the data.
Opening once more gives the indexed record, with empty default.
The independent presence test $j+1\le q$ distinguishes absence from
a present empty word. [StackLookup](CubicHP/StackLookup.lean)
proves this for arbitrary unary queries, including $j>q$.

## Constructing a full table from valid-index access

Fix a request. Suppose a program on input $x$ computes the count
$q$ in unary, and a second program returns record $i$ on
$P(x,U(i))$ for each $i<q$. Let $Q$ bound the count and $D$ bound
the second program's output length as polynomials in their respective
input sizes. The programs are uniform across requests. Only the
bounds may depend on the request. Output length is bounded by initial
length plus time in the stack model.

Writing $m=|x|$, every valid query has length at most $2m+1+Q(m)$.
Nonnegative coefficients imply monotonicity. Therefore the entire
data payload has length at most

$$Q(m)\bigl(2D(2m+1+Q(m))+1\bigr).$$

Accumulate the data payload of the first $i$ records. On a valid
index append the encoded singleton for record $i$. At the final
clock visit leave the payload unchanged. This branch is essential
because the lookup algorithm has a promise only on valid indices.
The concatenation equality bounds every intermediate prefix by the
same polynomial. The [bounded fold](CubicHP/StackFold.lean) therefore
computes the complete table in polynomial time for each fixed request.
[StackTabulate](CubicHP/StackTabulate.lean) gives both directions,
and [StackOfFn](CubicHP/StackOfFn.lean) handles dependent finite index
sets whose size varies with the input.

## Circuits and ternary systems

Use the [stable numbering](LAYOUT.md) of all input and gate wires.
Encode a gate with left and right numbers $l,r$ by
$P(U(l),P(U(r),f))$, where $f$ consists of the four output bits on
$00,01,10,11$ in that order. For output slot $s$, take the block
code to be $P(U(s),T(\text{gate records}))$. Prepend the input count
$n$ by pairing its unary code with the block. [StackRows](CubicHP/StackRows.lean)
proves how to construct and recover each field.
[StackBlocks](CubicHP/StackBlocks.lean) assembles a variable or two
successive blocks and their joining gate, given the subblocks at
their correct starting counts. The final gate's number is the
initial count plus the two list lengths.

Let $G$ be the gate count. The destination problem has $n+G$
variables and $G+1$ rows. Each row stores three unary addresses
using successive pairs, followed by the eight bits of its predicate
in the order of the original finite-function equivalence. The bit
index for $(a,b,c)$ is $a+2b+4c$. The problem code is the unary
variable count paired with this table.

For $j<G$, read the two gate inputs and use $n+j$ as the third
number. For $j=G$, use the output number for all three ports.
Convert each number $s$ to address $n+G-(s+1)$. For gate rows
the test is $f(a,b)=c$, and for the terminal row it is $a=1$.
[StackPorts](CubicHP/StackPorts.lean) handles the terminal row even
when $G=0$. [StackTests](CubicHP/StackTests.lean) writes the whole
truth table and recovers its entries. The table construction above
now computes all rows. [StackProblem](CubicHP/StackProblem.lean)
identifies the binary result with the actual dependent compiler
output and provides count, address and predicate accessors.

For the reverse operation the query pairs the entire circuit code
with $n+G$ assignment bits in compiled index order. Original input
$i$ has stable number $n-1-i$, hence final address $G+i$. Dropping
the first $G$ assignment bits gives exactly the original compiler's
projection, including when the constraint system is violated. Use
the machine compiler with a singleton request parameter for both
operations. This yields an ordinary polynomial bound in the length
of the binary input.

## Independent finite checks

[EmitRecords](EmitRecords.lean) outputs 2,801 tables containing
10,738 records, covering all ordered lists of up to four binary
strings of length at most two. [The Python parser](check_records.py)
reads every prefix and delimiter independently. It then checks
320 circuits with one to four inputs, zero to four gates and all
16 truth tables. It reconstructs both the live and the final wire
addresses, checks 7,680 predicate bits, and tests all 14,880
projections, including 13,672 assignments violating at least one
constraint. The checks exercise the mathematical encodings and
outputs. The universal machine claims are proved in Lean.

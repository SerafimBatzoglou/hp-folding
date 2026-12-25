# Independent bit algorithm for the local symbol

This is a human derivation and [test implementation](check_tower_path.py)
for [Coding.SymbolProgram](CubicHP/StackCodeDigit.lean). [The verified field programs](FIELD_MACHINES.md) use a four-product
recursion in the same coordinates. The algorithm below serves as an
independent check. Both use the [homogeneous chart](HOMOGENEOUS.md).

## A generator acts by swaps and addition

Serialize each quadratic pair with the real part first, as in
[Chart.combine](CubicHP/DoubleForm.lean). At bit width $W=2h$ write
the element as $a+bx$ with $x^2=1+cx$, where $c$ is the previous
generator. Let $M_W$ denote multiplication by the generator, starting
with the identity $M_1$ on a single binary coordinate. Then

$$M_W(a,b)=(b,a+M_h(b)),\qquad M_W^{-1}(a,b)=(b+M_h(a),a).$$

The first formula follows by expanding $x(a+bx)$ and the second by
substitution in the first. Addition is coordinatewise XOR. Thus
$M_W$ swaps the halves and adds $M_h$ of the high half into the high
half. Iterating the identity gives a particularly simple program.
Start with the last bit alone in its original position and zeros
elsewhere. For each $d=2,4,\ldots,W$ swap the two halves of the
length-$d$ suffix **of the input**, extend by leading zeros and XOR
into the result. The identity at width one and the preceding
recurrence prove the formula by induction on $\log_2 W$.

The combined chart with ground width $t$ and extension degree $n$
has $tn$ bits. At extension degree one use the ground chart, including
its generator. Each further step again splits coordinates into the
same two halves. Induction therefore gives the same generator action
on the concatenated tape. A Lean proof should state this in terms
of serialized coordinates, avoiding any assumption that two field
types are definitionally equal.

## Arbitrary products

At width $W$ the coordinate basis vector $e_j$ is the product of the
generators of widths $2^{i+1}$ for the set bits $i$ of $j$. Indeed,
the low half gives the previous basis embedded in the extension,
and the high half gives that basis multiplied by the new generator.
For a generator of width $d$ embedded at a higher level,
multiplication acts on each consecutive block of $d$ bits by $M_d$.
This follows by applying the embedded scalar separately to the two
halves at every intervening quadratic step.

Consequently one can multiply $y$ by $e_j$ by visiting the set bits
of $j$ and applying those block operations. For a full product $zy$
take the XOR of $e_j y$ over set bits of $z$. Every loop uses only
indices and bit strings of polynomial size in $W$. This gives the
squarings in [Chart.power](CubicHP/TowerPowers.lean) as well as the
ground-field products for evaluation.

## Evaluating a form one leaf at a time

At a node of degree $2m$, [Chart.twice](CubicHP/DoubleForm.lean)
first divides by $x^{m-1}$. Apply the inverse generator operation
$m-1$ times to the entire current block and split it. The new argument
pair for both children is $(R^2+S^2,RS)$. Multiply a running factor
by $S$ when taking the low child and by $R$ when taking the high one.
Start at $(R,S)=(y,1)$ with factor one, where $y$ is the port element.
The degree-one form returns its sole ground coefficient. Multiply
that coefficient by the factor.

Sum these contributions over all $n$ leaves, following the bits
of the leaf number from high to low. Splitting the sum at the
highest bit and factoring out $S$ or $R$ proves equivalence with
Chart.twice by induction. There is no division by a port value, so
this works at zero too. One traversal needs the current coefficient
block, the two arguments and the factor. The $n$ traversals, the
repeated inverse operations and all multiplications have polynomial
counts in $n,t$. At scale $s$ these parameters are $n=s^8$ and
$t=2s$. The requested port number is already available as a count.
The port and $20s$ evaluation blocks must use the exact coordinate
order of [Tower.flatten](CubicHP/TowerSymbol.lean) before zero padding.

## Test scope

[EmitTowerOps](EmitTowerOps.lean) compares the proposed bit operations
to literal field operations on all inputs at widths 1, 2, 4 and 8 for
the generator and its inverse. Products are exhaustive through width 4
and use four second operands per first operand at width 8. All 556
generator and inverse actions and 1,300 products agree.

[EmitTower](EmitTower.lean) produces the 336 complete small symbols
used by [the separate power-basis check](check_tower_codes.py). The
prototype compares every emitted symbol, including the three padding
bits in these examples. It intentionally skips the witness-word
records, which pertain to the alternative tester construction.
Agreement on these examples tests the proposed order of operations.
The [verified symbol program](SYMBOL_MACHINES.md) implements the
homogeneous evaluation on the machine model. It agrees on these examples
and discharges the last premise of the [final theorem](CERTIFICATE.md).

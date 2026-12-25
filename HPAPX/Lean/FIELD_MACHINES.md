# Polynomial-time arithmetic in the two binary field towers

The [ground](CubicHP/StackTowerLaws.lean) and extension encodings use
the actual [tower charts](CubicHP/TowerLevels.lean). All operations
below are uniform on varying depths. The programs are proved in the
[single-tape machine model](MACHINES.md). The auxiliary tapes encode
finite lists of booleans.

## A four-child computation

[Quad.compute](CubicHP/StackQuadCompute.lean) proves a general
recursion rule. A job has a level, an input tape, a correct answer
tape and four ordered children. At positive level each child's
level is one smaller. The child input length and answer length
are bounded by the corresponding parent input length. We require
uniform polynomial programs for these [local tasks](CubicHP/StackQuadJobs.lean).

* Given the input and positive level, produce the input of any
  specified child.
* At level zero, compute the answer directly.
* Given the input, positive level and the four child answers,
  compute the parent answer.

Suppose the root has level $d$ and input length $N$, with programs
giving the root input, $d$ and $2^d$ in unary for the two counts.
The last provision is important. It bounds the required table lengths
by a polynomial in the original input size.

Number a node at depth $i$ by the $i$ base-four digits along its
path, with leading zeros. Its children have numbers $4j+t$ for
$t=0,1,2,3$. [Reconstruct a node](CubicHP/StackQuadRequest.lean) of
number $j$ from the root using a reverse fold. At counter $a$, the
state is the input of the node at depth $i-a$ and number
$\lfloor j/4^a\rfloor$. The next digit for the step from $a+1$ to
$a$ is $\lfloor j/4^a\rfloor\bmod4$. Successive division by four
computes the quotient without building the power. Every visited
input has length at most $N$.

[An answer layer](CubicHP/StackQuadRows.lean) lists the $4^i$ answers
at depth $i$. With $W=2^d$ its table representation occupies at most

$$2W^2+1+W^2(2N+1)$$

bits. This includes the unary row count and the delimiters of all
records. [Tabulate](CubicHP/StackQuadLayer.lean) the terminal layer
from its reconstructed inputs. Work up the tree, reconstructing
each parent input and reading its four child answers at their
specified indices. One reverse fold over the layers leaves the
singleton root answer. This argument avoids any assumption that
unbounded recursion preserves polynomial time.

## The coordinates and their actions

[The coordinate calculation](CubicHP/StackTowerPairs.lean) uses
Chart.combine literally. For $z=a+bx$, serialization in the doubled
chart is the serialization of $a$ followed by that of $b$. The
generator satisfies $x^2=1+cx$ with $c$ the previous generator.
Let $M$ be multiplication by $c$ in the smaller field. Direct
expansion and cancellation of the nonzero $x$ give

$$x(a,b)=(b,a+M(b)),\qquad x^{-1}(a,b)=(b+M(a),a).$$

Start at the binary field with the one-bit encoding specified by
Tower.labeling. Addition on serialized tapes is [coordinatewise
XOR](CubicHP/StackTowerZip.lean). The [shift](CubicHP/StackTowerShift.lean)
at depth zero is the identity. A positive-depth shift recursively
shifts the high half, then uses the first formula above.
[Its job](CubicHP/StackTowerShiftJobs.lean) has four identical children
and reads just the first answer. Its level is the depth and its
input has exactly $2^d$ bits. [The inverse](CubicHP/StackTowerActions.lean)
uses the second formula, applying the forward shift to the low half.

## General products

For two pairs $(a,b)$ and $(u,v)$ form the four child products
$au,av,bu,bv$ in that order. By the quadratic relation the correct
answer is

$$(au+bv,\;av+bu+M(bv)).$$

[The algorithm](CubicHP/StackTowerProduct.lean) uses bitwise AND at
width one and applies this equation recursively at greater widths.
[The job input](CubicHP/StackTowerOperands.lean) is a serialized pair
of $2^d$-bit tapes of total encoded length $3\cdot2^d+1$.
Its four child inputs have half-width operands and its answer has
length $2^d$. The previously proved generator program supplies
the action on $bv$ in the combine step. Thus [BinaryTower.multiply](CubicHP/StackTowerMultiply.lean)
follows from the four-child rule.

[Encodes](CubicHP/StackTowerEncoding.lean) expresses the exact length,
zero, one, addition, generator, inverse generator and product laws.
All hold by finite reduction in the binary field. The split
calculation and the displayed equations prove [all the laws at
the next layer](CubicHP/StackTowerEncodingStep.lean). The proof also
transports the laws across the equality $2^d+2^d=2^{d+1}$ in the
chart definition. [Two inductions](CubicHP/StackTowerLaws.lean) give
the laws for a ground field of width $2^i$ and its extension of
degree $2^j$, the latter on the concatenated $2^{i+j}$ bits.
No equality between differently constructed field types is required.

## Powers and adjustment

[Repeat](CubicHP/StackTowerRepeat.lean) a length-preserving operation
with a unary iteration count, retaining one fixed-width tape.
[BinaryTower.powerFast](CubicHP/StackTowerIterates.lean) identifies
repeated squaring with Chart.power. Repeating the inverse generator
operation $m-1$ times on a doubled element computes division by
$x^{m-1}$. Splitting the resulting tape into halves gives precisely
the two coordinates of Chart.adjust used by the [homogeneous
expression](HOMOGENEOUS.md).

## Independent checks

[EmitTowerBits](EmitTowerBits.lean) exports the binary operations
and complete product layers. [The checker](check_tower_bits.py)
uses the earlier [basis-monomial algorithm](TOWER_PATH.md) and
generator suffix swaps. It enumerates children left to right,
independently of the quotient-based path calculation. All products
through width eight are checked, with further samples at 16, 32
and 64 bits. The checks cover 65,896 products, 2,392 loop outputs
and 14,558 indexed answers in 56 full layers. Five deliberate
corruptions are detected. The earlier [direct field tests](EmitTowerOps.lean)
compare the independent algorithm against the actual Mathlib objects.

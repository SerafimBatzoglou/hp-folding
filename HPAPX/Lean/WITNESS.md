# Recovering the witness bits

[Witness.from_tests](CubicHP/WitnessReduction.lean) supplies the code
required by the [tester reduction](TESTER.md). The construction here
protects a source witness. The [local labels](CODING.md) protecting the
HP word are a separate use of finite fields.

## Concatenated code

For $d>0$ bits set $k=\lceil\log_2(4d)\rceil$ and $q=2^k$. Then
$4d\le q<8d$. Fix a field with $q$ elements and any bijection between
its elements and the $k$-bit strings. Represent the source bits by
coefficients $0,1$ of a polynomial $P$ of degree less than $d$, with
the zero polynomial allowed. Evaluate at every field element. For each
value with label $x$, emit the vector of all $q$ binary dot products
$\langle x,z\rangle$ in order of $z$. The [length](CubicHP/WitnessCode.lean)
is $q^2<64d^2$.

For distinct $x,x'$ toggle a coordinate of $z$ on which the labels
differ. This involution exchanges agreements and disagreements, so the
[inner codewords](CubicHP/InnerCode.lean) are at distance exactly $q/2$.
The [decoder](CubicHP/Nearest.lean) scans every label for a nearest
word. Even in a tie, if the decoded label differs from the sent one,
the triangle inequality charges at least $q/4$ bit errors to that block.
[Summing over the actual concatenation](CubicHP/BinaryBlocks.lean)
shows that fewer than $q^2/32$ changed bits give at most
$e=\lfloor q/8\rfloor$ erroneous symbols. In particular $d+2e\le q$.

## Two linear systems

Let the received symbols be $y(a)$. At the first step solve for the
$d+e$ coefficients of $N$ and the lower $e$ coefficients of a monic
polynomial $E$ of degree $e$. For every field element $a$ the row is
$$
\sum_{j<d+e}a^j N_j-y(a)\sum_{j<e}a^j E_j = a^e y(a).
$$
This includes $e=0$, when $E=1$. If $S$ is the actual set of symbol
errors, $E=X^{e-|S|}\prod_{a\in S}(X-a)$ and $N=EP$ give
[a solution](CubicHP/Locator.lean). The algorithm never receives $S$.
For *any* solution, $N-EP$ vanishes on at least $q-e$ points and has
degree less than $d+e\le q-e$. Therefore [the product is exact](CubicHP/Reconstruct.lean).
This argument does not require uniqueness of the locator itself.

The [first solve](CubicHP/SolveLocator.lean) supplies the coefficients
of $E,N$. To avoid a separate polynomial division algorithm, perform
[a second solve](CubicHP/SolveProduct.lean) for $d$ coefficients $v_j$,
using the equations
$$
E(a)\sum_{j<d}a^j v_j=N(a)
$$
at every field element. The coefficients of $P$ give consistency.
Equality at all $q$ points implies equality as polynomials by the same
degree bound. Cancellation of the nonzero $E$ gives exactly $P$.
[Reading zero as 0 and nonzero as 1](CubicHP/FieldCodec.lean) now
returns every bit correctly.

## Deterministic elimination

[Linear.solves](CubicHP/Eliminate.lean) works for any consistent system
over a field with decidable equality, using a supplied ordering of the
columns. Maintain that the rows have zero coefficients outside the
remaining columns. With no columns the zero vector works by consistency.
If no row has a nonzero coefficient at the next column $i$, skip it.
Otherwise take the first such row $p$ and replace each row $r$ by
$p_i r-r_i p$, including the right hand sides. All new rows vanish at
$i$ and the original solution still satisfies them.

Recursively solve this system to get $x$. Add
$(p_{\mathrm{rhs}}-p\cdot x)/p_i$ to coordinate $i$. This preserves
the reduced equations and satisfies the pivot. Since $p_i\ne0$,
[cancellation](CubicHP/LinearRow.lean) recovers every original equation.
No solution oracle is used. The code stores the row arrays, recursive
solutions and inner search winners before reading individual coordinates.
This matters for execution because a function returning a function can
repeat its entire calculation at every lookup.

## Recognition and scope

[Witness.verify_iff](CubicHP/Recognize.lean) decodes a proposed bit
string, unpacks the result, checks the source threshold, and requires
the re-encoding to agree exactly with the proposed string. Passing
implies that the decoded witness itself certifies membership. Conversely
an exact encoding of a passing witness decodes correctly, since the
length is positive. In particular the recognition proof needs no
behavioral assumption about elimination on inconsistent systems.

[Witness.fieldCodec](CubicHP/FieldCodec.lean) is executable given
field operations and a bijective binary labeling. The general
[instantiation](CubicHP/WitnessCode.lean) chooses a Galois field and
labeling noncomputably. The [tower instantiation](HOMOGENEOUS.md)
now implements the field and labels explicitly with a quartic length
bound. It uses the same correction theorem. Time bounds, assignment
testing and circuit simulation remain open.

[TestWitness](TestWitness.lean) computes the binary block independently
by extracting the three digits of each index and compares the decoded
bits on all eight labels with zero or one flipped position. It separately
tests both linear solves over the prime field of size 11. For each
three-bit message it generates quadratic values directly and adds
errors of 3 and 4 at an unordered pair of indices with repetition,
using 11 as a sentinel for no change. This yields 72 inner checks
and 624 outer checks. These fixtures exercise the algorithms separately.
The [tower regression](EmitTower.lean) also tests concatenation over binary extension fields.

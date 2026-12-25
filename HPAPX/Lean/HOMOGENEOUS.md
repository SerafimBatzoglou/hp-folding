# A uniform implementation of the two field codes

[Tower.guarantee](CubicHP/ExplicitReduction.lean) replaces the field and
label choices in the conditional reduction by specific functions.
It names the word, the solution decoder and the Boolean verifier.
All three are Lean definitions with executable bodies. The theorem
still needs finite-alphabet assignment tests for the verifier, a source
approximation and a candidate length bound. The [final proof](CERTIFICATE.md) uses direct
amplification and the [certified packet symbol](SYMBOL_MACHINES.md).
The alternative witness verifier in this note has no machine proof here.

## The quadratic field step

Use the condition on $c$ from [the modulus note](TOWER.md). In a field $K$
of characteristic two let $c\ne0$ and suppose neither $c$ nor $c^{-1}$
equals $z^2+z$ for any $z\in K$. The element $1$ works over the binary
field. If $r^2=1+cr$ then $z=(r+1)/c$ satisfies $z^2+z=c^{-1}$, a
contradiction. Thus adjoining $x$ with $x^2=1+cx$ gives a field.
[QuadraticStep](CubicHP/QuadraticStep.lean) uses the pair representation
of Mathlib's quadratic algebra. The inverse of $x$ is $x+c$.

For $z=a+bx$ the coefficient of $x$ in $z^2+z$ is $cb^2+b$. Its being
one would give $(cb)^2+cb=c$, again impossible. Both $x$ and $x^{-1}$
have coefficient one. Hence the new distinguished element $x$ satisfies
the same condition. Splitting binary coordinates into two consecutive
halves specifies an order on the field elements at every level.

## Direct polynomial evaluation

The [earlier power table theorem](CubicHP/PowerTable.lean) only needs
an injective assignment of extension elements to input strings, together
with low-degree polynomials specializing to their successive squares.
We can evaluate these polynomials without computing a minimal polynomial
or dividing polynomials.

At degree $n$ over a starting field $F$, maintain an extension $E$ with
a distinguished suitable element $c$ and coordinates in $F^n$. For each
$z\in E$ maintain a homogeneous expression $P_z(R,S)$ over $F$ of
degree $n-1$, allowing zero. In any field containing $E$ require
$$
 P_z(bc,b)=b^{n-1}z .
$$
Here and below embeddings are implicit. At $n=1$ take $E=F$ and
$P_z=z$. To double, adjoin $x$ as above. For $z$ in the new field split
$$
 z/x^{n-1}=a+dx,\qquad a,d\in E.
$$
Define
$$
 P'_z(R,S) = S P_a(R^2+S^2,RS)+R P_d(R^2+S^2,RS).
$$
The new degree bound is $1+2(n-1)=2n-1$. At $(R,S)=(bx,b)$ the
arguments of both old expressions become $(b^2xc,b^2x)$ since
$x^2+1=cx$. The result is
$$
 b (b^2x)^{n-1}(a+xd)=b^{2n-1}z .
$$
This calculation is valid for $b=0$ too. The only division in the
recursion is by a power of the nonzero generator. In particular
evaluating at an arbitrary port $(R,S)=(y,1)$ also handles $y=0$.

[TowerChart](CubicHP/TowerChart.lean) packages this invariant.
[DoubleForm](CubicHP/DoubleForm.lean) proves a degree bound for
polynomial arguments of any bounded degree and proves that the
evaluation commutes with ring homomorphisms.
[FormValue](CubicHP/FormValue.lean) verifies specialization and constructs
all levels by recursion. In [TowerPowers](CubicHP/TowerPowers.lean)
the same expression runs over $F$ for actual evaluation and over
$F[X]$ to give the polynomial $P_z(X,1)$ in the proof. Evaluation at
the distinguished element returns $z$. This establishes the power
table contract without an additional irreducibility hypothesis.

## Local symbols and witness recovery

[TowerSymbol](CubicHP/TowerSymbol.lean) identifies the input bits with
$0,1$ in the extension coordinates, an injective map. Starting at
this element it squares repeatedly, evaluates each result at the port
and emits the port bits followed by the evaluation bits and zeros.
[TowerLevels](CubicHP/TowerLevels.lean) supplies the field and labels.
For $r=2^a$, at level $i$ the current scale is $2^{a2^i}$. The field
width in bits is twice that scale and the extension degree is the scale
to the eighth power. Both are powers of two, so this gives the
[actual family](CubicHP/TowerFamily.lean) at every level used by
the reduction. The collision bound is unchanged.

For $d>0$ witness bits let $w=\lceil\log_2(4d)\rceil$ and round $w$
up to a power of two $t$. Now $w\le t\le 2w$. Thus $4d\le q=2^t<(8d)^2$.
The [explicit codec](CubicHP/TowerWitness.lean) has length
$q^2<(8d)^4$ with the same strict $1/32$ correction radius and exact
recognition test. This version trades a larger polynomial bound for a
common field implementation. The [quadratic length bound](WITNESS.md)
still holds for the original mathematical construction.

[ExplicitSource](CubicHP/ExplicitSource.lean) builds the actual threshold
graphs and decoders with the new predicate and the [certified expander
family](EXPANDERS.md). The transfer now has no existential quantifier
over label maps.

## Separate implementation checks

[EmitTower](EmitTower.lean) evaluates 336 complete symbols using ground
widths 2, 4 and 8 with extension degrees 2 and 4. The tests include
zero ports and three padding bits. [check_tower_codes.py](check_tower_codes.py)
multiplies binary integers in the iterated quadratic extension. It
forms the matrix of powers of the last generator in the field basis
and solves for the coefficients by binary Gaussian elimination. This
avoids relying on the homogeneous evaluation recurrence. Each emitted
symbol agrees bit for bit. For the two complete port sets the checker
tests every nonempty subset of inputs of allowed size, a total of
2,531 image inequalities.

The same run emits the full concatenated witness strings for all 14
messages of length one, two or three. Python computes their evaluations
with Horner's rule and inner bits by parity. Lean also tries three cyclic
starts for a burst of $\lfloor(q^2-1)/32\rfloor$ errors on each message,
including a wraparound case. All 42 decoding trials passed. The burst
length is zero for the two one-bit messages and seven otherwise. These
are regression checks on small inputs. The range of the theorem itself
is unrestricted.

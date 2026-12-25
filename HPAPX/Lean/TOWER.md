# Explicit moduli for the deterministic coding algorithm

This is a proposed replacement for the trace search and minimal-polynomial
computation in [LOCAL_CODES](../LOCAL_CODES.md). The mathematical argument
below and a [finite arithmetic check](check_tower.py) are available.
**The [uniform Lean implementation](HOMOGENEOUS.md) now uses the
quadratic step below with direct homogeneous evaluation.** It bypasses
the proposed modulus. The separate
[Lean existence proof](CubicHP/FiniteMaps.lean) does not depend on it.

## A quadratic step

Over a field $K$ of characteristic two, call $c$ suitable if $c\ne0$
and neither $c$ nor $c^{-1}$ has the form $z^2+z$ in $K$.
In the binary field $1$ is suitable.

For such a $c$, the polynomial $X^2+cX+1$ is irreducible. Indeed,
if $x$ were a root in $K$, put $z=x/c$. Then $z^2+z=c^{-2}$, so
$z+c^{-1}$ would have square plus itself equal to $c^{-1}$.

For either root $\alpha$ in the quadratic extension,
$\alpha+\alpha^{-1}=c$. The element $\alpha$ is suitable there.
To see this, write any $z$ in the extension as $a+b\alpha$. The
coefficient of $\alpha$ in $z^2+z$ is $cb^2+b$. Both $\alpha$ and
$\alpha^{-1}=\alpha+c$ have coefficient one. Thus either forbidden
equality would imply $(cb)^2+cb=c$, contradicting suitability in $K$.
The nonzero condition follows from the constant term one.

## A modulus in the original field

Set $A_0=X$, $B_0=1$ and compute over the binary field
$$
 A_{j+1}=A_j^2+B_j^2,\qquad B_{j+1}=A_jB_j.
$$
For every $h\ge0$ the polynomial $P_h(c)=A_h+cB_h$ is monic
irreducible over $K$ of degree $2^h$.

Indeed $A_j,B_j$ are monic of degrees $2^j,2^j-1$ by induction.
Build $h$ quadratic steps in an extension tower, starting at
$\alpha_0=c$ and adjoining $\alpha_{i+1}$ as a root with parameter
$\alpha_i$. The preceding argument applies at every step. The last
root generates the entire tower over $K$ because every preceding
element is recovered by $x\mapsto x+x^{-1}$. The degree of the last
element over $K$ is exactly $2^h$ by multiplication of extension degrees.

For $0\le j\le h$, $B_j(\alpha_h)\ne0$ and
$A_j(\alpha_h)/B_j(\alpha_h)=\alpha_{h-j}$. This starts with denominator
one. The old ratio is nonzero, hence both old numerator and denominator
are nonzero. Their product is the next denominator, and the new ratio
is the old ratio plus its inverse. This proves the claim inductively.
Thus $\alpha_h$ is a root of $P_h(c)$, whose degree equals that of its
minimal polynomial. Both are monic, proving the assertion. All roots
are suitable in their own simple extension, by transporting the preceding
calculation along the isomorphism fixing $K$ and sending $\alpha_h$ to
the specified root.

## Applying this to the encoder

In the manuscript $t=\log_2 q$ and $u$ are powers of two. Use the field
$F=\mathbb F_2[X]/P_{\log_2 t}(1)$ with distinguished element $c$ the
class of $X$. It is suitable by the preceding proof, including $t=1$.
For the modulus required by [the polynomial image theorem](CubicHP/PolynomialCode.lean)
use $P_{\log_2 u}(c)$ over $F$. Port numbers encode the $t$ binary
coefficients in the power basis of $F$. Concatenate the port bits and
the $k$ encoded evaluations, then pad with zeros. This is injective.

Constructing each pair $A_j,B_j$ by elementary binary polynomial
multiplication takes quadratic time in its degree, and the sum over the
doubling degrees is quadratic in the final degree. The second modulus
uses only the fixed coefficients $0,1,c,1+c$. Field multiplication and
monic reduction by schoolbook algorithms are polynomial in $t$ and $u$.
The $k$ rounds square and reduce after each step. These are algorithmic
estimates to be formalized, including the representation of coefficient
arrays and conversion to the bit strings read by the graph compiler.

The finite check tests binary irreducibility through degree 1024, using
the power-of-two case of the Frobenius test. It then works over a
different presentation of the field of size 16, tests all four roots
of the generated binary quartic, and uses trial division for extension
degrees 1, 2 and 4. Substituting $1$ for a suitable element in this
larger field would give a reducible quadratic, which the test detects.

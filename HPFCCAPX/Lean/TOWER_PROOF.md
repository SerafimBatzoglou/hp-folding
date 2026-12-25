# Explicit fields and the packet encoder

[Tape.encode](FccHP/TapeEncoder.lean) produces every packet of every vertex. [Tape.packing](FccHP/TapePacking.lean) gives the unrestricted packing estimate with that code, and [Tripartite.reduction_word](FccHP/ReductionWord.lean) uses it for both realization and decoding. All family theorems through the protected verifier now keep that same choice. The older existence proof by a primitive element remains available independently.

This implementation uses a special tower in place of the trace search and minimal-polynomial computation in [LOCAL_CODES](../../HPAPX/LOCAL_CODES.md). The expansion argument, field sizes, packet layout and bounds are unchanged.

## Constructing a seed at each level

In a characteristic-two field $K$ maintain a nonzero $c$ such that neither $c$ nor $1/c$ has the form $x^2+x$. Initially take $c=1$ in the binary field. Adjoin $\omega$ with
\[
 \omega^2=1+c\omega.
\]
There is no solution $r$ in $K$, since $(r+1)/c$ would solve $x^2+x=1/c$. Use Mathlib's quadratic algebra, with elements represented by the two coordinates of $a+b\omega$. Multiplication replaces $\omega^2$ according to the displayed equation. Number the pairs by quotient and remainder in the preceding field size.

Now $\omega^{-1}=c+\omega$. Both $\omega$ and $\omega^{-1}$ have second coordinate one. If $z=a+b\omega$ and $z^2+z$ has that coordinate, then $cb^2+b=1$. Multiplying by $c$ gives $(cb)^2+cb=c$, a contradiction. Thus $\omega$ is a seed at the next level. This proves [the invariant](FccHP/TowerStep.lean) without scanning the field. [Tower.ground](FccHP/TowerGround.lean) supplies a field of size $2^{2^j}$ and an explicit numbering in both directions for every $j$.

## A modulus without a primitive-element search

Start with $(A_0,B_0)=(X,1)$ and iterate
\[
 (A_{j+1},B_{j+1})=(A_j^2+B_j^2,A_jB_j).
\]
Both entries are monic, of degrees $2^j$ and $2^j-1$. Therefore $P_{c,j}=A_j+cB_j$ is monic of degree $2^j$. We claim it is irreducible for every seed. The linear base case is immediate. At the next level, over the quadratic extension just constructed,
\[
 P_{c,j+1}=P_{\omega,j} P_{\omega^{-1},j}
\]
by the sum and product identities for the two roots. By induction both factors are irreducible. The first is not defined over $K$, since at the leading index of $B_j$ its coefficient has second coordinate one.

For clarity, take any factorization into monic factors over $K$. Over the extension the prime $P_{\omega,j}$ divides one of the two factors. Cancel it. The remaining product is the irreducible $P_{\omega^{-1},j}$. Either the other factor is a unit or the factor containing $P_{\omega,j}$ equals that polynomial, by monicity. The latter possibility contradicts the coefficient calculation. This proves [descent](FccHP/TowerFactors.lean) and [irreducibility](FccHP/TowerIrreducible.lean).

At rate $s=2^j$, [Tower.stage](FccHP/TowerStage.lean) takes the ground field at level $j+1$ and the modulus with index $8j$. The field has size $2^{2s}$ and the modulus has degree $s^8$, exactly as required.

## From coefficients to bits

Little-endian coefficient lists implement addition, scalar multiplication, convolution and Horner evaluation. The initial list contains the input bits. Compute each subsequent representative by squaring the previous list and reducing modulo the monic modulus of degree $n$. Process high coefficients first. If $f$ is the current reduced polynomial, the next input coefficient $a$ gives $a+Xf$ of degree at most $n$. Subtract its coefficient at $n$ times the modulus and keep the low $n$ entries. [Tape.trim_eq and Tape.same](FccHP/TapeReduction.lean) show the dropped coefficients vanish and the residue is unchanged. [Tape.reps_eq](FccHP/TapePowers.lean) identifies each reduced list with the mathematical representative by uniqueness below degree $n$. Evaluation and packing then give equality of every output bit with the field expansion.

Run `python3 -B tower_check.py`. A Python check using integer indices and a different multiplication formula compares 4,372 field calculations. It independently constructs the 20 moduli by the substitution $X\mapsto X+1/X$ followed by clearing denominators, then compares 200 reduced columns using long division. The largest tested ground field has 256 elements. These tests exercise the arithmetic on small sizes. The proof is uniform. The machine-level running time for the explicit program is still an obligation.

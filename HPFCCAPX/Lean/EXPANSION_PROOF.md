# Finite-field expansion and the graph decoder

[Tripartite.graph_packing](FccHP/GraphPacking.lean) discharges the naming and expansion assumptions in the [local code proof](CODE_PROOF.md). The result applies to the three indexed edge arrays with $g$ rows each, vertex identifiers in $\{0,\ldots,n-1\}$, and at most $D$ occurrences of any identifier across the $6g$ endpoint streams. Use distinct identifiers across parts when applying a maximum degree bound. The triangle packing uses edge IDs. Simple graphs are a special case.

For every power of two $r\ge4096$, there are a packet count $P$ and an encoding of the vertices that determine one binary word **before** any fold is chosen. They obey
$$
2^{2r}\le P\le \max(2^{2r},n).
$$
For every unrestricted fold of this word the decoder returns an edge-disjoint packing. For every $R\ge 10^{12}F$, $T\ge100R$, the size $m$ it returns satisfies
$$
(g-m)P\,2^r \le 3(b\,2^r+192DgP)
$$
for some $b$ satisfying the exact [Family.Loss](FccHP/MatchBound.lean) inequalities on that fold. Here $F$ is the compiled packet radius. The [matching proof](WHOLE_WORD.md) explains the geometric loss term. The scales occur only in the bound. The theorem includes explicit upper bounds for word length and H count.

## Expansion of the symbols

We give the binary-mask argument of [LOCAL_CODES](../../HPAPX/LOCAL_CODES.md) using a Vandermonde determinant. A field $K$ of size $q$ comes with a numbering of its elements. Let $E$ be monic irreducible of degree $u>0$ over $K$. Interpret each binary input as $f(X)$ of degree below $u$ by using its bits as coefficients in increasing order. Define $f_0=f$ and $f_{i+1}$ by squaring $f_i$ and taking the remainder modulo $E$. The output at port $y\in K$ is
$$
(y,f_0(y),\ldots,f_{k-1}(y)).
$$

Take any $a\le 2^k$ distinct inputs. Form a square matrix $M$ with one row per input and columns $j=0,\ldots,a-1$. Its entry in row $f$, column $j$, is the product of the $f_i$ for which bit $i$ of $j$ is set. In particular, column zero is one. Every entry has degree at most $d=k(u-1)$.

In $K[X]/(E)$, the [representatives](FccHP/PowerRep.lean) reduce to the powers of the residue of $f$ with exponents $2^i$. Thus the [binary masks](FccHP/BinaryMask.lean) reduce to the powers with exponents $j$. Distinct inputs have distinct residues since the difference of their polynomials is nonzero of degree below $u$. The resulting Vandermonde determinant is nonzero. The determinant commutes with reduction, so the determinant over $K[X]$ is nonzero as well. [Specialize](FccHP/Specialize.lean) deduces injectivity of multiplication by $M$ over this domain. No division by a common power of $E$ is needed.

Let $S$ be the set of distinct output tuples from all $aq$ positions. The desired inequality is trivial when $q\le d$. Otherwise let $p$ vary over vectors of $a$ polynomials each with $q-d$ coefficients. Map $p$ to a function on $S$ by sending each tuple $(y,z_0,\ldots,z_{k-1})$ to
$$
\sum_{j=0}^{a-1} p_j(y) \prod_{i\text{ set in }j} z_i .
$$
At every position this is exactly the evaluation of the corresponding entry of $Mp$ at $y$. A tuple repeated many times needs just one value. Equal functions therefore imply equality of every row of the products at all $q$ field points. The degrees are strictly below $q$, so the products agree identically. Injectivity then recovers the original arrays of coefficients. [RecoverArray](FccHP/RecoverArray.lean) and [OutputCount](FccHP/OutputCount.lean) prove this step. Counting functions gives
$$
q^{a(q-d)}\le q^{|S|},\qquad |S|\ge a(q-k(u-1)).
$$
The exact finite-set theorem is [Coding.pv_image](FccHP/PVExpansion.lean).

## Encoding and size

Put $s_0=r$, $s_{i+1}=s_i^2$. At the step from level $i+1$ to $i$ take $u=s_i^8$, $q=2^{2s_i}$ and $k=20s_i$. [FieldBits](FccHP/FieldBits.lean) writes the port first and each output value in order as a little-endian field index, followed by zero padding to $s_i^4$ bits. It proves injectivity by reading each bit back. The inequalities $(k+1)2s_i\le s_i^4$ and $k(u-1)2^{s_i}\le q$ give the required capacity and fractional loss. [Stage.expands](FccHP/PVStage.lean) and Coding.rules_expand apply this at all levels.

Choose the least positive height $h$ with $n\le2^{s_h^4}$. Assign roots their binary IDs at this width. [CodeHeight](FccHP/CodeHeight.lean) proves $h\le n+1$ and $s_h^4\le\max(r^8,n^2)$. The first level has $2^{2r}$ packets. Above the first level, minimality gives $2^{s_{h-1}^4}<n$. The packet count is at most $2^{3s_{h-1}}\le 2^{s_{h-1}^4}$. Thus the asserted upper and lower bounds hold even when the first level suffices.

For any chosen sequence of valid stages, Tripartite.numbered_packing applies to the actual compiled word. [Tripartite.numbered_length](FccHP/GraphLength.lean) gives length at most $C(r)(n+g+1)^2$, with the explicit coefficient wordCoeff accounting for every spacer. This follows by bounding $P$ by $2^{2r}(n+g+1)$ and using the strand count and visit limit. The coefficient can be enormous. The bound concerns polynomial growth at fixed $r$.

## Existence, computation and independent checks

[PVExistence](FccHP/PVExistence.lean) constructs a proof of existence at each level from finite fields, a primitive element in an extension of degree $u$ and its minimal polynomial. Classical choice provides a sequence of stages. This suffices to prove graph_packing. The field numbering and the polynomial operations in this specification are noncomputable in Lean. The [executable encoder](TOWER_PROOF.md) supplies the stages and evaluates the same rule in the reduction, with the mathematical specification used in the correctness proof. The [converse construction](FINITE_PROOF.md) is proved. [PolyCost.encoder](POLYNOMIAL_TIME_PROOF.md) proves the machine time bound for the implemented construction.

Run `python3 -B expansion_check.py` to test the arithmetic on small fields. The independent implementation uses XOR, explicit monic polynomial division and trial factors. It compares binary masks with direct powers, unpacks the stored symbols and checks every eligible subset in six parameter choices over fields of sizes 8, 16 and 32. Of 68,499 subsets, 2,685 have actual collisions. All meet the bound. Omitting the port causes the singleton zero input to violate the bound in every case. These are diagnostic tests on reduced sizes. The general theorem uses no test data.

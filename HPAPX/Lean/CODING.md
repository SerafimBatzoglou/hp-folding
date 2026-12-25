# Local decoding under changing neighbors

This is the accounting argument in [the coding chapter](../LOCAL_CODES.md).
The geometric part uses a tighter count than the manuscript. The [polynomial expansion proof](#the-polynomial-image-theorem)
below discharges the mathematical inequality. The deterministic time
bound for the field construction is still open.

## Distinct symbols and repeated occurrences

Write $q$ for the number of ports and $D$ for the inverse allowed fractional
loss. The condition [Expands](CubicHP/Collision.lean) on the encoding
$\gamma$ says that for every set of $a$ distinct input symbols up to a size
limit, the loss from the $aq$ input-port pairs to their image is at most
$aq/D$. The actual Lean statement clears the denominator.

Count all pairs having a competitor with a different key and the same output.
A fiber of size one contributes nothing. A fiber of size $b\ge2$
contributes $b\le2(b-1)$. Thus the count is at most $2aq/D$, even for
many simultaneous collisions. Repeated occurrences of one input in the
list may have different positions in the fold. For each fixed port there
are at most $\Delta$ copies of a key if the input multiplicity is at most
$\Delta$. [Expands.lift](CubicHP/Lift.lean) therefore bounds any subset
of affected children by $2\Delta nq/D$ for a list of $n$ parents.

## All translates of a box

For the descent from scale $S$, start with the full set of good parents.
[Delete a child](CubicHP/NearCollision.lean) if its output equals the
output of a different symbol-port key at parent distance at most $S$.
All comparisons use the same set of parents.
This includes collisions between ports of one parent.
Identical keys at different occurrences do not by themselves cause a deletion.

For the proof only, take every lattice center within $2S$ of any good
parent. In its radius-$2S$ list, count deletions with parent within
radius $S$ of the center. The competitor is always in the larger list.
The list has diameter at most $4S$ and at most $2(4S+1)^3$ occurrences
because there are at most two occurrences per site. The induction
invariant identifies the vertex and address of every repeated symbol
in the list. The degree bound now gives the required multiplicity.

Each deleted child is counted at exactly $(2S+1)^3$ centers. Each
parent occurs in exactly $(4S+1)^3$ lists. These are finite sums over
a union of boxes, so there is no boundary loss. By
[double_count](CubicHP/BoxCount.lean) the ratio is at most eight,
giving at most $16\Delta nq/D$ deletions over $n$ good parents. This
uses a larger list size bound than the 27-cube argument in the manuscript.
There is no need to enumerate the boxes in the solution decoder.

## Propagation and loss

Let $T$ be the child's scale and $R$ a bound on parent-child distance.
If $4T+2R\le S$, two surviving children at distance at most $4T$
have parents within $S$. Equality of their outputs forces equality of
both the parent symbol and the port. The parent invariant then identifies
the original vertex and parent address, which proves the
[child invariant](CubicHP/Separation.lean).

For [Certified.step](CubicHP/Budget.lean) suppose there are $n$ parents
including $a$ good ones. The previous inverse loss parameter $E$ satisfies
$E\ge2D$ and $E(n-a)\le32\Delta n$. The inherited loss among children,
multiplied by $D$, is at most $16\Delta nq$. The new losses, also
multiplied by $D$, are at most $16\Delta aq$. Thus the total satisfies
the same invariant with $D$ and $nq$ in place of $E$ and $n$. This
includes all descendants of lost parents, with no independence assumption.

## From the roots to the word

At a fixed level with $n$ blocks per stream, [streams](CubicHP/Streams.lean)
enumerates both endpoints of each of the $g$ edges of each of the three
types. There are exactly $6gn$ occurrences. The tag is the vertex together
with the block index. Forgetting the block index is injective within each
tag, so the graph's degree bound controls the tag multiplicity. At each
site, keeping only the endpoint bit is injective on the occurrences with
that reference. This follows from injectivity of the actual physical
strand references and of multiplication by the positive block length.

A block $i$ with $q$ ports and $qL$ packets has child $iq+j$ at port
$j$, of length $L$. [Numbering](CubicHP/Numbering.lean) uses the inverse
quotient and remainder map when computing symbols. The first packet of
the child is $jL$ packets beyond the parent's first packet.
[Blocks](CubicHP/Blocks.lean) uses the word-level travel bound to obtain
the parent-child radius $2000KqL$. Transporting to the new numbering
preserves the count because this map is injective between lists of equal
size. Equality of the child tags follows from equality of the parent tags
and ports.

[Chain](CubicHP/Chain.lean) requires distinct root names on incident
vertices and an expanding map at each step, with its size and scale
inequalities. There is a single block at the root. No root is deleted.
Induction proves the invariant at every level, for any fold of the word.
When $L=1$, the block reference is precisely the packet reference. Taking
the complement of the good set gives the flags required by
[recovery](EXTRACTION.md#from-decoded-packets-to-actual-edge-disjoint-triangles).
The separation radius is four times the required one.

In particular [Chain.recovery](CubicHP/CodedRecovery.lean) gives an
edge-disjoint packing of size $T$ on every fold with deficit $d$ and

$$
D M(g-T) \le D\,10^{37} K^6(d+g) + 192 \Delta g M.
$$

Here $192=32\cdot6$ improves on the manuscript's $648$. At this stage the result assumes a chain with the required properties.
The score, word, references and solution decoder are the actual ones.

## Scale selection, labels and the actual encoder

[Scales](CubicHP/Scales.lean) indexes the parameters from zero. Write
$t_0=r$, $t_{i+1}=t_i^2$ and $b_i=t_i^4$. A label of width
$b_{i+1}=t_i^8$ expands into $q_i=2^{2t_i}$ labels of width $b_i$.
The new inverse loss parameter $D_i=2^{t_i}$ satisfies
$2D_i\le D_{i+1}$. The block lengths are $L_0=1$ and
$L_{i+1}=q_i L_i\le2^{3t_i}$, since $3t_i\le t_{i+1}$.
The radii are $S_0=2000K$ and $S_{i+1}=2^{5t_i}$.

Here are the checked numerical details, valid for all $r\ge4096$.

* For $t\ge r$, put $a=\lfloor t/10\rfloor$. Then
  $t\le16\cdot2^a$. By comparing exponents, $20t^9\le2^t$ and
  $4000(4+6t^4)\le2^t$. Also $2t(20t+1)\le t^4$, the bit capacity
  for one port and $20t$ field values.
* At $S=2^{5t}$ the [list bound](CubicHP/Exponential.lean) is
  $2(4S+1)^3\le2(8S)^3\le2^{20t}$. Thus the slightly larger boxes
  used in the incidence proof fit the same input bound as in the paper.
* [ScaleGap](CubicHP/ScaleGap.lean) proves
  $4S_i+4000K L_{i+1}\le S_{i+1}$. Each term is at most $2^{4t_i}$,
  including the base case.
* [ExpansionLoss](CubicHP/ExpansionLoss.lean) reduces the required
  fractional expansion to the image lower bound
  $a(q_i-20t_i(b_{i+1}-1))$ for $a\le2^{20t_i}$ inputs.
  Indeed $20t_i(b_{i+1}-1)\le20t_i^9\le2^{t_i}$.

[Height](CubicHP/Height.lean) uses the length-$6g$ endpoint list as an
upper bound on the number of distinct incident vertices. Starting at one,
the height search advances while the width does not exceed
$\lfloor\log_2(6g)\rfloor$, with the logarithm of zero defined as zero.
A bounded loop suffices since $t_i\ge i+1$. The result $H$ satisfies
$6g<2^{b_H}$. The chosen height can be larger than the minimum for
distinct vertices. It avoids computing a deduplicated list and preserves
the [size bounds](CubicHP/CodeSize.lean)
$$
 b_H\le r^8+\lfloor\log_2(6g)\rfloor^2,\qquad
 2^{2r}\le M=L_H\le 2^{2r}+6g.
$$
For $H=1$ the lengths are explicit. Otherwise the previous width did
not suffice, so $b_{H-1}\le\lfloor\log_2(6g)\rfloor$. Then
$b_H=b_{H-1}^2$ and $M\le 2^{3t_{H-1}}\le2^{b_{H-1}}\le6g$.

[Names](CubicHP/Names.lean) takes the bits of the first occurrence
index of each vertex. No information about a packing is used. Distinct
incident vertices have different indices, and the available width
represents every such index exactly. [Cascade](CubicHP/Cascade.lean)
computes all child labels in order and proves the tree hypotheses.
[CodedWord](CubicHP/CodedWord.lean) composes the resulting names with the
actual graph word and decoder. Its word length bound is quadratic in
$g$ for fixed $r$. This is an output size estimate. A deterministic
polynomial-time implementation of the expanding maps and a bit-level
runtime proof are outstanding.

The only hypothesis about the supplied maps in **Graph.coded_recovery**
is **Code.ImageBound**. There is no assumed hierarchy, neighborhood
separation, flag count or chosen root labeling. The following argument proves the existence of those maps.

## The polynomial image theorem

[PolynomialCode](CubicHP/PolynomialCode.lean) proves the binary-exponent
image theorem directly in Lean. The argument uses the same squarefree
products as the paper and replaces removal of a common polynomial factor
with specialization of a determinant. It uses no external expander theorem.

Let $F$ be a finite field and let $P\in F[X]$ be monic irreducible of
degree $u>0$. Assign the $q$ numbered ports distinct values in $F$.
Take $a\le2^k$ distinct binary strings of length $u$ and regard each as
a polynomial $f_i$ of degree below $u$ by reading bits as coefficients.
In $E=F[X]/(P)$ their residues $v_i$ are distinct. Otherwise $P$ would
divide a nonzero difference of smaller degree.
Define $f_{i0}=f_i$ and $f_{i,j+1}=f_{ij}^2\bmod P$. The
[degree and residue calculation](CubicHP/Residues.lean) gives degree
at most $u-1$ and residue $v_i^{2^j}$ for every representative.
At port $y$ the output is
$(y,f_{i0}(y),\ldots,f_{i,k-1}(y))$.

Form the $a$-by-$a$ matrix $M$ over $F[X]$ whose $(i,j)$ entry is
the product of the representatives in row $i$ selected by the set bits
of $j$, for $0\le j<a$. The empty product is one. The
[mask lemmas](CubicHP/Mask.lean) prove that every entry has degree
at most $k(u-1)$ and its residue is $v_i^j$. In particular the entire
matrix reduces to the Vandermonde matrix of the $v_i$. Its determinant
is nonzero in $E$, so the original determinant is nonzero in $F[X]$.
[Specialize](CubicHP/Specialize.lean) deduces that multiplying by $M$
is injective on polynomial vectors. This needs only the integral
domain property of the polynomial ring.

Write $b=q-k(u-1)$ and suppose $b>0$, the other case being immediate.
A vector $c$ of $a$ polynomials of degree below $b$ defines a scalar
function on the set $Y$ of **distinct** outputs. On $(y,z)$ compute
$$
  \sum_{j=0}^{a-1} c_j(y) \prod_{\ell:\,j_\ell=1} z_\ell .
$$
This uses only the output symbol. On a symbol from row $i$ the result
is $(Mc)_i(y)$. If two vectors define the same function, their
polynomial rows agree on all $q$ ports. Both have degree less than
$q$, so the rows coincide as polynomials. Injectivity of multiplication
by $M$ recovers the vector and hence all $ab$ coefficients. Thus
$|F|^{ab}\le |F|^{|Y|}$, proving $|Y|\ge ab$. This is formalized in
[FieldTests](CubicHP/FieldTests.lean), [ImageCount](CubicHP/ImageCount.lean)
and [PowerTable](CubicHP/PowerTable.lean). An injective binary encoding
of the tuple preserves its image size.

## What exists and what is executable

[FiniteMaps](CubicHP/FiniteMaps.lean) takes a field of size $2^t$ and a
finite extension of degree $u$. A generator of a power basis has a monic
irreducible minimal polynomial of degree $u$. Number the field by ports
and embed the tuples into $v$ bits using $t(k+1)\le v$. At each level
use the parameters above, with $t=2t_i$. The result is a family satisfying
the image inequality at every level. [CodeExistence](CubicHP/CodeExistence.lean)
chooses one family **before** quantifying over graphs and folds. Theorems
**Code.local_codes** and **Code.recovery_exists** give the flag count
and the packing bound without an assumed code or expansion premise.

The finite fields, minimal polynomial, port order and binary injection
in this existence proof use classical choice. The repeated reductions
are represented by mathematical polynomials. The code does not yet give
a verified polynomial-time implementation of these choices and operations.
The graph compiler, root labels, hierarchy and decoder are functions taking
the per-level maps as an argument. For a deterministic algorithm, implement
the maps and show that their output equals the polynomial formula up to an
injective encoding. Then use **padded_image** and **Graph.coded_recovery**
directly. They work for every such choice.

[The independent finite check](check_code.py) uses arithmetic over
$\mathbb F_{16}$ and explicit cubic and quartic moduli. It verifies
irreducibility by enumerating possible monic factors. For four parameter
pairs it enumerates all permitted input sets, counts distinct tuples, and
checks full rank of the coefficient evaluation matrix for one smallest
image at each set size. Dropping the port fails the bound already on
the zero polynomial alone. This is a diagnostic for the argument and
the interpretation of the symbol, separate from kernel verification.

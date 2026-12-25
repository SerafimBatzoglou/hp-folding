# Field arithmetic at an internal code level

[FieldTable.internal](FccHP/FieldTableInternal.lean) supplies polynomial-time arithmetic at any computed level $i<h$ of the actual code tree. The hypotheses are a computed population n, level i and port address, in unary. The conclusion includes indexed operations in the precise field Tower.fieldAt r i and the element produced by Tower.number for this address. It does not assume field operations on the underlying raw machine.

## Why full tables fit

Fix the scale r and a proof that it is large. At the internal level i the field order q is $2^{2^{d+1}}$, where $d=\log_2(\mathrm{rate}(r,i))$. By [Tower.arity_eq](FccHP/TowerStage.lean) this is exactly the branching factor. Thus
$$
q \le \mathrm{packets}(r,i+1)\le \mathrm{packets}(r,h)\le 2^{2r}+n.
$$
The first inequality uses the positive number of descendants at level i. [HeightCost.arityCost](FccHP/HeightCostRate.lean) computes q itself in polynomial time. The bound is only needed at internal levels. In particular, the number of possible binary parent symbols is never used as a loop bound.

## Exact table layout and transitions

[FieldTable.data](FccHP/FieldTableLayout.lean) contains the field order, the identifiers of zero, one and the marked element, and two row-major arrays for addition and multiplication, all in unary with one delimiter per field. At order Q the header length is at most $Q+1+3Q$ and each array uses at most $Q^3$ bits. [FieldTable.read](FccHP/FieldTableRead.lean) looks up a pair of identifiers x,y at $Qx+y$ inside the appropriate array. Conversely [Ops.write](FccHP/FieldTableWrite.lean) uses the proved operation costs to generate both arrays. The header accounts for the fact that the identifier of one need not itself be one.

Start from the fixed table of the two-element field. Suppose the current field has order Q and marker c. The next extension writes elements as $a+bX$ with $X^2=1+cX$. [The coordinate proof](FccHP/FieldTableCoordinates.lean) shows that the identifier is Q times the identifier of a plus that of b. Recover the two coordinates by quotient and remainder. Addition is componentwise and
$$
(a+bX)(d+eX)=(ad+be)+(ae+bd+cbe)X .
$$
All expressions on the right use the old tables. The new marker is $(0,1)$. [Ops.next](FccHP/FieldTableLift.lean) gives a fixed number of lookups per new entry, using the exact operations of the existing quadratic extension. Since the characteristic is two, a difference is also computed by addition.

[FieldTable.tower](FccHP/FieldTableTower.lean) applies that writer to the previous tape once per extension. Every intermediate field order is bounded by q. The uniform cap is therefore $q+1+3q+2q^3$ bits for the table state, in addition to the iteration wrapper's accounted header and retained input. The depth comes from the [height machines](PATH_TIME_PROOF.md). The terminal table supports repeated access without rebuilding all preceding levels recursively. The final cardinality cast between field and port numbering preserves the numerical ID.

## Checks and application

Run `python3 -B field_table_check.py`. It uses the independent recursive arithmetic in `tower_check.py`. It checks all 131,624 addition and multiplication entries across field orders 2, 4, 16 and 256, plus the complete unary tape through order 16. These are comparisons of concrete operations and layout. The variable-level runtime is certified in Lean.

This supplies arithmetic inside [PathCost.Stage](FccHP/PathCostRule.lean). The [polynomial calculation](POLYNOMIAL_TIME_PROOF.md) uses this result to complete Stage and the word compiler.

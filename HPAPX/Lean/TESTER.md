# From a distance guarantee to an HP approximation guarantee

[Constraint.from_tester](CubicHP/TesterReduction.lean) proves the
quantitative implication of [SOURCE, Section 1](../SOURCE.md) through
to a **single unrestricted HP word**. This is a conditional theorem.
There is no external theorem declared as an axiom. All inputs below
are arguments to the theorem. The kernel checks their use.
[Witness.from_tests](WITNESS.md) now supplies the codec and gives the
corresponding recognition theorem.

## Input contracts

Fix a source approximation bound $A$, rational requested ratio $u/v>1$
and the resulting threshold count $J=Av+1$. At each threshold use a
fixed witness length $d$ and an encoded length $t>0$, both allowed to
vary across the tests. A restoration function maps $d$ bits to a source
candidate. If the threshold has a witness, at least one restored
candidate must pass it.

* [Codec](CubicHP/Tester.lean) supplies encoding and decoding. For every
  $d$-bit input $b$, the decoder returns $b$ on any string at Hamming
  distance strictly less than $t/32$ from its encoding.
* [Tested](CubicHP/TesterSource.lean) requires an assignment tester for
  the relation accepting precisely encodings of passing candidates.
  It must have a nonempty list of $l$ Boolean tests of common arity
  $k$, on a set of bits with $t$ designated input positions. Acceptance
  must extend to simultaneous satisfaction of all tests. On a YES
  instance, for every bit assignment violating $z$ tests there must
  exist an accepted string at Hamming distance $d'$ from the designated
  positions with $l d'\le Rzt$. The theorem uses an integer $R$
  bounding the reciprocal rejection rate.
* [Edges.Local](CubicHP/LocalExpansion.lean) requires lists of edges
  between occurrences of each variable in the converted formula,
  with incident degree at most $D$. For every set $U$ containing at
  most half of a variable's occurrences, $|U|\le H|\partial U|$,
  where the boundary counts edges with exactly one endpoint in $U$.
  Here $H$ is an integer bound on inverse expansion.

The Boolean tester interface requires that any alphabet conversion,
padding to a common arity and preservation of designated bits be
justified. [Alphabet.converted](BINARY.md) now handles the mixed
alphabet and [Mix.family_ok](EXPANDERS.md) supplies the expanders.
The external assignment tester remains open. The witness code
here is distinct from the local label code used inside the HP word.

With $32Rz<l$ the distance guarantee implies $32d'<t$ by multiplying
through and cancelling $l>0$. Therefore decoding the designated bits
and applying restoration gives a passing candidate. The close string
is used only in the proof. No enumeration of accepted witnesses is
needed for [retrieve](CubicHP/TesterSource.lean).

## From predicates to three-literal clauses

For each test and each of its $2^k$ possible bit patterns $b$, create
a private sequence of $k+1$ Boolean state variables $s_0,\ldots,s_k$.
The [compiler](CubicHP/Predicates.lean) uses exactly $k+2$ clauses
per pattern. Require $s_0$ to be true. If the test rejects $b$,
require $s_k$ to be false. Otherwise repeat the first requirement.
These two units are padded by repeating their literal. At step $i$
require
$$
 \neg s_i\ \lor\ (x_i\ne b_i)\ \lor\ s_{i+1},
$$
where $x_i$ is the addressed variable. Repeated addresses are allowed.

If the test accepts the actual pattern, set $s_i$ to indicate agreement
of the first $i$ positions with $b$. This satisfies all transitions.
Every rejected pattern differs somewhere and hence has $s_k$ false.
This [extension](CubicHP/PredicatePerfect.lean) works also at $k=0$.

Conversely, apply the transitions to the block for the actual pattern.
If all its clauses hold then induction from $s_0$ gives $s_k$ true,
so the pattern is accepted. Thus each violated test costs at least
one failed clause in a separate block. [PredicateLoss](CubicHP/PredicateLoss.lean)
proves this with arbitrary auxiliary bits. There are $L=Fl$ clauses
with $F=2^k(k+2)$, so the [recovery denominator](CubicHP/TestSource.lean)
becomes $32RF$.

## Splitting repeated variables

Create a bit for each occurrence in the $L$ clauses. Keep each
original literal on its own occurrence. For an edge between copies
$a,b$ add the two clauses
$$
 (\neg a\lor b\lor b),\qquad (a\lor\neg b\lor\neg b).
$$
A constant value on all copies of a variable satisfies both, and any
disagreement violates at least one. With $e$ edges the result has
$L+2e$ clauses. Each occurrence is incident to at most $D$ edges.
Counting edges by their first endpoint gives $e\le3DL$. Each copy
occurs once in the original part plus at most six times per incident
edge. [SplitCount](CubicHP/SplitCount.lean) therefore bounds both the
clause blowup and the resulting occurrence count by $B=1+6D$.

For an arbitrary assignment take the majority of each variable's
copies, breaking ties toward one. The changed set contains at most
half of each variable's occurrences. Since every edge stays within
one variable, the per-variable cut bounds add. Each edge crossing
the changed set joins unequal copies. It contributes a distinct
violated implication. Thus at most $Hz'$ copies change if $z'$ clauses
of the split formula fail. Each change can spoil just one original
clause. [SplitLoss](CubicHP/SplitLoss.lean) proves the resulting
bound of $(1+H)z'$ failures in the original formula, including the
original failures themselves. The extraction denominator becomes
$B(32RF)(1+H)$.

## Composition and checks

The [occurrence cycles and matching](CLAUSES.md) contribute a factor
$6B$, and the [glued graph](MATCHING.md) contributes 672. The graph
degree is 36. The total integer denominator used in the
[threshold calibration](THRESHOLDS.md) is
$$
 Q=4032\,B^2(32RF)(1+H).
$$
The parameters depend only on the stated bounds and desired ratio.
One mathematical label family works for every instance with these
parameters. The [resulting theorem](CubicHP/TesterReduction.lean)
guarantees feasibility for every fold and ratio $u/v$ for an
approximation of ratio at most $1+2^{-r}$.

[EmitTests](EmitTests.lean) emits the actual clauses for all 22 Boolean
predicates of arities zero through two. [An independent checker](check_tests.py)
projects the satisfying assignments onto original inputs by enumerating
262,276 full assignments and recovers all 22 truth tables. It also
checks all 64 assignments of two three-occurrence cycles against their
cut counts, implication failures and majority values.

[Tower.guarantee](HOMOGENEOUS.md) supplies explicit field algorithms for
both coding tasks. Constructing assignment tests, bounding running times
and formalizing uniform circuit simulation remain open. [Ratios.guarantee](RATIOS.md) supplies
an invertible rational ratio map. APX-hardness remains open in Lean.

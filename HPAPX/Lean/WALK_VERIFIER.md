# Verifying unrestricted simple-cubic HP folds on a Turing machine

[**Walks.verification**](CubicHP/StackHPVerifier.lean) proves
**Nonempty Machine.hp.Verifier**. Every binary instance word is allowed.
The verifier uses the actual [machine task](CubicHP/MachineMaps.lean),
[walk decoder](CubicHP/DecodeWalk.lean) and
[nonconsecutive HH score](CubicHP/Model.lean). It supplies a polynomial
witness bound, a polynomial-time feasibility test on every paired input
and a polynomial-time binary score algorithm on feasible pairs.
The bound is $3n$ for an input word of length $n$. The exact feasible
length is $3\max(0,n-1)$.

The verifier is a Lean record containing a polynomial and proofs of
machine existence. The record definition is marked noncomputable for
the polynomial operations. The time claims **test_poly** and
**value_poly** are kernel proofs about deterministic finite-support
single-tape machines. No approximation algorithm is assumed for HP.

## Parsing an arbitrary binary candidate

Use [the binary convention](BINARY_HP.md) for the six directions.
With $m=n-1$ in natural numbers, require length $3m$. At each
$i<m$ read bits $3i,3i+1,3i+2$. The first two bits choose the
axis and the third chooses the sign. Reject the prefix 11.
[**Walks.parse_iff**](CubicHP/StackParseMoves.lean) proves the
following equivalence for every list $d$ of displacements.

* The original recursive parser succeeds with $d$ and $|d|=m$.
* The length and all $m$ indexed checks succeed, and $d$ is exactly
  the list of those $m$ directions.

Induct on $m$. For zero, successful parsing with no steps forces
the empty candidate by the parser length theorem. For a successor,
fewer than three bits fail the length test. Otherwise remove the
first triple. An index $i+1$ in the original string addresses index
$i$ in the suffix. An invalid first triple fails both checks. For a
legal triple the first displacement is forced and the induction
hypothesis identifies the whole suffix. Thus the padding used by
[indexed bit reads](CubicHP/StackReadMoves.lean) never changes
acceptance or any accepted coordinate.

## Signed sites and the two geometric checks

[Signed arithmetic](CubicHP/StackSigned.lean) represents $z$ by
$z^+=\max(z,0)$ and $z^-=\max(-z,0)$ in unary. Given counts $a,b$ for
a difference $a-b$, truncated subtraction in both orders yields
this canonical representation. Add and subtract by collecting the
positive and negative terms separately. Equality of differences is
one cross-sum equality.

Site $i$ is the sum of the first $i$ displacements, even for a walk
that visits negative coordinates. [The prefix identity](CubicHP/StackWalkPoints.lean)
rewrites the actual list prefix as a sum over a finite index. Each
coordinate is the difference of [two sums of unary counts](CubicHP/StackPosition.lean).
Repeated vector equality and [membership in the six-element direction
set](CubicHP/StackAdjacency.lean) implement equality and adjacency.
The first indexed site is at the origin whenever present. As proved
by [translation invariance](CubicHP/TranslateWalk.lean), this encoding
preserves all folds and their scores up to translation. Neither end of
the chain is fixed in the optimization problem.

Test all ordered pairs of positions. Equal sites must have equal
indices, and consecutive indices must give adjacent sites. A universal
test is the negation of an [existential counterexample search](CubicHP/StackAllIndices.lean).
The tests are vacuous for an empty word. [**Walks.valid_iff**](CubicHP/StackWalkValidity.lean)
proves equivalence to successful decoding. **Walks.accepted** identifies
the entire position function of the decoded fold. The
[acceptance program](CubicHP/StackWalkAccept.lean) therefore returns
the specified Boolean even on malformed inputs. [**Walks.access**](CubicHP/StackWalkAccess.lean)
provides any requested signed coordinate on success.

## The objective

For each $i$, count all $j$ satisfying

$$
w_i=H,\qquad w_j=H,\qquad i+1<j,\qquad p_j-p_i\in\{\pm e_1,\pm e_2,\pm e_3\}.
$$

The sum over $i$ equals **Fold.score**. Filtering out a P in the
outer sum contributes zero, and filtering in the inner sum is
exactly the stated predicate. The strict index test excludes both
orders of every chain bond and admits just one order of any other
pair. [**Walks.score**](CubicHP/StackWalkScore.lean) implements this
sum by a table of counts. The final binary conversion is the project's
verified low-bit-first encoder. All loops have polynomial lengths,
all counts use polynomially many unary cells, and the previously
proved machine composition rules give polynomial time. These arguments
include a word with no H letters and any other zero-score case.

## Use by the reduction

[**Coded.checked**](CubicHP/StackCheckedFold.lean) checks the candidate,
returns the rejection bit for a failed walk, and on success supplies
the coordinate program to geometric extraction. The successful answer
is a true bit followed by the triangle mask. Branching on acceptance
means that the extraction proof only needs to work on folds.
[**Coded.of_checked**](CubicHP/StackCheckedFold.lean) combines the
graph-to-word and fold-to-mask programs. [The slice machines](SLICE_MACHINES.md)
now compute the mask given the layout. [The word machines](WORD_MACHINES.md)
generate the word and layout given the dimensions and endpoint bits.

## Independent checks

[EmitVerified](EmitVerified.lean) emits paired binary inputs, both
indexed checks, the original decoder result, all accepted signed
positions and the binary score. [The independent checker](check_verified.py)
reconstructs each walk, counts H-H grid edges in the three positive
directions and subtracts consecutive H-H bonds. It covers every
candidate of the required length for $0\le n\le6$ with a varying
word, plus all other bit lengths through eight at each $n$.
It also tests both orientations of cubic walks of side 2, 3 and 4
with all-H and mixed words, a reversed final step and an illegal final
code. For side 2 the reversed final step leaves the cube without a
collision. At sides 3 and 4 it collides.

Across 40,977 tests, the programs agree on 4,462 valid walks, 3,503
length mismatches, 28,124 illegal direction codes, 4,888 collisions,
25,949 signed sites and every accepted score. The filled all-H cubes
have $3n^2(n-1)-(n^3-1)$ contacts for side $n$, reaching 81 on side
4. Six deliberate corruptions are detected. [The earlier checker](check_folds.py)
also tests every HP word through length four and selected length-five
words. The two suites overlap. These are independent checks of the
mathematical functions and their binary representations. The general
time guarantees come from the Lean proofs.

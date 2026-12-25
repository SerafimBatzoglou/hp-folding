# Binary inputs and walks for unrestricted HP folding

[CircuitTransfer.guarantee](CubicHP/CircuitTransfer.lean) uses the
geometric definition of a fold, with arbitrary global translation.
[Direction.guarantee](CubicHP/BitTransfer.lean) gives the same
implication with binary strings as both the target instance and
the returned solution. The threshold circuits and source data
remain inputs. [The single-tape verifier](WALK_VERIFIER.md) proves
polynomial-time feasibility, value and signed coordinate access. The
[machine proofs](MACHINES.md#effectiveness-proof) also cover generation
of the actual word and geometric extraction in the [final certificate](CERTIFICATE.md).

## Feasible encodings

Write H as 1 and P as 0. Encode each consecutive displacement by
three bits. The first two select the axis, with 00 for the first,
01 for the second and 10 for the third. The third bit is 0 for a
positive step and 1 for a negative one. Reject the two codes beginning
with 11, incomplete triples and any count of steps other than
$\max(0,n-1)$ for a word of length $n$.
[DirectionBits](CubicHP/DirectionBits.lean) proves exact parsing
for the six legal displacements and the length of every successful
parse.

Assign site $i$ the sum of the first $i$ displacements, numbering
letters from zero. Check injectivity and the unit-step predicate on
these sites. Every accepted string thus gives an actual unrestricted
fold. Conversely, given any such fold $p$, encode its successive
differences. [TranslateWalk](CubicHP/TranslateWalk.lean) proves by
induction that each recovered position is $p_i-p_0$. The induction
uses only indices present in the word. For the empty word the origin
defaults to zero and there are no positions. A singleton has one
position and no displacements.

All differences between sites are unchanged. The new positions are
injective, the step check succeeds and exactly the same unordered,
nonconsecutive HH pairs are counted.
[DecodeWalk](CubicHP/DecodeWalk.lean) proves the resulting equality
of scores. The convention that the first site is the origin costs
no solutions or objective values.

## Approximation and the binary transfer

[HPInstance](CubicHP/HPInstance.lean) defines the maximization
instance with feasibility given by successful decoding, objective
given by the decoded score, and a straight-line seed. Invalid strings
have value zero and are infeasible. Every feasible string has exactly
$3\max(0,n-1)$ bits. For a feasible string, comparison with all
feasible strings at ratio $r$ is equivalent to comparing its score
with the unrestricted optimum at $r$. One direction uses the encoding
of an optimal fold, the other bounds every decoded score by the optimum.
Neither implication divides by a score.

The solution function decodes the candidate and applies the same
geometric solution map. On an invalid encoding it returns the feasible
source seed. The approximation premise is needed only for the ratio
claim. Feasibility of the returned solution holds on every string.

## One polynomial for the whole output

Let $g$ bound the gate count of every threshold circuit, $J$ be
the number of thresholds, $D=257^8$ and $C$ the proved growth constant
of the [fixed amplifier](AMPLIFICATION.md). For each circuit the
number of amplified rows is bounded by
$$
L=(2(g+1))^C(g+1).
$$
Each ternary predicate produces 40 clauses. The occurrence construction
increases that count by a factor $1+6D^2$. The matching system
has 21 triples and six elements per part per resulting clause.
The graph has $21\cdot27+3\cdot6\cdot2=603$ edges of each type per
such clause. Thus every threshold component has at most
$M=603\cdot40(1+6D^2)L$ edges of each type.

For the proved geometric parameter $r$ put
$$
N=4(2^{2r}+JM)(r^{100})^J,\qquad
q=K(r^4)(2^{2r}+6N).
$$
The weighted union bound and [word estimate](CubicHP/ThresholdWord.lean)
give the explicit polynomial
$$
1+6N\left(78(q+1)+10000(N+q+10)+1\right).
$$
[TransferWidth](CubicHP/TransferWidth.lean) proves each inequality
on the actual compiled data. [TransferPolynomial](CubicHP/TransferPolynomial.lean)
exhibits a polynomial over the naturals in $g$ and proves that evaluation
gives exactly this bound. The witness bound is three times the polynomial.
All parameters except $g$ are fixed for a fixed source ratio and baseline.
The coefficients and degree are extremely large.

## Independent checks

[EmitFolds](EmitFolds.lean) evaluates the actual verifier for every
word through length four and four selected words of length five.
[check_folds.py](check_folds.py) constructs integer coordinate tuples,
rejects duplicate sites and counts contacts by Manhattan distance.
It agrees on all 25,123 candidates, including 19,552 rejections,
5,571 feasible walks and 288 with one contact. [Sanity](Sanity.lean)
also checks explicit malformed inputs, a self-intersection, covalent
HH adjacency and a four-site example with one nonconsecutive contact.

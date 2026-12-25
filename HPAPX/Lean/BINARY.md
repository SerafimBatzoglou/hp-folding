# Binary candidates, finite alphabets and the occurrence edges

[BinarySource.guarantee](CubicHP/BinaryReduction.lean) specializes
[the ratio theorem](RATIOS.md) to variable-length binary candidates.
It quantifies over a common expander family first, then the requested
factor, then the particular instance with its tests. All returned
folds of the constructed word yield feasible source solutions. A fold
meeting the specified ratio yields a solution meeting the requested
source ratio. The source algorithm, candidate length bound,
finite-alphabet assignment tests and expander properties are hypotheses of
this intermediate theorem. [BinarySource.from_assignment_tests](EXPANDERS.md)
now supplies the expander family.

## Variable-length candidates

Let $n$ bound the length of every feasible binary candidate. Allocate
$n$ data bits and $n+1$ length bits. Pad the data with zeros and put a
single one at the length index, starting at zero. Read the first set
length bit, using zero if none is set. Take exactly this prefix of the
data. [The round-trip proof](CubicHP/BoundedBits.lean) covers both
length zero and length $n$, even if $n=0$.

Any passing threshold witness is feasible, so its padded version
decodes to it. Conversely an arbitrary bit pattern yields a particular
candidate on which the threshold predicate is evaluated, including
feasibility. Unused patterns introduce no spurious witnesses. The
[error-correcting witness code](WITNESS.md) now has $d=2n+1$ data bits
and length less than $64(2n+1)^2$.

## Conversion of the assignment tests

The [test interface](CubicHP/Alphabet.lean) has $t$ designated binary
inputs and $m$ auxiliary symbols of alphabet size $s+1$. Each of $l>0$
tests queries $k$ positions, allowing repetitions. An address refers to
one of the two sorts. A predicate can depend on the queried values and
their sorts. Perfect completeness extends each accepted input to a
satisfying auxiliary assignment. On satisfiable instances, any joint
assignment with $f$ failed tests has some accepted input within Hamming
distance $b$ of its designated bits, with
$$l b \le R f t.$$

Retain the input bits. Allocate $s+1$ bits per auxiliary position,
using one set bit for an honest symbol. Decode any pattern to the first
set bit or symbol zero if empty. Replace each query by $s+1$ addresses.
For an input repeat the same address throughout the block and read
the first bit. For an auxiliary query use all bits of its block.
Then apply the original predicate to the decoded answers.

[Alphabet.failed_eq](CubicHP/AlphabetTests.lean) identifies the exact
set of failed tests on every binary assignment with the set on the
decoded assignment. The deterministic rule is the same everywhere
the symbol occurs. Thus soundness keeps the same $R$. Encoding each
honest auxiliary symbol recovers it, proving completeness. There are
$t+m(s+1)$ binary variables, $l$ tests and arity $k(s+1)$.
[Alphabet.guarantee](CubicHP/AlphabetReduction.lean) plugs this
construction into the Boolean reduction.

## A single family of occurrence expanders

The [remaining expander interface](CubicHP/Ports.lean) gives a target
$G_n(i,a)$ on $n$ vertices for each vertex $i$ and port $0\le a<p$.
All $n$ are covered. A vertex occurs as either endpoint of at most $D$
ports, counting a loop once and distinct parallel ports separately.
For every set $S$ of at most half the vertices require
$$
 |S| \le H\,\#\{(i,a): i\in S,\ G_n(i,a)\notin S\}.
$$
One can use loops for unused ports. This statement is an explicit
input to Lean. [Mix.family_ok](CubicHP/AllSizes.lean) now verifies such a family.

Let $L$ be the number of clauses before occurrence splitting. For
each variable sort its occurrence set by clause and position, obtaining
a bijection from a consecutive range. For occurrence $x$ of local
rank $i$ in a set of size $n$, add one edge per port from $x$ to
the occurrence of rank $G_n(i,a)$. The [implementation](CubicHP/PortEdges.lean)
uses the original position of $x$ and $a$ as the global edge index.
Thus the exact edge count is $3Lp$, even with unused variables.

Any edge incident to a fixed occurrence lies within its variable.
Its index belongs to the image of the local incident ports, giving
the bound $D$. For a small subset of this variable's occurrences,
take the inverse image under the sorted bijection. Cardinality is
preserved. Each local outgoing crossing has a distinct global edge
index and is counted by the undirected cut required for majority
rounding. [Expansion.local_bounds](CubicHP/PortBounds.lean) gives
the required bound with the same $H$. Empty and singleton occurrence
sets have only the empty small subset. [Expansion.guarantee](CubicHP/PortReduction.lean)
removes the need to supply any formula-specific edges.

## Separate computational checks

[EmitSource](EmitSource.lean) and [check_source.py](check_source.py)
exercise two mixed predicates, including a repeated auxiliary query,
on every assignment of two inputs and two three-bit auxiliary blocks.
The checker also reconstructs the 48 edges of a four-clause example
with occurrence counts $5,4,2,1,0$. It checks all 32 small cuts and
the incidence bound. The cyclic steps used for this example make no
expansion claim on larger sizes. Finally it checks all 2,048 possible
patterns for $n=5$ and recovers exactly the 63 binary strings of length
at most five.

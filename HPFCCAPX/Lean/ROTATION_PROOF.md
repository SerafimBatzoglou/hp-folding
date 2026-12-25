# Reading a graph and computing the two expander permutations

The amplification step needs the global rotation and an equality
rotation inside each fiber of the old graph. In both cases the walk
can use either direction. The main results are
[Rotation.certified](FccHP/RotationGlobal.lean) and
[Rotation.equality_machine and equality_exact](FccHP/RotationEquality.lean).
They give deterministic polynomial-time single-tape machines and prove
exact agreement with the graph used in the soundness proof. The degree
and seed are the ones fixed by [Mix.global](FccHP/MixRegular.lean).
No oracle or advice indexed by the order of a graph is needed.

## Access to the old graph

Write $U(k)=1^k0$. For a bit string $a$, let $b(j)$ count the positions
of $a$ with fewer than $j$ zeros strictly before them. This counts
through the $j$th terminator, including that terminator, whenever it
exists. On any suffix $s$,
$$
b_{U(k)s}(j+1)=k+1+b_s(j).
$$
Remove the initial ones and then the first zero to prove the identity.
The value of field $j$, numbered from zero, is
$b(j+1)-b(j)-1$. All arithmetic on malformed inputs uses truncated
subtraction. [Access.skip](FccHP/AccessBoundary.lean) and
[Access.read](FccHP/AccessUnary.lean) justify the formulas without a
condition on the suffix.

The [header and two endpoint arrays](FccHP/AccessLayout.lean) use
$3+2m$ fields for $m$ tests. Their endpoint is the start of the
$256m$ predicate bits. Skip exactly that many bits, read $N$ unary
designated addresses, and then index the remaining $16N$ reading bits.
This prevents a zero in a truth table from shifting any address.
[Access.readers](FccHP/AccessMachine.lean) compiles the indexed reads.
The proofs also give bounded sums with variable indices so several
lookups can be combined in one machine.

## Numbering copies

Positions $2j,2j+1$ belong respectively to the left and right owners
of test $j$. The remaining positions form successive blocks of
$\lfloor m/N\rfloor+1$ copies of each designated address.
[Occurrence.exact](FccHP/OccurrenceOwner.lean) proves this is the
owner specified by the product and sum numberings in normalization.

For a vertex $v$, count positions owned by $v$ strictly before a
position $i$. This count equals the position of $i$ in the filtered
increasing list when $i$ belongs to $v$. At the end it gives the
cardinality of the fiber. To invert index $k$, sum the positions owned
by $v$ having count $k$. For a valid index there is exactly one such
position by injectivity of the enumeration. This includes position zero.
See [the rank proof](FccHP/OccurrenceRank.lean) and
[the inverse proof](FccHP/OccurrenceSelect.lean). Parallel edges and
the two ends of a loop are counted separately.

A global request is $U(n)U(i)U(d)$ and a reply is $U(j)U(e)$. An
equality request supplies the two fields for a copy and port together
with the original graph. Use its owner, fiber size and local index to
prepare a global request. [Port.echo_ok](FccHP/PortEcho.lean) preserves
the owner during this computation. Keep the old graph available and
invert the returned index inside that owner’s fiber.
[Port.wire](FccHP/PortWire.lean) identifies this procedure with conjugating
the disjoint union of local permutations by the actual numbering.

## Building the global table

Fix the seed parameter $q$, and put $c=q^8$, $D=q^4$ and $J=q^2$.
Store the requested order $n$, the current order $m$ and a row of
two unary fields for each of the $mD$ inputs in product order.
[Rotation.lookup_eq](FccHP/RotationRows.lean) proves exact retrieval.
At level zero use the identity on one vertex. To grow from $m$ to
$mc$, write the new vertex as $cx+s$ and the new port as $Ja+b$.

1. Apply the seed to $(s,a)$, obtaining $(Du+v,a')$.
2. Read the old table at $(x,u)$ to get $(y,u')$ and at $(y,v)$
   to get $(z,v')$.
3. Apply the seed to $(Du'+v',b)$ to obtain $(s',b')$. Return
   $(cz+s',Ja'+b')$.

Each shift retains the old returned port while the second port is
used. [Rotation.grow_eq](FccHP/RotationGrow.lean) checks this order
against the square and zig-zag definitions, including both coordinate
changes. [Rotation.advance](FccHP/RotationNext.lean) checks the final
renaming to the next power. Only the fixed seed is tabulated as a
constant. [Rotation.cost](FccHP/RotationGrowCost.lean) uses at most 26
scratch positions for either output of a lifted row. The proof works
uniformly in the table size.

Run $n$ iterations, keeping the current table when $m\ge n$. After $i$
iterations the level is $\min(i,\lceil\log_c n\rceil)$, with ceiling
logarithm defined as zero at zero. For $n>0$ all orders are at most
$cn$. Each row has length at most $m+D$, so the entire table has length
at most
$$
n+1+(m+1)+mD(m+D).
$$
This is quadratic for fixed seed. For $n=0$ no iteration is needed.
[Rotation.bound](FccHP/RotationBudget.lean) gives the polynomial at
every iteration, and [Rotation.producer](FccHP/RotationMachine.lean)
uses the single-tape iteration theorem. Even a malformed request has a
finite target supplied by the first-field reader. The producer never
recursively regenerates the old table for a query.

## Padding and reversal

For an input $(x,d)$ at order $n$, the old vertex is
$x+n\lfloor d/D\rfloor$ and the old port is $d\bmod D$.
If the vertex exceeds the last available row, return the input.
Otherwise read $(y,e)$ and return
$(y\bmod n,e+D\lfloor y/n\rfloor)$.
[Rotation.pad_eq](FccHP/RotationPad.lean) proves both cases by taking
the preimage under the explicit disjoint-union relabeling. For the
inverse, [search the same table](FccHP/RotationInverse.lean) through
the padded lookup, summing coordinates over matches. There are $ncD$
candidates and the permutation property gives precisely one match.
Finally [wire_orient](FccHP/RotationEquality.lean) shows inversion
commutes with passing to equality fibers.

These bounds are for polynomial time with fixed constants. Executing
the full $q=449$ table on a laptop would be impractical. The universal
Lean results cover that seed. Run `python3 rotation_check.py` in this
directory for 1,131 independent small comparisons with executable Lean
functions. They include 1,089 padded positions, a nonidentity seed and
old rotation at $q=2$, truth-table boundaries, repeated endpoints, and
loops. The checks exercise the data computations and do not simulate
the extracted single-tape machine.

The [amplification proof](AMPLIFICATION_PROOF.md) combines the rotations
with the original edge swap and the tag bits of Normalize.motion. It
supplies both [query arrays](GRAPH_ROW_PROOF.md).

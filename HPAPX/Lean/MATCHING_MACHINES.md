# Matching programs for the deterministic reduction

[Triples.reduction](CubicHP/StackTripleReduction.lean) proves the two
polynomial-time machines from a nonempty ternary problem $P$ to
balanced three-dimensional matching and back. For $B=1+12(257^8)^2$,
the resulting system has degree at most six, and satisfiability of
$P$ gives a perfect matching. If $M$ is a matching of size $n-a$
on parts of size $n$, then the recovered assignment of $P$ fails at
most $2Ba$ tests. The reverse machine runs on **every** set of triple
indices. Only the error bound requires a matching.

[Pins.matching_source](CubicHP/StackMatchingFamily.lean) gives both
directions on every APX source in the [machine model](MACHINES.md).
The forward machine outputs the ordered table for all thresholds.
The reverse machine uses the original input and request, a valid
threshold index and the selected indices for that threshold. Both are
uniform programs with polynomial time at each fixed request. Their
candidate is identified with the one in [the mathematical
reduction](CubicHP/TestReduction.lean) by **Pins.token_map**.

## Enumerate each variable in the original order

Start with the [signed bounded-occurrence formula](BOUNDED_MACHINES.md)
$F$ with $l$ clauses, and number occurrences by $i=3c+d$ for clause
$c$ and literal position $d$. The [matching compiler](CubicHP/OccurrenceCycle.lean)
filters the list of occurrences in increasing index order by one
variable. The [expander code](CubicHP/Ports.lean) enumerates that
variable's occurrence set by the order transported from these same
indices. Both lists are strictly increasing. They have the same
members since both contain precisely the occurrences of the chosen
variable. Hence they are equal, including when both lists are empty.

[StackOccurrenceOrder](CubicHP/StackOccurrenceOrder.lean) uses this
equality to express the actual cyclic successor. For an occurrence
owned by $v$, let $r$ be its rank and $q$ the number of occurrences
of $v$. Its successor $s(i)$ is the occurrence of rank
$(r+1)\bmod q$. Here $q>0$ because the query gives an occurrence.
For $q=1$ the successor is the same occurrence.
[StackOccurrenceCycle](CubicHP/StackOccurrenceCycle.lean) computes
these ranks and inverts them with the polynomial-time
[rank and selection procedures](AMPLIFIER_MACHINES.md#number-and-route-the-occurrences).

## Generate the triple table

There are $3l$ occurrences, $6l$ elements in each part and $21l$
indexed triples. Write $c=\lfloor i/3\rfloor$, $r_c=3l+3c$, and let
$\sigma_i$ be the bit satisfying the literal at $i$. In the following
table $b$ and $j$ range over $\{0,1\}$.

| Type | Triple index | First | Second | Third |
| --- | --- | --- | --- | --- |
| Choice | $2i+b$ | $i$ | $i$ if $b=1$, else $s(i)$ | $2i+1-b$ |
| Special | $6l+i$ | $r_c$ | $r_c$ | $2i+\sigma_i$ |
| Filler | $9l+4i+2b+j$ | $r_c+1+j$ | $r_c+1+j$ | $2i+b$ |

[StackTokenBlocks](CubicHP/StackTokenBlocks.lean) verifies the inverse
of the serial numbering on all three blocks. [StackCoordinates](CubicHP/StackCoordinates.lean)
checks the entries against the original functions. The [indexed
reader](CubicHP/StackMatchingRows.lean) distinguishes the blocks by
two comparisons and uses subtraction, division and remainder to
obtain the indices. Neither repeated variables nor repeated signs
merge any indices.

[StackTripleTable](CubicHP/StackTripleTable.lean) encodes the side
size in unary and pairs it with a counted table. Each row contains
a unary first coordinate paired with the pair of unary second and
third coordinates. A paired head bit $b$ is written as $1b$, followed
after all head bits by a single zero and the raw tail. The table uses
a unary row count and successive paired records. **Triples.emit** uses
the indexed reader to generate every record. **Triples.Emits.get**
recovers any coordinate from that same tape. The counts and the
length of each record are linear in $l$, so the table has polynomial
length. The [machine proofs](MACHINES.md) include the running time of
the scans and the generation of the signed formula.

## Recover a candidate

Use one membership bit per triple in serial order. For variable $v$
return one precisely when there is an occurrence $i$ of $v$ with
index $2i+1$ selected. This is the true choice token. The
[existence test](CubicHP/StackMembership.lean) counts the positions
meeting both conditions and tests positivity. The
[assignment program](CubicHP/StackMatchingVote.lean) tabulates the
answer for every variable. No selected true choice gives zero,
including for an unused variable. This rule is distinct from the
majority vote used **later**, when collapsing split variables.

For a matching, every variable whose choice rows are all covered has
a consistent value around its cycle. A zero choice advances the
second coordinate and forces the next covered choice to be zero.
If the special row of a failed clause is covered, its chosen variable
must have a missing choice row, since otherwise the special triple
would certify a true literal. Thus every failure is charged to a
missing first-part row, either its own special row or one of those
choice rows. A special row accounts for at most one clause and a
choice row for at most $B$. There are exactly $a$ missing rows.
[Clause.loss](CubicHP/ClauseLoss.lean) therefore bounds failures
by $Ba$. The preceding [conversion theorem](BOUNDED_MACHINES.md)
bounds failed ternary tests by twice this number. The degree and
perfect matching arguments are given in [the clause proof](CLAUSES.md).

Finally [StackSelectionInput](CubicHP/StackSelectionInput.lean) keeps
the original payload and feeds the assignment to the amplified
threshold decoder. **Pins.token_agreement** and **Pins.token_map**
justify this order for any selected subset. The final feasibility
and score comparisons belong to the later selection procedure.

## Independent checks

[EmitMatching](EmitMatching.lean) and [check_matching.py](check_matching.py)
compare 28 complete binary tables with 2,352 indexed triples. The
checker finds the next occurrence by circular scan. The cases include
30 singleton cycles and 91 other wraparounds. Among 1,792 selection
tests there are 56 perfect matchings, 56 nonempty partial matchings,
28 empty sets and 1,652 invalid matchings. The parser also rejects
four deliberately changed bit strings. A separate [exhaustive
check](check_clauses.py) on the [earlier fixtures](EmitClauses.lean)
covers 48,792 matchings, including 528 perfect matchings.

With the optional `--patch` flag the checker passes the parsed
triples and each perfect selection to [the independent graph
check](check_patch.py). The resulting 56 decompositions use each
edge exactly once and return the original selected indices. Across
135,072 single-triangle deletions the remaining complete V classes
still form matchings, each deficient by at most one triple. These
checks exercise the mathematical compiler and binary representations.
The general machine proofs establish the runtime and exact maps.

[The graph programs](GRAPH_MACHINES.md) now take these triple tables as
input and return exactly the selection mask consumed by this decoder.

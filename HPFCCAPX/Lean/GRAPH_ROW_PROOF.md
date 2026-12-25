# One graph step from four addresses and sixteen acceptance bits

The verified step B.step t builds a graph over a fixed alphabet of sixteen
symbols. [GraphRow.amplification](FccHP/GraphRowQueries.lean) shows that
two arrays suffice to execute the entire amplification.
For each query group, in the prescribed order, write

1. four unary slot addresses in coordinate order, and
2. sixteen bits giving the acceptance of each possible four-bit answer.

The two arrays are concatenated separately. The theorem takes the
corresponding polynomial-time transducers and their correctness as
hypotheses. [Issue.writers](AMPLIFICATION_PROOF.md) now supplies both. The theorem proves
the rest of the graph step and the [complete iteration](ORBIT_PROOF.md).

## Dimensions and designated readings

Let N be the number of designated readings and m the number of tests.
[GraphRow.exact_dims](FccHP/GraphRowWriter.lean) identifies these from
the first and third unary fields. Reading a field at an offset counts
all-one prefixes of the remaining string and includes the terminating
zero in the consumed length. On untrusted input the same term is total.

The number of positions in the normalized graph is

    c = 2m + N (⌊m/N⌋ + 1).

[Division](FccHP/GraphRowDivision.lean) counts positive multiples and
returns zero for divisor zero. The remaining dimensions are sums and
products of c, N, m, the repetition count and constants determined by
the fixed scale t. [GraphRow.vertices and edges](FccHP/GraphRowSize.lean)
certify those arithmetic expressions against the actual mixed-radix
numberings. Fixed alphabets can be extremely large. These proofs make
no assertion of practical runtime.

For designated position j the old normalization puts its copy at c+j.
The new vertex number is the rank of the zero mask plus (c+j) times the
number of masks on one report. [GraphRow.actual](FccHP/GraphRowPort.lean)
keeps even the rank of that zero mask explicit. The reading is always
coordinate zero of the symbol. [GraphRow.writers](FccHP/GraphRowWriter.lean)
therefore produces the entire header and suffix by polynomial-time
machines, without inspecting any old predicate bits.

## Four edges from one query

Write q for a query number, j for a coordinate from 0 to 3, and S for
the number of slots before the tuple vertices. The mixed-radix edge
index is i = 4q + j. [GraphRow.left_eq](FccHP/GraphRowLeft.lean)
identifies its left endpoint with S + ⌊i/4⌋. This gives a machine for
the full left column. The right endpoint is the slot selected by
coordinate j after the conversion for pinned locations. The slot is in
the first summand of the vertex type, so its rank is unchanged.

Let M(q,x) be the acceptance bit for four-bit symbol x. The edge
predicate at the pair (x,y) is the bit for

    M(q,x) = true    and    x[j] = y[0].

This follows directly from the tuple graph definition in
[TableTuple](FccHP/TableTuple.lean). In the mask stream, M(q,x) occurs
at zero-based position 16q + rank(x). [GraphRow.expanded](FccHP/GraphRowExpand.lean)
proves the equality of the entire predicate column, including the order
of the 256 symbol pairs and the conversion from field bits to Booleans.
[GraphRow.machineExpand](FccHP/GraphRowPredicate.lean) computes it using
two nested loops and fixed finite tables. Every sixteen bits of masks
determine four 256-bit truth tables. This is a factor of 64 for the
predicate data alone. The final graph representation still contains
every truth-table bit.

## Two abstract endpoints are sufficient

[Template.localize](FccHP/TemplateEdge.lean) replaces the two endpoints
by false and true, and the test by a single formal edge. The predicate,
schedule and two pin functions determine a query on this fixed small
graph. [Template.query](FccHP/TemplateMap.lean) checks every block of
the schedule. Arbitrary relabeling carries all four queried locations to
the actual locations, leaving the acceptance function unchanged.
Colliding endpoint names are allowed. The adjustment for pinning commutes
with this relabeling.

[Template.accepts and Template.loc](FccHP/TemplateStep.lean) specialize
the result to the exact two arrays above. The four locations are either
a mask at one of the two endpoints or a mask on the test itself.
[Template.key](FccHP/TemplateRank.lean) writes the rank using the
appropriate mixed-radix offset. The [amplification proof](AMPLIFICATION_PROOF.md) computes the endpoint
identifiers, pin information and the uncompressed test, and serializes
the results in polynomial time.

## Verification boundary

Run `python3 -B graph_row_check.py`. [GraphRowCheck.lean](GraphRowCheck.lean)
exports the actual symbols, header calculations and expanded mask data.
The independent Python calculation checks all sixteen symbol ranks, 56
headers including zero divisors, and 29,952 bits of 117 edge tables.
Cases include single active answers, constant masks, mixed patterns and
partial final groups. This does not require constructing the enormous
report alphabet. The tests do not produce the right endpoints or the
query acceptance bits for an actual amplified graph.

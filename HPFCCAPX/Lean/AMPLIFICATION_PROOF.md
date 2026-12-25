# Polynomial-time proximity amplification

For every fixed positive integer $t$, [Limit.total](FccHP/LimitAmplify.lean)
gives a single deterministic polynomial-time TM0 transducer on arbitrary
bit strings. Given the encoding of a system with $0<N\le m$, it returns
the encoding of that system after the prescribed $\lceil\log_2 m\rceil$
amplification steps of scale $t$. The input contains no supplied clock
or row generator.

[Limit.tester](FccHP/LimitTester.lean) instantiates the result for every
positive-input verifier circuit and every fixed scale at least the
manuscript's target for 16 symbols. The same machine works for all
circuit sizes. Its input is the **encoded protected system** of the
circuit. Its output is the exact system used by the tester theorem.
Generating this input from circuit data and turning the resulting
testers into the HP word are separate stages.

## Closure of the time bound

[Program.Output](FccHP/ProgramRaw.lean) asserts that one raw total
polynomial-time machine computes the specified answers on a family of
inputs. Agreement is required on every member of the family, even if
two members give the same input bits. Program.Value uses the unary
encoding $U(k)=1^k0$. It always charges for writing the value.
[Program.Code](FccHP/ProgramFinite.lean) uses a fixed finite numbering.

The retention and pairing machines allow two independently computed
answers to feed the same next machine. This gives addition, truncated
subtraction, multiplication, quotient, remainder and comparisons on
unary values. A finite selector can compute all alternatives and sum
the unique one selected by equality with the index. The number of
alternatives is constant in the input size. [Program.collect](FccHP/ProgramVector.lean)
applies the same argument to a function on a fixed finite set, checking
each possible function for agreement at every argument.

For variable dimensions, [Program.unpair](FccHP/ProgramProduct.lean)
uses division and remainder by the second radix. To select between
summands, [Program.cases](FccHP/ProgramCases.lean) compares the index
with the first summand's size. Each branch has a total implementation.
One may prove its answer on the restricted family belonging to that
summand and read its first unary field to obtain a total value off that
family. Only the selected answer contributes.

## Following the actual walk

[Motion.machine](FccHP/MotionMove.lean) takes two unary indices and
the original encoded graph, then returns the new copy and tag numbers.
The first tag bit chooses between a move and the identity. A move
uses the second bit for its direction, then toggles that bit. The last
two bits select one of two global copies, the original partner, or
the equality permutation. Each uses the supplied port. Both directions
of the [expander and equality machines](ROTATION_PROOF.md) are proved.
For the partner, exchange positions $2i$ and $2i+1$, fixing all reserved
copies. This is an involution. [Motion.tagged](FccHP/MotionFixed.lean)
checks the dispatch with all four bits fixed, and finite selection
handles arbitrary input tags.

For a fixed word length, induct on its length. Apply the machine once
and recurse from the resulting copy on the remaining tags. Append the
first returned tag to the end of the recursive reverse word.
[Motion.trip](FccHP/WalkTrip.lean) proves the endpoint and the full
reverse word. Both are necessary since the second endpoint's report
is indexed by this reverse traversal. The length is bounded by the
fixed scale, so the proof uses finitely many compositions.

## Two test families

For a powered test, the left endpoint is the starting copy. Follow
the selected prefix to find the other endpoint. For each eligible
split $(a,b)$, use the first report at the length-$a$ prefix and the
second report at the [returned length-$b$ word](FccHP/WalkReports.lean)
after the middle step. Impose the original predicate only at the
forward original tag on an even incidence. The equality tag checks
symbol equality. All other tags accept. [Motion.powered](FccHP/WalkPowered.lean)
takes the finite conjunction over all eligible splits.

For a comparison, decode a designated address and copy index. The
reserved position is $2m+j+(\lfloor m/N\rfloor+1)i$ for address $i$
and copy $j$. Its trial prefix gives an endpoint and reverse report
word. [Motion.side](FccHP/WalkSide.lean) uses the old reading table to
compare with the visible bit. [Indexed.test](FccHP/IndexedSide.lean)
combines the two families with their exact numberings, including
repetition coordinates that can affect the index without changing
the test.

## Local query and row order

Divide the group number into its test identifier and schedule.
[Issue.table](FccHP/IssueInput.lean) obtains the test on every pair
of reports. The report alphabet, although very large, depends only
on the fixed scale. The endpoint numbers decide whether each
[pin](FccHP/IssuePins.lean) is present. These finite inputs determine
the query on two formal endpoints and one formal test. The earlier
[localization theorem](GRAPH_ROW_PROOF.md) allows repeated endpoints.

[Issue.address](FccHP/IssueAddress.lean) substitutes the real endpoint
or test identifier into the selected slot, with the exact mixed-radix
offset. [Issue.maskBit](FccHP/IssueLocal.lean) evaluates the acceptance
test on each of the sixteen symbols. The flattened indices are
$4g+j$ for addresses and $16g+k$ for acceptance bits. Each address
is one unary field. Taking the first bit of the unary encoding of a
Boolean value preserves even a final zero.

## Writing a variable number of rows

[Batch.each](FccHP/BatchEach.lean) provides the general tabulation step.
For input $u$ and row index $i$ the row machine sees $U(i)u$. The
iteration stores
$$
U(i)\,U(|u|)\,u\,A_i,
$$
where $A_i$ concatenates the first $i$ answers. The explicit input
length permits arbitrary bits in both $u$ and the accumulated array.
The next step slices out $u$, appends the computed answer and
increments the index. The initial array is empty.

Let $L$ be the length of the initial clocked record. Each row input
has length at most $L$. If the row machine has polynomial time bound
$P$, its output has length at most $L+P(L)$ by the TM0 output-length
lemma. Thus $|A_i|\le i(L+P(L))$ and $i\le L$. This proves the
[intermediate size bound](FccHP/BatchSize.lean) even for unintended
outputs on malformed inputs. [Issue.writers](FccHP/IssueCompile.lean)
supplies both missing machines of GraphRow.amplification.

## Keeping the whole computation total

A polynomial bound for one round alone need not remain polynomial
under a growing number of compositions. The [graph size proof](ORBIT_PROOF.md)
supplies one polynomial cap in the initial clocked length for **every**
valid intermediate graph, including the final one. Compute the clock
and cap from the input. Store the cap as a unary field and keep at
most that many bits after each update. [Limit.machine](FccHP/LimitMachine.lean)
charges polynomial time for this iteration on arbitrary input.
[Limit.exact](FccHP/LimitIterate.lean) proves by induction that the
cap never removes a bit from an intended output. This supplies the
raw transducer needed for later composition.

## Checks

Run `python3 -B amplify_check.py` in this directory. It compares
888 small outputs from Lean against independent calculations, including
208 swaps, 240 tagged edges, 240 trips, 25 row records and 175 capped
runs. The trip check encodes the reversed tags by powers of the radix
in forward time, independently of the recursive construction. These
are arithmetic and ordering checks. The polynomial-time claims come
from Lean, and no full-size table at the manuscript's constants is
executed by this test.

## The input graph writer

[Column.Plan](FccHP/ColumnGraph.lean) separates the three dimensions
and the five indexed columns of a system from their serialization.
An indexed value is computed from the row number prepended to the
original data. Apply Batch.each to each column. For a truth table with
a fixed number of bits per row, first assemble its bits in order
[by induction on the number of bits](FccHP/ColumnWrite.lean).
This yields the exact graph encoding including its unary header.
[Column.Plan.amplify](FccHP/ColumnGraph.lean) composes the writer with
the total amplifier. A row computation can be reused after changing
both the input family and index by [Column.Family.atRow](FccHP/ColumnAccess.lean).

For a four-place Boolean network it suffices to have the counts of
input bits, wires and rules, the designated wire numbers, and each
rule’s four wire numbers and sixteen Boolean answers.
[Column.Rules](FccHP/ColumnRules.lean) states this interface. Append
one always-accepting row for each input bit. All four names in such a
row are its designated wire. For each row and coordinate the left end
is the corresponding wire and the right end is the private tuple vertex
after all wires. [Column.Rules.test](FccHP/ColumnEdges.lean) accepts a
symbol pair exactly when the first symbol’s bit zero equals the chosen
bit of the second symbol and that symbol satisfies the rule. These are
precisely the graph fields of Verifier.Net.system. Its designated
reading is bit zero. The four edges per added row guarantee sufficiently
many tests.

[Column.circuit](FccHP/ColumnNet.lean) now reduces the production of a
verifier circuit’s amplified graph to that interface for Verifier.network.
[GateTape.machine](PROTECTED_TIME_PROOF.md) supplies the rule generators.

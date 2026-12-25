# Smaller certificates for the three circular price inequalities

[FrontierMove](CubicHP/FrontierMove.lean) and
[FrontierGraph](CubicHP/FrontierGraph.lean) prove a **generic** finite
induction in Lean. [frontier.cpp](frontier.cpp) finds certificates for
all three bands and both assignments of the rows. The concrete
certificates have been checked by independent Python replay. They
also pass Lean kernel verification using [packed transfers](PACKED.md).

## What a state promises

Read one segment of full run pairs as in
[SIGNED_ROWS Section 4](../SIGNED_ROWS.md). A run is encoded by twice
its length class (one, two, at least three) plus its outgoing direct
bit. A pair feeds the first row its own empty intervals followed by
a crossing over the second run. The second row receives a crossing
over the first run followed by its own empty intervals. Multiple
empties compress to a single letter distinct from a lone empty.
Each row has a second reading, evaluated on the same stream with
entry and exit bits interchanged and the dictionary words reversed.
The preceding direct bit and a nonsingleton flag are the only
information needed for the crossing and charge. The charge c is
three times the mixed price. It equals 3 for a singleton second run,
8 for a first run of length at least two and a second run of length
at least three with preceding target nonsingleton, and 6 otherwise.

Each of the four readings has its own rule list. A rule is a list of
letter masks and an integer price. A tiling consumes matching rules
or ordinary zero-price letters. At a state boundary, a reading may
also finish **one** pending rule before the ordinary tiling starts.
The state records the allowed pending suffixes and their values,
relative to the price already charged. A state contains four such
lists, the two history bits and a nonnegative debt D.

### One letter and one uniform loss

A move on a prefix u transfers a price g if every tiling allowed at
the successor on every remaining stream w, worth t, can be replaced
by a tiling allowed at the source on uw worth at least \(t+g\).
The transfer may be negative. The one-letter test requires either
a completed match worth g or \(g\le0\). For each pending successor
entry (suffix m, value v), a source rule or pending entry must match
the letter leaving m and paying at least \(v+g\), unless \(v+g\le0\).
In that last case, just skip the letter and the positions consuming m.
This proves the transfer, and sequential transfers add.

Suppose the map obtained by the move has pending values P but the
chosen target state asks for values Q. Put
\[
  L=\max\bigl(\{0\}\cup\{Q(m)-P(m):m\in\operatorname{dom}Q\}\bigr),
\]
with missing values zero. A target tiling either starts fresh or uses
one pending suffix. In the second case use that suffix at its available
value or skip it if absent. This loses at most L on the whole reading.
Thus the same prefix transfers \(g-L\) to Q. Only a maximum over
suffixes is needed. We apply this separately to each of the four
readings. The exact-suffix check keeps the simulation independent of
any unverified relationships between distinct masks.

## Segment induction

Let a be the factor on c and let W be the sum of the four prices
with coefficients shown below. Each coefficient applies in both
directions on its row.

| Band | a | Low | High | First row low, states | First row high, states |
|---|---:|---:|---:|---:|---:|
| Small | 233 | 30 | 30 | 1,013 | 1,001 |
| Middle | 216 | 30 | 27 | 700 | 995 |
| Last | 24 | 6 | 3 | 40 | 126 |

Every state must have \(D\le12a\). For each of the 36 possible run
pairs there must be a successor with debt \(D'\), the correct outgoing
direct bit and a nonsingleton flag at least the actual one. Require
\[
                         D+ac\le D'+W(g-L).
\]
A nonpositive residual can use a fresh state of the required bit.
Using the larger flag never changes the letter streams and can only
increase the next charge. For a stream of total charge C from a
covered history, induction on its length produces four allowed
tilings of values V satisfying
\[
                          D+aC\le12a+W(V).
\]
The empty stream uses ordinary empty tilings. For a nonempty stream
apply the induction hypothesis at the successor, transfer each
tiling back and add the displayed edge inequality. Starting with
empty pending lists and the desired bit gives ordinary tilings.
The loss is four units of mixed price per segment because C is in
thirds. Three segments and six more price units for the two boundary
pairs give the allowance 54 in thirds. The latter decomposition and
physical expansion still need Lean proofs.

## Search, reduction and independent replay

The search discards a state when an existing state of compatible
history has enough extra debt to cover the four weighted deficits.
It then increases the debt ceilings subject to valid successors,
removes newly redundant states, and constructs a small reachable
collection by trying several orders of preference. These procedures
are only heuristics to find data. The validator checks the final
states directly, without relying on search optimality or convergence.

Run the following from HPCubic/Lean after Lake setup.

~~~sh
python3 -B check_frontier.py
python3 -B slice_frontier.py
~~~

[check_frontier.py](check_frontier.py) compiles the search with
Clang, reconstructs masks from a second dictionary, derives integer
prices separately, and recomputes the entire one- or two-letter
block by a forward tiling recurrence. It checks both starts, all
ceilings and every edge. [slice_frontier.py](slice_frontier.py)
propagates only required suffix values backward, then sends the
reduced data through the same independent block checker. The
temporary certificate files live in the Lake build directory.
Each file lists its node count, one line per node with history,
debt and four length-prefixed lists of suffix ID and value pairs,
then 36 indices per node in lexicographic pair order. Index −1
means restart. IDs are zero-based ranks in the sorted list of
distinct nonempty proper rule suffixes, with masks ordered as
integers.

The six files have **3,875 states and 139,500 transitions** in
total. For comparison, the original first two bands alone had
6,999,228 transitions. Backward propagation reduced 522,756 pending
entries to 148,776. The smaller files have 79,507 restarts and
38,994 transitions with a positive loss. Four deliberate corruptions
of the smallest file were rejected, changing the ceiling, removing
a root, forcing a false restart or erasing all pending entries.

The packed checker uses the same suffix losses and edge inequalities
on whole blocks. Its six proofs each supply an instance of
the closed-state hypothesis in [FrontierGraph](CubicHP/FrontierGraph.lean).
The 85 starting rules, physical expansion, decomposition into full
pairs and the eventual graph inequality must use the same prices.

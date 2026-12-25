# The forward map via one field calculation

[PathCost.encoder](FccHP/PathCostForward.lean) reduces the polynomial-time forward transformation to [PathCost.Stage](FccHP/PathCostRule.lean). [PolyCost.stage](POLYNOMIAL_TIME_PROOF.md) now supplies this step. It requires a polynomial-time machine for precisely one application of Tape.rule at a variable level below the chosen height. The graph writer, number of levels, input symbol, path, packet indexing, spacing and final binary serialization have no other outstanding time hypotheses.

## Choosing the height

Fix a permitted scale r. For n vertex names, the capacity condition at a positive level i is
$$
 n\le 2^{w_i},\qquad w_i=(r^4)^{2^i}.
$$
The width identity follows by squaring at each level. Let $c_a(x)$ be the least nonnegative j with $x\le a^j$. Then the first sufficient positive level is
$$
 h=\max(1,c_2(c_{r^4}(c_2(n)))).
$$
Indeed each of the three power inequalities is equivalent to its ceiling-log inequality, including n equal to zero or one. [HeightCost.exact](FccHP/HeightCostExact.lean) proves equality to Coding.height. The scale r is a fixed power of two. If $r^4=2^k$, replace the middle log by $(c_2(x)+k-1)/k$ with integer division. [HeightCost.heightCost](FccHP/HeightCostSearch.lean) uses three existing base-two machines.

At every level through h, width is at most $\max(r^8,n^2)$ and the number of packets is at most $\max(2^{2r},n)$. Both estimates follow by monotonicity from the earlier [height bounds](FccHP/CodeHeight.lean). Each branching factor below h is at most the packet count at the next level. [HeightCost.shape](FccHP/HeightCostPackets.lean) implements the rate, width and packet count by capped iteration. The exponentiations used to obtain branching factors are only run below h. This distinction also bounds the field cardinality in Stage.

## Querying a leaf

The root is the little-endian vertex number padded to width $w_h$. [PathCost.root](FccHP/PathCostBinary.lean) computes each bit by iterated halving and reduction modulo two. It never constructs the full name capacity. A node stores an absolute packet address within its subtree and the current binary symbol. Its level is determined by the iteration clock.

At level i + 1 divide the address by the number of packets at level i. The quotient is the child port and the remainder the address in that child. [PathCost.child](FccHP/PathCostRule.lean) applies the one-level rule to the symbol and port. The node's final answer is unchanged by this step by the defining recursion of Coding.emit. [PathCost.trace](FccHP/PathCostTrace.lean) iterates for exactly h steps, storing the address in unary and the symbol as bits, bounding every state by $2^{2r}+n+1+r^8+n^2$ before the trace header. Removing the final address field yields the exact leaf. Only the previous node, source and clock are required at any one step.

## Printing one binary word

[WordPrint.word](FccHP/WordPrintWord.lean) accepts the six indexed columns of [the repeated graph](GRAPH_TIME_PROOF.md) and bit access to the vertex codes. At fixed r each packet contains two endpoint symbols of fixed bit width $r^4$. The packet printer is a fixed function of those bits. [WordPrint.choose](FccHP/WordPrintFixed.lean) constructs such a function by induction on the input bits. This existence proof allows very large constants that depend on the ratio.

Concatenate packet words within each strand. Emit the AB, BC and AC strands in this order, followed by seven idle strands per edge index. [WordPrint.blocks](FccHP/WordPrintGroups.lean) checks the split of the outer group, including its second index offset. A uniform loop appends a spacer to every strand. [WordPrint.crop](FccHP/WordPrintPadding.lean) removes just the final spacer, and also handles the empty list. Both free ends and the exact sequence of H and P letters are preserved.

## Scope and tests

[The exact quadratic field numbering and arithmetic](FIELD_TABLE_PROOF.md) now have machine proofs. [PolyCost.encoder](FccHP/PolyCostForward.lean) applies the completed Stage to obtain the word transformation directly. See [the reverse time proof](RECOVERY_TIME_PROOF.md) for the solution map.

Run `python3 -B path_cost_check.py` to compare the ceiling-log formula against direct capacity checks on small scales and to check the two-level path on a toy rule that records the chosen ports. The tests cover 180 height cases. The 4,096 leaf comparisons use a toy rule separate from the field calculation. Another 15 instances compare whole assembled strands against independently generated H/P strings, including the label wrap, both directions, empty lists and spacers of length zero, one and seven. Run `python3 -B word_checks.py` for the independent visit tests.

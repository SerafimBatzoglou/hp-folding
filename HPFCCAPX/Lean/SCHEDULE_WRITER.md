# Generating the scheduled word

This step specializes the [binary writer](WORD_PROOF.md) to the exact roles in [SEVEN](../SEVEN.md). No packing or fold is used to select the letters.

## Input and order

A [Family](FccHP/EdgeWords.lean) supplies a pair of $b$-bit strings for each packet of each edge, in three arrays AB, BC and AC. Here $b>0$, the number of packets per edge is $p$ and each array has $g$ edges. These arrays are the interface to the future graph and code construction. The writer makes sense also for inconsistent endpoint values on incident edges.

Write the $g$ AB strands, then $g$ BC strands, then $g$ AC strands, then $7g$ idle strands. Within each class use increasing edge index. [Family.word](FccHP/EdgeWords.lean) uses the exact FINITE spacer between consecutive strands. This fixes all choices of order before any fold is given. The outer index $i$ corresponds to AB edge $i$ for $i<g$ and BC edge $i-g$ otherwise.

## Reading the clock

A packet spans $108b$ chronological rows, with $q=216b$ marker types including idles. Start at type $2s+d\bmod q$ with plus orientation at chronological row $s$, where $d=0$ on edge strands and $d=1$ on idle strands. [ClockTick](FccHP/ClockTick.lean) proves that two steps of the cyclic marker successor give the next row, even at wraparound. The ordinary rule at two consecutive outgoing tags $a,b'$ is the permitted join of $a$ and the incoming arm $(b')^\mathrm{flip}$.

A [legal block](FccHP/LegalBlock.lean) records a nonempty list and its first and last signed tags. Reversing the list and flipping every tag preserves legality by symmetry of joins. Concatenating the block, its flipped reverse and itself uses two new joins. Their legality follows from designation of the outgoing arm at the last row and the incoming arm at the first row. [ForwardRows](FccHP/ForwardRows.lean) proves these designations for residues two and zero modulo three respectively. An excursion over a half-open interval of whole units thus gives the required three passes. Its first and final tags are the same as for a single pass.

## Tests and packets

[Roles](FccHP/Roles.lean) implements the four interval lists below. All unlisted units are read once forward.

| Role | Intervals traversed three times | Visits per test |
|---|---|---:|
| Donor | $[0,1),[3,4),[4,5),[5,6)$ | 42 |
| Other outer | $[0,4),[4,6)$ | 54 |
| Borrower | $[1,2),[2,3)$ | 30 |
| Other center | None | 18 |

The role selectors agree with the exact request and offer predicates of the [comparison proof](DONATION_PROOF.md). In particular the BC choice at B uses the complement of its first bit. [Span](FccHP/ProgramSpan.lean) records chronological endpoints and a length bound of three times the number of rows. It composes by concatenation. [BitWord](FccHP/BitWord.lean) uses the order $A_0,A_1,B_0,B_1,C_0,C_1$ and concatenates the bit schedules. [PacketStream](FccHP/PacketStream.lean) joins successive packets by the clock wrap lemma. Idle strands simply visit the odd types once in each cycle. The empty stream is legal as well.

## Consequences and scope

Every generated strand is legal, with length in visits at most $\lfloor 3qp/2\rfloor$. [Family.bounds](FccHP/EdgeWords.lean) now proves all four conclusions of Seven.statistics on the actual output, without hypotheses about the signed schedules. There are zero piece seeds and at most $20g$ program seeds. [Family.comparisons](FccHP/CompiledBounds.lean) uses these counts to specialize the exceptional-set theorem for every unrestricted fold of this one word.

The resulting Compares predicate still quantifies over schedules at actual letter indices. List legality alone does not identify the three visits used in a particular payment. To apply the comparison one must locate the absolute packet occurrences, prove their row and join descriptions, and classify the equal-tag joins at cut 1. That semantic step and the executable decoder are outstanding.

Run `python3 -B compiler_check.py` from this directory. The script runs a Lean fixture and reconstructs each expected signed visit separately by scanning the unit endpoints and inserting return and final passes as each excursion closes. It checks all 12,096 visits of ten strands with four two-bit packets. It avoids materializing the very large spacer strings. Their exact lengths and effects are checked symbolically in Lean.

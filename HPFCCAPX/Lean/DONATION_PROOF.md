# Recovering the three comparisons

[Fold.compare_packets](FccHP/ComparePackets.lean) and [Schedule.no_reuse](FccHP/NoReuse.lean) are the current Lean results for [SEVEN §5](../SEVEN.md). The first theorem starts with an arbitrary word and fold and gives the established bounds for the exceptional sets. Outside these sets, each type-zero reference with the required arm and [Schedule](FccHP/BitSchedule.lean) admits a comparison. The second prevents sharing outer packets between disjoint centers in the same schedule. No proofs for the generated word or a polynomial-time machine are included here.

## What the compiler must supply

Index the outer packets by their actual occurrences in the word, across **all** absolute packet numbers. Each outer label consists of its kind, AB or BC, and two entire bit strings. A center carries A and C strings. For $b>0$ bits the rows run from $0$ to $108b-1$, with the fixed plus-tag calendar. At bit $z$ and test number $t$ starting at zero, cut 1 is just after row $s=108z+18t+2$. This is the last type of unit 0.

* The central occurrence and all outer occurrences meet the [word definition of a strand](FccHP/Strand.lean). The row-zero center reference belongs to the central strand. Distinct occurrences have disjoint word indices on each row.
* At each required test, give the central strand's through visit $I$ and the three visits $A,B,C$ of an [opening excursion](FccHP/CutRoles.lean), with $I$ on row $s$ and $A,B$ on row $s+1$ in that strand. The word joins $I$ across to $A$ and joins $B$ back to $C$ on the incoming arms.
* [DonorsAt](FccHP/LocalRole.lean) is a local classification obligation. Given **any** two centers joined by a PP step on the two specified outgoing arms of row $s$, identify their order as the first and second of a closing excursion. Its third visit $J$ crosses to $K$, with $J\ne I$. Identify the actual donating outer packet, confirm it offers this test and place the first visit in its row-$s$ set. Here the two centers need only be within $3Mh+3h+6$ of the reference, where $h=108b$. A global classification of all such word joins would suffice.

This condition does not specify which donor will be found, require any particular turn to have an opposite turn, or assume equal endpoint strings. The current proof uses it only after locating the opposite pair. Discharging it and the other schedule fields for the binary compiler remains necessary.

## A local argument with one known through

Use the ordered [channel](CHANNEL_PROOF.md) and the [block theorem](EXCURSION_PROOF.md). The first visit $A$ is within $3h+3$ of its row origin. Its opposite through partner $I$ is within $3h+4$ on row $s$. Write this through as $i\mapsto j$. For some $\epsilon\in\{-1,1\}$, the incoming turn $B,C$ occupies $j+\epsilon,j+2\epsilon$ by contiguity.

Examine the site at $i+\epsilon$ on the outgoing side. It cannot cross. Indeed, the projection inequalities for two throughs and their order would put its partner at $j+\epsilon$ or $j+2\epsilon$, both already used. It must turn. It cannot turn to $i$, which already crosses. So it turns to $i+2\epsilon$. [Cut.anchored](FccHP/AnchoredTurn.lean) proves this for either sign and either alignment. No preliminary search for the second bounding through is needed.

Read the two centers $D,E$ at offsets $i+\epsilon,i+2\epsilon$ using [Cut.probe](FccHP/ProbeRow.lean). They are within $3h+6$ of their row origin, so the classification applies. If the closing excursion were ordered $E,D,J$, its third visit would be at $i$, contradicting $J\ne I$. Thus it is $D,E,J$, with $J$ at $i+3\epsilon$. In particular the donor and borrower have adjacent visits $D,I$. The through from $J$ goes to $j+3\epsilon$ by exact separation. This proves both ends of the gap directly and explains why no other pair can intervene. All positions used to reconstruct the triples fit inside the packet radius, including when the first or last central turn occurs near a packet boundary.

## Intrinsic lookup and the return direction

[TurnProbe](FccHP/TurnProbe.lean) gives a simplification of the manuscript decoder for this cut. It takes the three ordered word visits $A,B,C$ and their common signed arm tag. The first has a unique through partner $I$ in the word. Let $O$ be that partner's P tip, and let $X,Y$ be the P tips of $B,C$. The candidate tips for $D,E$ are
\[
                      O+(Y-X),\qquad O+2(Y-X).
\]
These are coordinates of the folded letters. No chart or row origin appears in this formula. Each tip determines its actual word middle by self-avoidance and uniqueness of the attached piece and center. [TurnProbe.unique](FccHP/TurnProbe.lean) shows that all successful readings agree.

The ordering just established gives the reverse query from $J,E,D$, whose answer is $C,B$. [Channel.reverse_probe](FccHP/ProbeChannel.lean) uses the second through and the opposite axial sign. Thus [Packet.donation](FccHP/Donation.lean) returns adjacency and an [Exchange](FccHP/Exchange.lean) with two reciprocal, unique lookups. These are relational specifications. [Lookup](LOOKUP_PROOF.md), [packing recovery](PACKING_DECODER.md) and [the time proof](PHYSICAL_TIME_PROOF.md) implement the searches and handle failed tests.

## All tests of all bits

A touching outer packet is visible and can be tracked on every row. [Packet.two](FccHP/TwoSides.lean) shows that at most two outer occurrences can touch the center anywhere. Three would put two on the same side, contrary to persistent order.

At the first bit, only AB can pay for the requested A test and only BC for the requested C test. These two neighbors therefore account for every request throughout the packet. For any bit, the A and C tests force the corresponding endpoint bits. Write $b_L,b_R$ for the two B bits. The AB packet offers $B_{b_L}$. Since both B tests are required, BC must offer $B_{1-b_L}$. Its definition gives $b_R=b_L$. All four offers are now distinct and required, so every offer by either packet is actually used. [Seven.recover_bits](FccHP/CompareBits.lean) proves these equalities of full strings and the payment claims.

[Packet.comparison](FccHP/PacketComparison.lean) also bounds the row-zero references of both selected packets by $6h+5$. [Fold.compare_packets](FccHP/ComparePackets.lean) weakens this to the manuscript radius $F$ while retaining the exceptional-set costs. For two centers selecting the same donor, consider its B test on bit zero. Both centers would consume it. The reverse query from that one actual donor triple would identify their second visits, impossible for disjoint center occurrences. This is [Schedule.no_reuse](FccHP/NoReuse.lean). It does not require the two inspections to agree on a coordinate system.

## Independent finite checks

Run `python3 -B probe_checks.py` from this directory. Separate enumeration tests both signs and nonzero shifts, including open windows without a second bounding through. It tests reciprocal lookup whenever the second through starts in the window, including 104 cases where that through exits the window. An independent set calculation checks all 4,096 assignments of six two-bit words, including whether every offer is consumed. The unbounded proofs above do not use these enumerations.

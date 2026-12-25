# Recovering a matching from an unrestricted fold

This finishes the matching and triangle-packing equivalence used in Sections 2–3 of [SOURCE](../../HPAPX/SOURCE.md). The [switch](TORUS_PHASE.md) and [gluing](TORUS_GRAPH.md) proofs give the local facts used here.

Let $M$ be an indexed collection of $m$ triples on three parts of size $n$. Require every element to occur. Different indices may give identical triples. A matching is a set of indices on which each coordinate map is injective. Put $g=315m+6n$.

## Perfect completeness

Given a matching of size $n$, use all lower faces of each matched gadget and all upper faces of each unmatched gadget. Every internal edge belongs to exactly one of these chosen faces, since its two incident faces have opposite orientations and the same gadget. For each part and each element, exactly one matched gadget uses it. This gives exactly one selected incident face on each shared rim edge. Each selected face is determined by its three edges and has exactly one AC edge. Reading the chosen faces by AC edge therefore gives a perfect packing in the actual edge arrays. See [cover_all](FccHP/TorusCover.lean) and [perfect_packing](FccHP/TorusPerfect.lean).

## Recovery with loss at most three times the packing deficit

Take any legal packing with $g-j$ triangles. [Torus.packed](FccHP/TorusChosen.lean) turns it into disjoint three-edge sets. There are $3j$ uncovered edges, called holes. Discard a gadget if it has any internal hole. Internal edges are private, so the number of discarded gadgets is at most the number of internal holes. All remaining gadgets obey the switch lemma. Keep the indices with the lower face at $(0,2)$ selected. Each kept gadget uses the rim edges of all three of its elements. If two kept gadgets shared an element, their selected faces at a fixed edge of that rim would coincide by disjointness, forcing the two indices to agree by face uniqueness. This proves [matching legality](FccHP/TorusMatching.lean).

To bound the shortfall, inspect **only part zero**. For each element mark one fixed rim edge. Distinct elements mark distinct edges. If a marked edge is covered, its covering face must be a lower face in an incident gadget, so the gadget was either kept or discarded. Each gadget accounts for at most one element of part zero. Thus, with $L$ the returned matching,
\[
 n\le |L|+\#\text{discarded gadgets}+\#\text{uncovered marked edges}
   \le |L|+3j .
\]
The two charges use disjoint sets of holes. [Torus.recovery](FccHP/TorusRecovery.lean) gives this inequality for every legal packing, without a small-error hypothesis. The one-part count sharpens the coarser estimate in SOURCE. [Torus.recoverScan_eq](FccHP/TorusScan.lean) proves the same result for an implementation that computes the hole set once.

## Composition

At most six occurrences per element give $m\le 6n$, $g\le1896n$ and at most $2268n$ vertex labels. Hence $5688Kj<g$ implies $K(n-|L|)<n$. [Torus.matching_family](FccHP/TorusFamily.lean) applies the [weighted graph theorem](GRAPH_FAMILY.md) with accuracy parameter $5688K$. For a nonempty family with positive part sizes it supplies codes for **one** word, chosen before any fold. All copies decode to legal matchings. For a fold meeting the theorem's ratio, each index in a perfectly matchable prefix has some copy with the preceding strict bound. The decoder can produce every copy without knowing which prefix is solvable. The deterministic construction and polynomial cost of the codes are separate obligations.

## Independent test

From this directory, after the Lean build, run `python3 -B recovery_check.py`. On two occurrences of the same triple, Python uses the original punctured graph to construct packings and checks their indexing, adjacency and disjointness against the 636 rows emitted by Lean. Lean then computes the matching for both perfect choices, one face deleted from each type of gadget in each choice, the two upper selections together, and the empty packing. This test exercises the executable definitions separately from the general proof.

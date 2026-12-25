# Turning computed proposals into a triangle packing

[Tripartite.deficit_to_packing](FccHP/PackingDecoder.lean) takes three edge arrays of length $g$, a common code, a positive bit count, an arbitrary FCC fold of the generated word, and two analysis scales. The output of the decoder is always an edge-disjoint triangle packing by edge ID. Graphs produced by the intended source reduction must also be simple, so distinct IDs within a class mean distinct graph edges. The quantitative statement separates geometric losses from failures of the code. It does not yet prove a small bound for the latter.

## Computation

Represent a packing by a function on the AC edge IDs. Its value is either absent or an ordered pair of AB and BC edge IDs. [Tripartite.decode](FccHP/PackingDecoder.lean) first runs the [two tip searches](LOOKUP_PROOF.md) for every AC occurrence. For each successful pair, [verified](FccHP/VerifyTriple.lean) checks the AB and BC index ranges, equality of both packet numbers to the AC packet number, and the three equalities of actual graph endpoints.

For each surviving proposal, compare both outside occurrences with the corresponding occurrences of every other proposal. Delete it if either comparison finds a duplicate. Equalities here include the packet number. Thus all conflict tests are within a phase, meaning one absolute packet number. [Thin.prune](FccHP/Prune.lean) computes both tests on the original set of verified proposals. No outcomes depend on a deletion order.

[Tripartite.phase_packing](FccHP/PhasePacking.lean) proves validity for every phase, regardless of what the geometry or codes guarantee. Choose the first phase attaining maximum size, or the empty packing when there are no phases. Neither the analysis scales nor the geometric exceptions nor the coding flags occur in the algorithm.

## Loss calculation

Let $n$ be the number of exceptional AC occurrences from [Family.recovery](FccHP/PacketRecovery.lean). For each of the $6g$ endpoint streams and $p$ positions there is an endpoint occurrence, with vertex name, absolute packet number, encoded symbol and reference site. Suppose $W$ is any set of these occurrences such that outside $W$, equal symbols with references at distance at most $2F$ imply equal vertex names and packet numbers. This is the exact [Consistent](FccHP/EndpointCode.lean) predicate.

On the geometrically good triples, an endpoint occurrence belongs to at most one triple. The AC occurrence is its index. On the sides this follows from no-reuse, including cross-comparisons. [Charge](FccHP/FlagCharge.lean) picks one flagged endpoint from every good triple meeting $W$. These picks are injective. This leaves at most $b=n+|W|$ excluded centers. Each remaining triple passes all checks. Indeed, apply consistency to the two comparisons at distance at most $F$ and the one between side packets at distance at most $2F$. The three endpoint equalities and a common packet number follow.

A proposal at one of the $b$ excluded centers can coincide with at most one remaining proposal on its AB occurrence. More explicitly, the AB projections of all remaining centers lost to AB conflicts form an injective image contained in the image of the excluded centers. Thus at most $b$ additional centers are lost on AB. The same holds on BC. No AC loss can occur by conflict, since there is at most one proposal per AC occurrence. The aggregate loss is at most $3b$. This improves the factor four in the manuscript.

Summing phase sizes counts all retained AC occurrences once. Writing $m$ for the largest size, [PhaseCount](FccHP/PhaseCount.lean) gives
$$
p(g-m)\le 3(n+|W|).
$$
All estimates are in integers, without division by $p$.

## Geometry for local codes

The [group distance proof](FccHP/GroupDistance.lean) bounds one packet length by $F$ and identifies the difference of successive first-middle indices with that length. A backbone step changes each coordinate by at most one. [StreamGeometry](FccHP/StreamGeometry.lean) bounds descendant references in a block of $L$ positions by $FL$ from the first reference. Two children within $4S$ have parents within $4S+2FL$. [ReferenceSites](FccHP/ReferenceSites.lean) proves that the map taking an endpoint to its site and endpoint bit is injective. At any level of a disjoint subdivision, selected first packets therefore have at most two references per site.

## Adversarial checks

Run `python3 -B packing_check.py`. It compares 759 phase outputs and 253 maximum choices with independent edge-set intersections on the complete tripartite graph with two vertices in each part. It exercises every combination of the two valid middle vertices and a missing entry for a phase, wrong kinds, wrong phases, endpoint mismatches and random mixtures. Changing a single middle vertex in a perfect packing can remove three candidates. This shows tightness of the deletion estimate for arbitrary proposals, without asserting attainability by a fold.

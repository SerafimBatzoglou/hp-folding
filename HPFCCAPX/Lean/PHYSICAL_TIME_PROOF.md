# Polynomial time for the physical decoder

[Physical.actual](FccHP/PhysicalGraph.lean) gives polynomial-time access to the exact triangle packing decoded from the generated graph, word and point function. The graph comes from the ordinary source circuit tape and fixed threshold parameters. The point routine is supplied by [ProbeCost.path](FccHP/ProbeCostPoints.lean). The theorem does not require injectivity, a good approximation or even a valid walk. In particular, the algorithm on bad inputs agrees with the existing decoder, including all ties and failed probes.

## Access to the packing

[Physical.Packing](FccHP/PhysicalSelection.lean) supplies the number of edges g and a uniform machine to decide $w(i)=\mathrm{some}(a,b)$ on computed AC, AB and BC indices. Quantification over a computed finite interval is polynomial by summing the zero-one indicators and comparing with zero. An absent row is one for which all $g^2$ possible pairs fail. Counting the present rows therefore gives the exact packing size. All queries are stable under further polynomial reindexing, so this representation suffices for the subsequent graph decoder.

## From graph to sites

At fixed precision the bit count per packet, the calendar and the possible action lists are fixed. [Physical.roster](FccHP/PhysicalRoster.lean) uses the six regenerated endpoint columns and code-bit access to dispatch on both labels of each requested edge packet. AB occupies the first g side indices and BC the next g. The AC group uses the center roles. The procedure can select a machine for each fixed pair of labels even when the chosen machine needs other variable inputs.

[The address calculation](FccHP/PhysicalAddress.lean) expresses the start of row i as the origin plus the sum of all earlier lengths plus i times the gap. Apply it once to strands and once to packets inside a strand, where the gap is zero. Lengths come from the actual serialization. The center origin equals the sum of the lengths of the $2g$ outer strands plus $2g$ gaps. This follows by subtracting the assembly length of the center and idle suffix from the total length and also holds for $g=0$.

Induction on the list of tags shows that shifting a packet's origin adds the same constant to each marker and each tip of its ordered port lists. Thus the port shapes and local offsets can be taken from fixed tables. [Physical.siteTest](FccHP/PhysicalPredict.lean) uses the exact one-port and three-port pattern of Fold.predict. If present, read the tip of the first list and add the difference of the last two tips of the second list in the prescribed order. For each side, compare this predicted point with the tips of the corresponding port list. A failed prediction gives no hits.

## First match, collisions and phase

[The search order](FccHP/PhysicalGrid.lean) is increasing $j+p i$ for side row i and packet j. A given side is the result just when its hit test passes and every strictly earlier test fails. This is a bounded universal test even when many points coincide. [Physical.candidate](FccHP/PhysicalCandidate.lean) applies it separately to the A and C requests at bit zero.

Check the AB and BC halves, equality of the packet numbers and the three endpoint equalities. [The pruning lemma](FccHP/PhysicalPrune.lean) proves that a verified pair survives precisely when every verified proposal sharing either side comes from the very same center. A shared side includes the packet number. Since verified proposals preserve this number, the search for conflicting proposals can be restricted to the current phase. Count the retained AC rows at each phase and choose a maximum count, with the earliest index winning all ties. The proof uses the actual List.argmax specification. If the phase list is empty there is no output pair.

[Physical.decode](FccHP/PhysicalDecode.lean) composes these computations for any generated graph, and Physical.actual instantiates the theorem with the repeated graph and the deterministic field code. The nesting depth of the scans is fixed. No recursive oracle for the original folding problem is used.

## Checks and composition

Run `python3 -B lookup_check.py` and `python3 -B packing_check.py`. The first independently computes addresses and tip matches on artificial point data and compares 160 probes and 20 candidate pairs, including 85 absent results. The second compares 759 phase packings and 253 largest selections against direct conflict counting. These tests supplement the universal cost and agreement proofs.

[Physical.realize](FccHP/PhysicalProjection.lean) now has two explicit obligations. Projection reads the Boolean string at the protected input locations from the decoded packing. Correction computes the exact protected decoder on an arbitrary received string. The acceptance check of that witness against its own threshold circuit is already charged by [Physical.verify](FccHP/PhysicalProtected.lean). [CorrectCost.correction](CORRECTION_TIME_PROOF.md) and [ProjectCost.projection](PROJECTION_TIME_PROOF.md) discharge both obligations.

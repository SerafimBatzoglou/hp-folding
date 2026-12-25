# From threshold graphs to the square lattice

## Route and status

The two [geometric inequalities](EXTERIOR.md#both-geometric-bounds) are checked locally. [Bridge.transfer](SquareHP/ThresholdTransfer.lean) now checks the argument through threshold selection given Threshold.Source. The pinned source is the companion cubic project at [5140fbd](https://github.com/SerafimBatzoglou/ai-math-papers/tree/5140fbdf392b762d4fcb748cb49126cfa2de904e/HPAPX/Lean). It uses the same Lean, Mathlib and NP library revisions. Its circuit tester, occurrence bound, packing witness, weighted graph union and machine proofs precede the choice of a lattice. The numerical thresholds there use integers with a dyadic target ratio. This is an alternative implementation of the geometric weighting in [APX](../APX.md). The imported lemmas share the tester proof. [PhysicalTransfer](SquareHP/PhysicalTransfer.lean) now checks the complete approximation implication on unrestricted square folds. The [machine proof](MACHINES.md) supplies the running times for those same maps.

## The intermediate instance

Use the graph of the whole weighted union, with $g>0$ edges in each of the three classes AC, AB and BC. Treat the three classes of **edges** as the three matching classes. A triple is the three indices of a triangle, in this order. A packing in CubicHP.Graph.Packing forbids reuse of an edge of any class, exactly the required matching property. Sharing a graph vertex is allowed.

Enumerate valid triples in index order by testing the three endpoint equalities. Degree at most 36 gives at most $36^2$ possible AB and BC choices together for each AC edge, even ignoring equality at B. Thus at most $1296g$ triples survive. Pad the list to at least $g$ entries with copies of $(0,0,0)$. An edge packing gives a feasible matching of the same cardinality by using only the real entries. In the reverse direction discard padding, then read the triples. At most one padding entry could occur in a matching, even if the graph contained no triangles. This costs at most one on the whole union, independently of the number of tests and copies. Padding does not require finding a triangle.

## Numerical interface

Let $B=2^r$ and assume $B\le g$, as follows from the weighted construction's $2^{2r}\le g$. Let $p$ be any comparison packing. For a square fold at ratio $1+a/B$, $a\le2$, let $t$ denote the deficit of the decoded edge packing. The [checked decoder inequality](SquareHP/DecoderLoss.lean), the extra unit for padding and $m\le1296g$ imply
\[
 B t\le16000\big(5256B(g-|p|)+2\cdot20\,000\,000\,000\cdot1296g\big)
       +8\,003\,139 B
 \le10^{18}\big(g+B(g-|p|)\big).
\]
This coefficient fits inside the existing $(10^{50}+192\Delta)r^{28}$ for $r\ge4096$. The exact target is the last inequality of CubicHP.Threshold.squeeze. With the weighted comparison packing and the two inequalities of Threshold.Ready this implies that some copy of the last feasible test is decodable. The converter need only try all copies, verify candidates and retain the best one including its initial feasible solution. The last feasible test is used in the proof alone.

## Verification record

[TripleList](SquareHP/TripleList.lean) and [TriplePacking](SquareHP/TriplePacking.lean) prove both conversions and the one-entry bound. The proof of existence may choose real indices for a comparison packing. The reverse map explicitly filters indices and reads the list. [Triangles](SquareHP/Triangles.lean) checks the actual ordered product, the three tests, absence of repeated entries and the bound by counting the two fibers of the companion's vertex occurrence map. [GraphList](SquareHP/GraphList.lean) defines the square word and solution conversion and proves the displayed estimate. [GraphEstimate](SquareHP/GraphEstimate.lean) applies the companion's calibrated inequality.

[WeightedGraph](SquareHP/WeightedGraph.lean) uses the same total, serial indexing and component projections as the pinned source. A prefix of perfectly packable tests gives a comparison packing leaving exactly the later mass uncovered. If $x$ is the mass of the final test in this prefix and $q_0$ is the source recovery denominator, the calibrated estimate gives $q_0 t<x$. Projecting to the copies of that test and adding the deficits shows some copy has deficit strictly below its size divided by $q_0$. The source contract turns that packing into a witness. [ThresholdTransfer](SquareHP/ThresholdTransfer.lean) tries all copies, and the companion's selection theorem gives the claimed ratio. [TestCircuits](SquareHP/TestCircuits.lean) discharges this source contract.

## Every APX source task

A source task has binary candidates and a maximization or minimization objective. Its APX data include a solution length polynomial, deterministic polynomial-time feasibility and value machines and a polynomial-time seed of integer approximation factor $A\ge1$. At each rational factor $x>1$ use the companion's order isomorphism ratioIso and its threshold count. If $x\ge A$ the baseline already suffices. In the finer regime the chosen integer precision $v$ satisfies $1+1/v\le x$. The allowed target factor is at most $1+1/2^r$ for the companion's parameter $r$. Multiplying the ratio inequality by $2^r$ yields exactly the square approximation predicate needed above. [RequestedRatio](SquareHP/RequestedRatio.lean) and [BatchProcedure](SquareHP/BatchProcedure.lean) combine these implications. All comparisons use inequalities against every feasible source solution, so the argument also covers zero objective values.

The test circuits are built from the specific feasibility and value machines, with the seed and candidate length bound for the current input. [TestCircuits](SquareHP/TestCircuits.lean) uses the proved fixed amplifier, bounded-occurrence transformation, packing construction and witness recovery via Amplify.threshold_source. [Bridge.all_tasks](SquareHP/PhysicalTransfer.lean) obtains the needed finite state enumerations from the APX data and applies the compiler's test equivalence. For one source hardware choice and **all** factors and inputs, the same procedure produces the word and solves from its fold. The result is feasible even on a poor fold. On every qualifying fold the output meets the requested source ratio. This proof has no tester, graph or extraction premise.

## Binary square walks

Write each H as 1 and each P as 0. A solution has three bits per step. The first bit is zero, the second selects the horizontal or vertical axis and the third selects the positive or negative sign. To share the existing direction parser, [Plane](SquareHP/Plane.lean) embeds each site $(x,y)$ as $(x,y,0)$ and relabels the word in order. The parser rejects invalid directions, incomplete codes, length mismatches or a repeated site. [BinaryWalk](SquareHP/BinaryWalk.lean) additionally rejects any walk with a nonzero third coordinate anywhere. Checking only the last site would allow excursions out of the plane.

The obvious projection is an inverse on flat sites. The two ordinary integer coordinates then determine every unit step and every adjacency. The bijection on word indices preserves order and H membership. Mapping the two finite contact sums along that bijection proves equality of scores, including the exclusion of consecutive positions. Encoding an unrestricted square walk by differences and decoding it reconstructs it up to translation. Translation preserves all contacts. Thus every physical score is represented by a feasible string of length $3(|w|-1)$, with natural subtraction for the empty word. Conversely every feasible string yields a physical square walk of exactly its binary value. [Binary.performance](SquareHP/BinaryObjective.lean) proves equivalence for every rational factor.

The solution map returns the baseline on malformed strings and otherwise applies the graph reduction to the decoded square walk. [Binary.binary_transfer](SquareHP/SquareMaps.lean) proves that the actual pair of binary maps has the required output and approximation behavior on every task. Binary.Correct also requires a feasible result on malformed input. The map record and time predicate are generic. The correctness predicate and binary objective are specific to square HP. The proof never invokes cubic HP hardness.

[Sanity.lean](Sanity.lean) checks exactly one HH contact on the three-edge square path, accepts the empty solution for the empty word, rejects a partial code and an immediate backtrack, and rejects a third-axis move accepted by the companion decoder.

## Machine proofs

The [machine composition](MACHINES.md) uses the actual binary objective above. The polynomial-time square verifier, the square generator and the selection predicate for a decoded walk are all checked. [SquareHardness](SquareHP/SquareHardness.lean) combines them with correctness.

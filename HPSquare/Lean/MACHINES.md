# Machines for the square reduction

## Verification of the target problem

The binary solution for a word of length $n$ has length $3\max(0,n-1)$, bounded by $3n$. Run the verified three-axis parser and test the third coordinate at every position. The finite universal test uses the third signed count in the computed prefix sum of directions. Correctness on a rejected string is immediate from the parser result. On an accepted one the visited coordinates equal these prefix sums. Thus the conjunction gives exactly the predicate of [Binary.decode](SquareHP/BinaryWalk.lean). [PlaneTest](SquareHP/PlaneTest.lean) proves the identity of the two Boolean tests.

On a feasible string compute the cubic contact sum for the corresponding flat walk. The [plane projection proof](SquareHP/PlaneFold.lean) identifies that sum with the square score. This is valid because all third coordinates are equal and the relabeling of the H indices is an order-preserving bijection. [SquareVerifier](SquareHP/SquareVerifier.lean) gives a polynomial length bound and deterministic polynomial-time single-tape machines for feasibility and binary value. It proves the verifier property for the target independently of the reduction.

## From matching lists to the APX statement

The companion library's Stack.Fast means one finite stack program with a polynomial time bound for each fixed value of a designated key. Its machine translation supplies deterministic single-tape programs. In the reduction the key is the rational request. Stack.fix hardwires that request to give an ordinary polynomial time bound. The source graph machine and its decoder are from the [pinned library](SOURCE.md#route-and-status).

* [GraphIO](SquareHP/GraphIO.lean) spells out two graph programs. The first writes the word. The second returns either failure or a bit vector of the selected edge triples. The identities with the binary maps hold even for an empty graph. The actual source graphs are nonempty.
* [GraphComposition](SquareHP/GraphComposition.lean) runs the verified weighted graph constructor, uses the two graph programs and feeds the vector into the companion's machine for restricting to all copies and recovering candidates. On failure the list of candidates is empty. The selector then returns the seed. On success the order of candidates agrees with the definition in the approximation theorem. Thus uniform generation of the graph programs suffices for both source maps. [GraphPrograms](SquareHP/GraphPrograms.lean) supplies the ratio and inverse programs unconditionally. Its implication from the graph programs to effectiveness uses the existing verified selector, table length bound and stack compilation.
* [TriangleRows](SquareHP/TriangleRows.lean) tests the actual three endpoint equalities from indexed edge queries. [TriangleTable](SquareHP/TriangleTable.lean) tabulates the resulting lists in three nested loops over AC, AB, BC. Flattening gives the same list as filtering the product in the geometric proof. Empty outputs contribute no rows. Access outside the list returns the padding triple, and the row count of the matching input is the maximum of the list length and $g$. This is [from_graph](SquareHP/InstanceData.lean).
* For any set of selected indices, [TriangleMask](SquareHP/TriangleMask.lean) tests membership of a triple by existential search over the unpadded table. A positive result requires both a selected index and entry equality. This is precisely membership in the image of the real selected indices. Enumerate triples in the machine's graph order and use the test for every bit. Even if the padding triple is a real triangle, only a real index can produce that bit.

[Binary.IO.list_sufficient](SquareHP/ListInterface.lean) composes all the steps above. It handles zero graph size and invalid binary answers separately. Its two hypotheses are the fields of **ListPrograms**. Given access to the two sizes and the three columns of the matching list, uniformly write the actual binary HP word. Given the same data and a successfully decoded square walk, uniformly decide membership at a queried index in the exact output of Instance.decode. In both cases polynomial time in the tape length is required at fixed key. The following sections prove both fields.

## The word printer

[Described.write](SquareHP/PrintWord.lean) proves the first field for every input tape and key. The only data supplied are the list sizes and column access specified in [Described](SquareHP/InstanceData.lean). The proof constructs a program using the following operations on the literal definitions.

1. Use two unary counters for the positive and negative parts of each integer. [PrintIntegers](SquareHP/PrintIntegers.lean) multiplies by splitting the four cross products between the two counters. Division by 2 rounds the positive part down and the negative magnitude up. Division by 4 works the same way. This implements Lean's Euclidean division also on negative odd numbers. Exponentiation is iteration for a **fixed** exponent. [PrintScales](SquareHP/PrintScales.lean) computes all the large integer scales and the signed codes with those operations.
2. [PrintStock](SquareHP/PrintStock.lean) locates each group by quotient and remainder in the consecutive blocks of frames, tokens and covers. The third block may be empty. Query the three input columns, compute the labels and sum the frame widths over the first block. [PrintRadii](SquareHP/PrintRadii.lean) supplies every radius and half-movement, including the exceptional inter-piece lengths.
3. [PrintSlots](SquareHP/PrintSlots.lean) divides the displacement from the base link by the pitch and checks exact reconstruction. Only an exact slot uses the six ordered tests in kindAt. The two movement slots, the code and both activation slots feed the distance map with their actual indices. Sum the central anchor interval for the wall length. [PrintWord](SquareHP/PrintWord.lean) then computes every bridge and within-row distance.
4. [PrintJoins](SquareHP/PrintJoins.lean) computes all 21 row lengths and both exterior scales from these distances. [PrintArms](SquareHP/PrintArms.lean) finds the greatest row index at most 20 whose start is at most the queried rank. This equals the least end beyond the rank with fallback 20, even beyond the last H. Use the join at a row end and reverse the within-row index in the second block.
5. [PrintTape](SquareHP/PrintTape.lean) sums gap prefixes. For every index from zero **through** the last tick, emit one iff some H rank strictly below the H count has this tick. The final tick determines the length and does not add an H. This agrees with the exact map from the geometric word to binary.

In each bounded loop the bound itself has a verified unary program, and the nested program has access to the original tape and the loop index. The stack library therefore proves polynomial time without enumerating an astronomical example. The polynomial degree and constants make this a complexity result, with no claim of practical running time.

## Geometric observations and repair

On a successful binary parse, [ReadAtTime](SquareHP/ReadAtTime.lean) identifies each site with the first two coordinates of the computed prefix sum of step vectors. It tests the index against the actual word length, returning zero beyond it, exactly as Fold.atTime does. Thus calls on total index functions need no additional domain promise.

[ReadMarkers](SquareHP/ReadMarkers.lean) recovers the marked indices from the base link, pitch, arm starts, orientation and prefix ticks of the word printer. [ReadCoordinates](SquareHP/ReadCoordinates.lean) reads the chart from three sites, with the horizontal direction winning ties exactly as in the geometric proof. After exchanging axes and applying the two signs, it computes the chart displacement and adds the fixed horizontal correction. [ReadCenters](SquareHP/ReadCenters.lean) also reads each piece direction and straightens its centers using the sum of nominal consecutive radius pairs. The wall tolerance uses a positive divisor and Euclidean division.

[ReadPacking](SquareHP/ReadPacking.lean) checks the unit direction, step equations, containment inequalities and every cross-piece separation by bounded universal tests. [ReadScene](SquareHP/ReadScene.lean) gives the actual indexed data for these checks on every accepted fold, regardless of its score.

For $b=2m+2q$ keep one deletion bit per label. On pair $(i,j)$ leave the vector unchanged if either bit is set or the test passes. Otherwise set both bits. [DeletionBits](SquareHP/DeletionBits.lean) proves the bit update. In a right fold over a range of length $b$, after $d$ steps we have processed exactly the suffix starting at $b-d$. The next index is $b-(d+1)$. The stack iterator uses a state of length exactly $b$. [DeletionFold](SquareHP/DeletionFold.lean) proves the suffix identity and the time bound. Nest this twice for the right fold over the Cartesian product, **including the diagonal**, to obtain [DeletionPairs](SquareHP/DeletionPairs.lean). The resulting set is contained in the range, so queries beyond the bit vector return false. [Reading.removed](SquareHP/ReadRemoval.lean) computes membership in exactly the set used by the loss proof.

## Final selection and conclusion

[ReadSpans](SquareHP/ReadSpans.lean) recovers both horizontal endpoints for all types of pieces. Use radius and center at indices zero and length minus one. The smaller endpoint uses the first center exactly when the axis has first coordinate one. This agrees with the definition even on a piece that will be deleted. For integer half-open intervals the test for a hit is exactly
\[
 \max(\ell_i,\ell_j+a)<\min(h_i,h_j-a).
\]
The larger lower endpoint is itself a witness in the positive case. This strict test rejects a shared endpoint and empty intervals.

For a queried frame $j$ count token $i$ when all four conditions hold.

* The index belongs to the token block and survives the scan.
* Frame $j$ belongs to the frame block and survives the scan.
* The interval of $i$ hits the trimmed interval of $j$.
* No surviving frame of index less than $j$ passes that hit test for $i$.

[FirstHit](SquareHP/FirstHit.lean) proves the equivalence with the full decoder. In one direction a counted token was retained and its chosen frame is the minimum candidate. In the other direction the hit witnesses that the token is not free, since the trimmed interval is contained in the union of kept intervals. The index test gives precisely the minimum of the nonempty candidate set. Thus the decoder's fallback value for an empty candidate set can never create a count.

[ReadChoices](SquareHP/ReadChoices.lean) implements that test and sums its indicator up to the end of the token block. Accept exactly a frame with count three. [ReadSelected](SquareHP/ReadSelected.lean) instantiates it with the proved deletion procedure and the physical walk. This discharges the second field of ListPrograms. The first was proved in Described.write. The result [square_hp_apx_hard](SquareHP/SquareHardness.lean) follows by list_sufficient. The expanded square_hp_reduction packages the verifier and the same effective maps with the physical guarantee for all folds.

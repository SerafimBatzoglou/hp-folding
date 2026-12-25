# One word for a whole family of packing instances

[Tripartite.graph_family](FccHP/GraphFamily.lean) is the combined graph-side theorem. Its parameters are a positive number $J$ of graphs, each with positive edge count $s_i$ in each of the AB, BC and AC arrays, and at most 36 endpoint occurrences per vertex ID. The IDs in each graph are integers below $n_i$. The conclusion is [PrefixGuarantee](FccHP/GraphFamily.lean), using the explicit $r$ from [GradeIndex](FccHP/GradeIndex.lean) for recovery constant $C$ and precision index $\ell$.

There is a single code and hence one binary word, independent of which graphs are packable. For **every** unrestricted fold of ratio at most $1+2/2^r$, decode once and project the result to all copies. For each $i$ such that every graph from zero through $i$ has a perfect triangle packing, at least one projected packing of graph $i$ has fewer than $s_i/C$ missing triangles for $C>0$. All the projections are valid packings, even on other graphs and on folds outside the approximation guarantee. The decoder never uses the auxiliary packings. The theorem itself uses the division-free strict inequality $C(s_i-\lvert p\rvert)<s_i$.

## Disjoint union

The [integer copy counts](GRADED_PROOF.md) are $c_i$. For edges enumerate
$$
(i,j,x),\qquad 0\le i<J,\quad 0\le j<c_i,\quad 0\le x<s_i,
$$
in lexicographic order, with the same numbering for each of the three edge arrays. Use an independent enumeration with $x<n_i$ for vertices. [ListNumber](FccHP/ListNumber.lean) constructs the bijections by index search and indexed reading. Every tuple occurs in the list. The length is the cardinality of the tuple type, so surjectivity gives injectivity, proving the searches and reads are inverse. The [repeated graph](FccHP/CopyNumbers.lean) replaces each endpoint by its vertex number in that copy. The copy labels keep distinct vertices separate even when the underlying vertex IDs are reused.

[BatchGraph](FccHP/BatchGraph.lean) proves that the projection of a triangle to any one of its edges identifies the copy. In detail, the A and C equalities force the AB and BC edges to be in the AC copy. Injectivity of that copy's vertex map recovers the three local equalities. Conversely a local triangle maps to a triangle. For each global vertex the [endpoint count](FccHP/BatchDegree.lean) is bounded by the local count. Each of its incident streams comes from the same copy by the vertex numbering and the explicit AB, BC and AC offsets. This preserves the bound 36 without a factor for the number of copies.

## Accounting for the two packings

[BatchMerge](FccHP/BatchMerge.lean) unions arbitrary local packings. For a perfectly packable prefix through $i$ choose perfect packings there and the empty packing elsewhere. The number of missed triangles is at most $\sum_{k>i} c_k s_k$. This is the comparison packing for [Tripartite.threshold_word](FccHP/ThresholdWord.lean).

[BatchRestrict](FccHP/BatchRestrict.lean) takes the decoder's global selection, reads each local AC entry and looks up both selected side edges in the same copy's number table. By the triangle argument both searches succeed for every selected AC entry. Distinct centers still have distinct side edges. [BatchCount](FccHP/BatchCount.lean) writes each missing count as a sum of indicators and reindexes by the edge bijection. Thus for global count $m$ and local counts $m_{kj}$,
$$
m=\sum_k\sum_{j<c_k}m_{kj}.
$$
The graded estimate gives $Cm<c_i s_i$. If all $c_i$ copies missed at least $s_i/C$ triangles then $Cm\ge c_i s_i$. This proves [CopyExtract](FccHP/CopyExtract.lean) and hence [PrefixWord](FccHP/PrefixWord.lean). No algorithm has to identify the prefix in advance.

## Size, tests and scope

For fixed $r,J$ the [total edge count](FccHP/GradeWeights.lean) is linear in the sum of the input edge counts. Each $c_i$ is at most $Z+1$, giving the polynomial bound $(Z+1)\sum n_i$ on the vertex count. If $n_i\le6s_i$ the repeated vertex count is at most six times its edge count. The [word length](FccHP/GraphLength.lean) is at most the fixed coefficient times the square of the sum of vertex and per-kind edge counts plus one, with the one included before squaring.

Run `python3 -B batch_check.py` for an executable cross-check. [BatchCheck.lean](BatchCheck.lean) emits the actual tables, global selections and projections for four unequal graphs, using $r=1$ only for a small enumeration fixture. The Python checker reconstructs all possible triangles from endpoint IDs. It checks 26 copies, 243 vertex names, 81 triangles, 53 selections and 28 misses. The graded estimate is separately proved for its stated large parameter range.

This theorem uses [deterministic code generation](TOWER_PROOF.md). The graph projections feed into [witness recovery](VERIFIER_PROOF.md). [The machine proofs](TIME_PLAN.md) and [full reduction](CERTIFICATE.md) use this theorem.

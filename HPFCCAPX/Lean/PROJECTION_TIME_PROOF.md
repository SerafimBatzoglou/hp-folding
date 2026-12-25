# From the decoded packing to protected bits in polynomial time

[ProjectCost.projection](FccHP/ProjectCostProjection.lean) proves the exact predicate [Physical.Projection](FccHP/PhysicalProjection.lean). Fix the rational factor $R>1$, threshold count $K$ and level $u$. Given the original circuit tape, a polynomial-time membership test for the global selection, and a threshold index, compute the list of bits read at the protected inputs. No approximation promise or knowledge of the last successful threshold is used.

## Recover one copy

Let $g_i$ be the size of one edge array for threshold $i$. In its copy $j$, edge $a$ has global number

$$I(a)=\mathrm{offset}_i+jg_i+a.$$

[The restriction lemma](FccHP/ProjectCostCopies.lean) proves that a local AC row $x$ selects $(y,z)$ precisely when the global row $I(x)$ selects $(I(y),I(z))$. Indeed the local inverse lookup succeeds with $a$ exactly on the number $I(a)$, by injectivity of the numbering. A partner from another copy therefore cannot masquerade as a partner in this copy. The forward writer's [offset and size procedures](GRAPH_TIME_PROOF.md) compute these numbers.

For the [torus gadget](TORUS_RECOVERY.md), directed arcs are equal exactly when both ordered vertex identifiers agree. Each chosen face is a set of three such arcs. Check equality with a proposed lower face by testing both inclusions, even on inputs with repeated arcs. [The search](FccHP/ProjectCostChosen.lean) ranges over the three local edge indices, testing membership in the restricted selection and then the desired predicate on the corresponding face. Each index has $g_i$ possibilities. An arc is a hole if it belongs to the edge pool and belongs to no chosen face. Pool membership is a search through the three edge arrays.

For each matching option, test every torus position and side. A missing internal edge occurs if the down face and its adjacent up face are present in the gadget and their common arc is a hole. Retain the option exactly when this never happens and the lower face at $(0,2)$ is chosen. The position and side sets have fixed size. [ProjectCost.torus](FccHP/ProjectCostTorus.lean) uses the equality of the scan and mathematical recovery rules. This gives the exact answer even when the recovered matching is small.

## Choose the assignment and read the graph

For each variable, scan its occurrences. [Decode](FccHP/ProjectCostDecode.lean) false if some occurrence has its false choice in the recovered matching, true otherwise. For each clause, compare the three assigned bits to the three signs and count a failure precisely when all three comparisons fail. Start with the all-false assignment and scan the copies in their specified order. Replace the incumbent only on a strictly smaller failure count. After $j$ steps the state equals the original left fold on the first $j$ assignments. [ProjectCost.pickCost](FccHP/ProjectCostBest.lean) implements this as a bounded iteration with one bit per variable. The copy count comes from the same computation as the writer.

Undo occurrence splitting by counting true and false assignments in the fiber of each original variable. The [vote](FccHP/ProjectCostVote.lean) is true only for a strict true majority. A tie and an empty fiber both give false. Keep the old variables and discard the auxiliary ones using the proved clause numbering. At each designated graph input obtain the addressed variable $a$, read positions $4a+j$ for $0\le j<4$, convert those four bits back to a symbol, and [apply the input's reading table](FccHP/ProjectCostRead.lean). The result is precisely the protected received word.

## Composition

All variable searches use polynomially bounded dimensions from the compiled graph. The finite torus and four-bit symbol operations have fixed size. The copy loop stores its assignment explicitly. These facts supply the bounded-machine proofs for every stage. [ProjectCost.realize](FccHP/ProjectCostProjection.lean) then uses [correction](CORRECTION_TIME_PROOF.md), verification at the originating circuit, [physical decoding](PHYSICAL_TIME_PROOF.md) and [the final source scan](RECOVERY_TIME_PROOF.md). It supplies both transducers for every source algorithm and every rational factor above one.

## Independent checks

The scripts named below compare the component routines with separately written finite computations. The cost proofs apply to all inputs.

* **torus_check.py** checks 945 internal and 18 rim edges, reaches 636 triangles and detects all 1,272 single flips.
* **recovery_check.py** constructs eight packings independently and checks the recovered matching, including internal damage and empty selection.
* **clause_check.py** checks 27 formulas, 2,394 triples and 5,078 decodes, including 3,698 exhaustive cases.
* **split_check.py** compares 1,455 expanded clauses and 1,680 assignments on seven formulas.

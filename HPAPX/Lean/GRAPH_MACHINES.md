# From matching tables to tripartite graphs and back

[**Patches.reduction**](CubicHP/StackPatchReduction.lean) proves two
polynomial-time algorithms on the single-tape machine model. The first
reads the [matching table](MATCHING_MACHINES.md) and writes the glued
graph. The second reads that matching table and a triangle mask and
writes the selected triple indices as a bit vector. Both use exactly the
maps in the [combinatorial proof](MATCHING.md).

For a covered system with $p$ triples on three parts of size $n$, with
at most six occurrences of each element, the graph has degree at most 36
and $g=27p+6n\le168n$ edges of each type. A perfect matching gives a
perfect packing. From any packing of size $g-j$ the algorithm returns a
matching of size at least $n-4j$. The combinatorial hypotheses are used
for these guarantees. The selection program also has defined behavior
on arbitrary subsets of edge triples.

## Forward program

Read $n$, $p$ and the rows $S(t,0),S(t,1),S(t,2)$ from the counted
[triple table](CubicHP/StackTripleTable.lean). Coverage supplies an
incident triple for each element in the mathematical definition of
[the graph](CubicHP/GluedGraph.lean). No incident-triple choices appear
on the input tape.

[Placement](CubicHP/StackPatchPlace.lean) uses a common formula for
edges ($d=27$) and vertices ($d=6$). For a local index $i<d$ in
patch $t$, return $dt+i$. Otherwise write $i-d=2h+b$ and return

$$dp+2(hn+S(t,h))+b.$$

The formula follows by expanding the sum and product numberings in
[Patch.number](CubicHP/Glue.lean). The row lookup is needed only in the
second case. A vertex number is relative to its color.

For each global edge index $e<g$ and each type, use the following
[two cases](CubicHP/StackEdgeBlocks.lean).

* If $e<27p$, divide by 27 to obtain the patch and local edge.
  Take the two entries in the [fixed table](CubicHP/Torus.lean)
  and apply vertex placement to each.
* Otherwise write $e-27p=2(hn+x)+b$. Read $h$ by division by
  $2n$, then split the remainder into $x,b$ by division by 2.
  The endpoints have numbers $6p+2(hn+x)+b$ and $6p+2(hn+x)+b'$
  where $b'=b$ for AB and BC and $b'=1-b$ for AC. A valid shared
  index already implies $n>0$. With no rows and $n=0$ the output
  table is empty.

For correctness of the second case, take any incident triple for
element $x$ of part $h$. Its rim edge with bit $b$ has number $e$.
By **Patch.pair_edge** it gives the global endpoints. Both entries of
the [local rim pair](CubicHP/TorusFacts.lean) have the same part $h$,
so substituting $S(t,h)=x$ eliminates the chosen triple.
[**Patches.independent**](CubicHP/StackRimPair.lean) also proves that
changing the whole coverage witness leaves the pair function unchanged.

[The lookup program](CubicHP/StackEdgeLookup.lean) uses polynomial
unary arithmetic and selection from fixed finite tables.
[**Graphs.emit**](CubicHP/StackGraphTable.lean) tabulates the results
as $g$ self-delimiting rows in **AB, BC, AC** order. Each row pairs
the first endpoint pair with the pair of the other two pairs. Each
endpoint is unary. Thus there are linearly many rows, each of linear
size in $p+n+1$. The machine time bound follows by the verified
composition and table construction rules.

## Reverse program

The [mask](CubicHP/StackTriangleBits.lean) has one bit for each possible
edge triple, in **AC, AB, BC** order. The triple $(i,j,k)$ has position
$(ig+j)g+k$. The different orders in the graph and mask representations
agree with the original definitions of a graph and a packing.
[Membership access](CubicHP/StackSetBits.lean) is correct by injectivity
of the numbering, including when the mask contains nontriangles.

At each patch $t$ test the 33 local triples
$(i,\mathrm{vab}(i),\mathrm{vbc}(i))$ after applying edge placement to
all three coordinates. Write one if every test succeeds. This is
[exactly the definition](CubicHP/Intact.lean) of the selected subset.
[**Patches.choose**](CubicHP/StackPatchSelected.lean) proves the program
by a fixed conjunction and a variable tabulation over the $p$ patches.
The mask has cubic length and each indexed read is polynomial.
For actual packings the [loss proof](CubicHP/MatchingLoss.lean) charges
at most three damaged gadgets and one uncovered first-part element per
missing triangle.

## Composition and checks

[**Pins.graphs_fast**](CubicHP/StackGraphFamily.lean) generates all
threshold graphs in order for the supplied request and original source
input. [**Patches.withGraph**](CubicHP/StackGraphQuery.lean) retains the
source data while replacing a mask by the matching selection. The
identities **Pins.parts_eq** and [**Pins.retrieve_eq**](CubicHP/StackGraphRecovery.lean)
identify both maps with the original reduction. **Pins.graph_source**
supplies the two uniform programs with polynomial time at every fixed
request for each APX approximation witness.

[The emitter](EmitGlued.lean) uses arrays to evaluate the five local
tables efficiently. Lean checks all entries and proves equality of the
resulting graph tape, V faces, selection and mixed examples to their
original definitions. [The independent checker](check_glued.py) glues
every local edge, rejects inconsistent repeated assignments, and
compares the result with both choices of owner in seven fixtures. These
include an empty system and six identical triples. It checks 14 graph
tapes with 8,190 edge records, 1,551 V faces, all 1,551 individual
deletions from those complete V classes, 24 mixed selections and
179,685 bits in five complete masks. It rejects five deliberate
corruptions. The fixtures test the representations and mathematical
maps. The machine time proofs apply at arbitrary sizes.

[The weighted union machines](UNION_MACHINES.md) now generate one
combined graph and run the decoder on every copy. The code, HP word
and extraction algorithms remain outstanding. See [the master
handoff](../STATUS.md) for the exact certification boundary.

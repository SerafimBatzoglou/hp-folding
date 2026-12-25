# Computing the packing of a folded word

[**Slices.recovery**](CubicHP/StackSliceRecovery.lean) computes precisely
the mask of [Graph.recover](CubicHP/BestSlice.lean) by a deterministic
polynomial-time program, given programs for the layout and access to
the sites of a fold. This identifies the output with the function in
[the quantitative extraction proof](EXTRACTION.md), including its choices
when several answers pass.

## Inputs

There are $g$ edges of each type, $M$ packets per edge and $w>0$
bits per endpoint name in a packet. [A plan](CubicHP/StackPacketAccess.lean)
specifies the actual graph and names. **Tags** gives programs producing
the graph tape and unary dimensions and reading a bit of either
endpoint of any specified packet. **Layout** additionally computes
the absolute indices of the data starts on AB and BC and the return
on AC in the single HP word. All these programs must be available
on the same input tape. In particular the machine cannot ask for a
table of successful matches. [Walks.Access](CubicHP/StackWalkAccess.lean)
supplies the signed coordinates at requested indices, as obtained
from the [verified walk decoder](WALK_VERIFIER.md).

## Testing one bit of one slice

Fix the AC packet $p=(e,i)$. To test a proposed AB packet $u$, compare
the two sites at the data start of $u$ and the return of $p$ by the
six unit directions. Require adjacency. For each AC edge and packet
number, if its return is adjacent to that same data start, require
its edge and packet number to be exactly those of $p$. This is exactly
[exclusive binding](CubicHP/StackPacketBinding.lean). Repeat on BC with
$v$. Then compare the A names on AB and AC, the B names on AB and BC,
and the C names on BC and AC by [testing every bit](CubicHP/StackEndpointTags.lean).
The five conditions together compute [Graph.accepts](CubicHP/StackPacketAccept.lean).

The order of testing matters. The [list numbering proof](CubicHP/StackSearchOrder.lean)
shows that a product of two enumerations of sizes $m,n$ visits indices
$(a,b)$ at rank $na+b$. Thus packets have rank $Me+i$, and the AB, BC
pair has rank $gM\,\mathrm{rank}(u)+\mathrm{rank}(v)$. Division and
remainder recover all components of a numbered pair. To recognize
the [first successful pair](CubicHP/StackFindFirst.lean), require success
at its rank and failure at **every smaller rank**. This is equivalent
to the actual list search, including failure when no pair passes.

For a candidate triple of edges in AC, AB, BC order, test whether
[the returned pair](CubicHP/StackPacketSearch.lean) consists of the two
specified data edges, each at packet number $i$. Earlier matches
with different packet numbers still disqualify this triple. Finally
[read the graph endpoints](CubicHP/StackSliceTriangle.lean) and require
equality of each shared vertex. This removes false triangles caused
by identical names. By Graph.mem_slice the conjunction is the desired
bit. Tabulating all $g^3$ bits in graph order gives the slice mask.

## Choosing the slice

[Count the true bits](CubicHP/StackMaskCard.lean) of a mask by summing
the membership indicators over the numbering. Its bijectivity makes
this count the cardinality. Start with the empty mask. After $j$ steps
the state equals the right fold on the suffix obtained by dropping
$M-j$ elements from the increasing packet list, with truncated subtraction.
For $j<M$, read slice $M-j-1$ and [replace the state](CubicHP/StackPreferMask.lean)
only for a strictly larger cardinality. This prepends one element to
the suffix. Once $j\ge M$ the suffix stays fixed and the extra step of
the machine loop leaves the state unchanged. The [induction](CubicHP/StackLargest.lean)
identifies the result with Graph.bestOf. A tie preserves the later
maximal slice, and $M=0$ returns the empty mask.

The [loop](CubicHP/StackMaximumMask.lean) stores one mask of length
$g^3$ between iterations. The tests above use bounded loops over $w$,
$gM$ and $(gM)^2$. All these bounds are polynomial because the
input programs compute the dimensions in unary. The machine composition
rules apply to these nested tests, even if the same coordinates or
labels are computed many times. No expansion or degree hypothesis is
needed for this computation.

## Application and remaining work

[**Coded.of_layout**](CubicHP/StackSliceBridge.lean) specializes the
algorithm to the actual tower labels, packet count and width $r^4$
of each request. The decoded mask agrees definitionally with the one
for Graph.decodeWord. The verified candidate test rejects invalid
strings before invoking recovery. Combined with the [union machines](UNION_MACHINES.md),
this reduces APX-hardness to **Coded.LayoutProgram** for every source
approximation bound. [The word machines](WORD_MACHINES.md) now supply both fields of this
structure given the endpoint bits and dimensions. The explicit code
programs must still be proved uniform and polynomial for each fixed
request.

## Independent checks

[EmitSlices](EmitSlices.lean) includes proofs of injectivity and unit
steps for a family of bends. Starting from $(-1,0,0)$ at index $a$,
the walk uses a detour of height $p>0$ in the positive y direction to
reach $(1,0,0)$ at $b=a+2p+2$. A second detour of height $q>0$ in
positive z reaches the origin at $c=b+2q+1$. The incoming ray lies
in negative z and the outgoing ray in negative y. This places two
chosen data starts next to an AC return on the test words.

[The Python checker](check_slices.py) rebuilds the 294 absolute
addresses by tracing strand widths and the return passes, then
interpolates between the bends. It compares 386 acceptance tests,
the first matches and the full masks on 50 genuine folds with
one-bit names. There are 12 failures from label disagreement, 12
successful matches across packet indices and 12 false triangles.
Thirteen folds give nonempty packings. These examples test small
layouts independently of the asymptotic choice of codes.

For four packets, all 65,536 predicates on the ordered packet pairs
are checked against the lowest set bit, with a separate no-match
case. All 4,096 lists of four subsets of a three-element set are
checked against direct maximization of cardinality and then index.
There are 1,248 lists with a tie between different maximal sets.
Six deliberate corruptions are detected. The tests check the mathematical
functions and their representations. The program bounds are proved in Lean.

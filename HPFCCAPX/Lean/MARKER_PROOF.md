# Isolation of marker rows in Lean

The statement is [Fold.marker_patch](FccHP/Markers.lean). This is the short-interval argument of [STRIPS, Section 3](../STRIPS.md), with a choice of sample length that depends only on the minimum piece length. It applies to every binary word and every unrestricted fold, with the explicit error term below.

## Word conditions

A tip has one alternating backbone edge. From a tip follow the word in the direction of this edge. For an integer $k\ge200$ require the first $2k$ letters, including the tip, to exist and alternate. At a center, an H with no adjacent P, require two H neighbors and require both to be tips passing this length test. Define $s$ to count the union of the indices failing these tests and the earlier [512-letter prefix seeds](WIDTH_PROOF.md). See [Arms.lean](FccHP/Arms.lean) and [Regular.lean](FccHP/Regular.lean).

For every tested tip, launch a prefix of length $k$ including the start. All the resulting sites are distinct across tips and positions. Indeed an internal vertex of a $2k$-letter alternating segment cannot be a tip. If two prefixes from distinct tips met, at least one starting tip would occur in the interior of the other segment. For opposite directions the distance to that second start is at most $2k-2$. For equal directions use the difference of distances to the overlap. Within each prefix the indices progress strictly, and the fold is injective.

## Capacity

Work in the [slab](SLAB_PROOF.md) with $21k<N$, and let $J=20k$. Take any interval of $m$ consecutive rows with $20m\le k$, strictly inside the patch. Suppose that a set of the above prefixes starts on the two faces in these rows, at axial indices from $-1$ to $J$ inclusive. Even after allowing $k$ steps the axial index is confined to $-1-k$ through $J+k$, at most $23k$ choices.

On every face there is just one possible site per axial index on the inside of either end cut. A prefix escaping the interval must visit one of those sites by the exact mixed-edge rule, regardless of its changes of axial direction. There are at most $4\cdot23k$ such sites across both faces. A prefix that stays inside uses $k$ of at most $4m\cdot23k$ sites. Thus the number of prefixes is at most
\[
 4\cdot23k(1+m/k) < 5J .
\]
[Window.lean](FccHP/Window.lean) proves the geometric alternative. [Congestion.lean](FccHP/Congestion.lean) proves the count for disjoint paths, which [Capacity.lean](FccHP/Capacity.lean) specializes to the two faces.

## Two interior levels are impossible

An interior level is a pair $(z,i)$ with $l(z)<i<u(z)$. Suppose there are two distinct such pairs at rows $z\le t$ with $200(t-z)\le k$. The rows may coincide. Test the interval from $z-2$ through $t+2$. Its length is at most $k/20$ since $k\ge200$. Require $-N+2<z\le t<N-2$.

For any selected interior level strictly between these cuts take the $J$ positions of axial indices $0$ through $J-1$. They are centers. Each supplies two H tips on the faces. All are distinct since a tip with an alternating neighbor has at most one adjacent H center. The [neighbor calculation](FccHP/Adjacent.lean) puts these tips within one row and one axial position of their centers. Thus three interior levels would already supply $6J$ prefixes. In particular, the rows $z-1$ and $t+1$ have no interior level.

The upper face therefore rises into row $z$ and falls out of row $t$ in physical height. There is a maximum somewhere between these rows. At that maximum the white sites at all $J$ sample positions are forced P tips by their single marked edges. Their indices are distinct from all the H tips. The two selected levels already supplied $4J$ H tips. Just this one maximum reaches $5J$, contradicting the strict capacity bound. See [TipRows.lean](FccHP/TipRows.lean) and [Isolation.lean](FccHP/Isolation.lean).

## Conclusion and scope

With $R\ge15390$, $6(2R+1)\le T$, $3N+4\le R$ and $21k<N$, the number of discarded indices satisfies
\[
 |E|(T+1)\le (\text{loss}+s)(2R+200T+211)^3(T+1)
             +288h(24R+13)(2R+1)^3.
\]
Every center outside $E$ is in a marker row. In the inner rows $-N+2<z<N-2$ there are exactly two or three black sites per normal line, and distinct rows with three are separated by more than $k/200$. Both outward faces have a local maximum at a marker with one more row of margin. Taking $2k=L$ gives the $L/400$ spacing of the manuscript for even $L$. The remaining comparison of marker spacing with actual piece length also needs the word conditions at the other ends of pieces and an upper length bound. The reduction must control the seed count on its generated word.

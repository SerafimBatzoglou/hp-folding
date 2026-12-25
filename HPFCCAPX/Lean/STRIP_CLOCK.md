# Marker incidences and lengths between bends

This checks several local statements of [STRIPS, Section 5](../STRIPS.md) inside a patch obtained by [the common-slope theorem](ORIENTATION_PROOF.md). The normal coordinate $s$ increases outwards on each face. Letters are counted in sites, so a piece of length $n$ takes $n-1$ steps.

## Incidences from a segment

Let $z$ be a marker and take $J=U-L+1$ sites on the middle row with axial indices $L$ through $U$. In this paragraph $j$ denotes the axial index, so the physical axial coordinate is $2j+z$. At the upper H tip on row $z+1$ and index $j$, the word requires a neighboring middle. In [Attachment](FccHP/Attachment.lean) the normal-line description locates this middle on a marker whose row differs from the tip's by at most one. Isolation forces the marker to be $z$. The axial projection of a neighboring edge has absolute value at most two. Hence the index $r$ of the middle satisfies
\[
     |2r+z-(2j+z+1)|\le 2,
\]
which gives $r=j$ or $j+1$. On the lower face at $z-1$, the choices are $j-1$ and $j$. [Location](FccHP/Location.lean) proves these alternatives with the actual word indices and HH bonds.

The upper tips for $L\le j<U$ and lower tips for $L<j\le U$ are therefore all incident to our segment. These two sets are disjoint by uniqueness of the grid coordinates and have $2(J-1)$ sites in total. Every middle in the segment has two bonded H neighbors in the word. No two middles share one of those tips, by the disjointness already proved for regular centers. Injectivity of the fold gives $2J$ incident sites. [Rising.segment](FccHP/Segment.lean) proves that exactly two sites remain after removing the displayed sets, including for $J=1$. At most two can be on other rows. Either of the remaining sites could still be on a prescribed row at the edge of the segment.

## Length without a crossing order assumption

On a panel with outward normal $d$ and origin $x$, use the integer
\[
        C(y)=2\langle y-x,d\rangle-3\,{\bf1}_{y\ {\rm white}} .
\]
The two sites at row $r$, axial index $j$ have values $2(2h(r)+r)$ and $2(2h(r)+r)+1$ on black and white respectively, where $h$ is the height function of this outward panel.

Every mixed edge from a pair in the interior either connects its two sites or goes to a common neighbor of them. The latter neighbor has normal projection one above the black site, by the FCC direction table. A mixed edge from black to white therefore changes $C$ by $+1$ within the pair and $-1$ laterally. Reversing an edge negates the change. [Panel.travel](FccHP/Travel.lean) bounds each of the changes in row, axial index and physical axial coordinate in the first $i$ steps by $i$. With a margin of $n$ at the starting row and axial index this keeps the entire path in the patch. [Panel.clock_mono](FccHP/Clock.lean) proves that $C(y_i)+i$ is nondecreasing for any alternating walk.

Let $z<t$ be successive markers. On the top, $u$ is constant from $z+1$ through $t$. On the bottom, $l$ is constant from $z$ through $t-1$, so the outward height there is $-r-l(z)$. [Rising.strip_clocks](FccHP/Between.lean) computes the drop from the white site at $t$ to the black site at $z+1$ on top, or from the white site at $z$ to the black site at $t-1$ on the bottom. In each case it is $2(t-z)-1$, independently of the axial indices. Thus [the two span theorems](FccHP/Span.lean) give $n\ge 2(t-z)$, with equality only if the clock decreases by one at every step. This part works even for alternating walks that repeat sites.

## Confinement and equality for actual pieces

Take a simple path of at least five sites using only marked backbone edges from the specified white tip. Its first step is forced along the normal pair and its second into the strip, since a bend on the other side prevents departure that way. At any later visit to either bounding bend, if a further step exists, the barrier lemma forces the very next site to be the last and on the same normal pair. The step rule permits a change in row of at most one. Thus the path stays inside the strip, including its final site. [Confine](FccHP/Confine.lean) uses no assumption on the destination.

For a spanning path attaining equality, the clock value now fixes the row and color at each time. At times $2i,2i+1$ the sites are white and black on row $t-i$ on top or $z+i$ on the bottom. A mixed step within a row stays at the same axial index. Hence the two sites form one normal pair. [Rising.top_exact and Rising.bottom_exact](FccHP/Exact.lean) prove this for every such pair. The axial index can change between pairs.

The [piece count](PIECE_COUNT.md) uses the maximum piece length to establish the existence of successive markers and bound the number of failed crossings. The [length proof](LENGTH_PROOF.md) gives the resulting exceptional set over the entire fold.

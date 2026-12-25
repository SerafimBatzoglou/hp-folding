# Why a retained component lies in two rows

This covers the formal steps from Extrema through Chart. It is an alternative to the triangulated-face argument of Section 2. We need the classification only for components with more than six vertices, since a six-vertex component with six block starts contains no nonsingleton block.

## Unique supports

A retained component $X$ has $n\ge6$ because the union of its ports has size $n+6\le2n$. By the [score proof](BOUND.md) it has $4n-6$ oriented adjacencies. Every site has at least two neighbors in $X$. Indeed the bound $I\le4n-6$ holds for arbitrary sets of size at least two and maximum degree four. This follows from the six-support argument when there are no isolates, and otherwise by deleting isolated sites, treating a final singleton directly. Deleting a site of degree below two from $X$ would violate this bound.

At a site of degree $d$ the bound of $4-d$ locally supporting directions must be attained, and each of the six directions is used at only one site. Otherwise the total number of local supports would exceed $4n-I=6$ or their union would have size below six. Thus a local support is a unique global maximum of its linear functional.

## The missing fourth corner

Use unit directions $a,b$ with $a+b$ also a unit direction. Suppose $x,x+a,x+b$ are occupied and $x+a+b$ is missing. All three occupied sites would have degree four.

* If $x$ has degree two or three, equality in the local support bound forces its occupied directions to be consecutive. Since $a,b$ are separated by an angle of $120^\circ$, the middle direction $a+b$ must be present.
* At $x+a$ the direction $-a$ is occupied and the neighboring direction $b$ is missing. If this site has degree two or three, its occupied run ends at $-a$ on this side. A local supporting functional in one of the six directions has value at least as large at $x+b$. For example, with $a=(1,1), b=(0,-1)$ the functional $2x_1-x_2$ has equal values at both tips. This contradicts uniqueness. Interchanging $a,b$ gives the other tip.

The two small local implications for every orientation and every link are verified by kernel evaluation in corner_table. At a degree-four site both unoccupied neighbors must be covalent P sites. The missing corner would therefore be used by three different H letters, impossible on one injective chain. Fold.diamond proves the closure property for the actual retained component.

## From local to global axial bounds

Consider a signed axial form $u$ among $\pm x_1,\pm x_2,\pm(x_1-x_2)$. If $x$ is a local maximum of $u$, then so is any neighbor $x+e$ at the same height. Otherwise one could take an ascending step $d$ from that neighbor. If $e+d$ is unit this already contradicts the local maximum at $x$. In the remaining case $-e+d$ is unit, so the diamond property at $x+e$ forces $x+d$ into $X$, again impossible.

Choose one of the six generic supporting forms $v$ such that every step increasing $v$ weakly increases $u$. Maximize $v$ on all local maxima of $u$ at the specified height. The chosen point has no step increasing $v$. Such a step would either increase $u$ or give another local maximum at the same height with a larger $v$. Apply the same argument at the global maximum height. By uniqueness the two points coincide. So every local maximum of $u$ is global.

If $x+e$ is missing next to $x$, at least one direction adjacent to $e$ is missing by diamond closure. The pair of missing directions are the two increasing steps of some signed axial form. Thus $x$ is on a global support and $x+e$ violates it. All sites of $X$ are therefore on axial supports. Moreover $X$ contains **all** lattice sites satisfying the six global bounds. If a site $z$ within those bounds were absent, choose $x\in X$ closest in the sum of the two absolute coordinate differences. Move one unit toward $z$, changing both coordinates when their remaining changes have the same nonzero sign and otherwise changing one. This decreases that distance. Every signed axial form increasing on the step is strictly larger at $z$ than at $x$. The step cannot be missing by the support argument. This proves Sharp.hull.

## Width and the rows

Use the tight bounds $a\le x\le b$, $c\le y\le d$, $l\le x-y\le h$. Suppose $n>6$. If $l\ge b-c-2$, the nonnegative integers $b-x,y-c$ sum to at most two, allowing only six sites. Likewise $h\le a-d+2$ allows only six possibilities for $x-a,d-y$. Thus $l\le b-c-3$ and $h\ge a-d+3$. If the three widths were all at least two, the integers
$$
             x=\max(a+1,c+l+2),\qquad y=\max(c+1,x-h+1)
$$
would satisfy all six inequalities strictly. This contradicts the hull and boundary conclusions.

Reorient the narrow coordinate vertically by exchanging the coordinates or sending $(x,y)$ to $(x,x-y)$ when needed. Both maps preserve adjacency in both directions. A single row is excluded by minimum degree at its leftmost site. The two rows are intervals by the hull property. Their left endpoints differ by zero or one, and so do their right endpoints, since the bounds at height $y$ are $\max(a,l+y)$ and $\min(b,h+y)$. Translate the lower left point to zero. Sharp.rows now gives exactly the two rows $[0,p)$ and $[l',r)$, at heights zero and one, respectively, where $l'\in\{0,1\}$, $r\in\{p,p+1\}$ and $r\ge4$. The last inequality follows because otherwise both rows would fit inside a common three-column rectangle. Both rows have at least three sites.

## From rows to marked contacts

The alternating block of an H letter is determined by following the word two indices back while that earlier letter is also H. Each step decreases the index. The resulting root is a block start, and the roots occur in nondecreasing order on the list of H letters. In particular an inequality between two roots in the word gives the same strict inequality between any representatives of those blocks. In a retained component, membership agrees with membership of the root by the whole-block property.

Label every H site by its root. The six block starts give precisely six labels on a retained component. If a marker occurs here there must be more than six sites, since otherwise every H is itself a start. So we have the chart of Sharp.rows. Write $l$ for the upper left abscissa. At a lower interior site $(a,0)$ the only available P sites are $(a-1,-1)$ and $(a,-1)$, both required. At an upper interior site $(a,1)$ they are $(a,2)$ and $(a+1,2)$. Thus consecutive interior sites of one row share a covalent P. Injectivity places the two H letters two apart in the word, so their labels agree.

Collapse each row interior to its first site from the left. This leaves at most six representatives, the two interior representatives and four corners. The image of the representatives under the label map contains all six labels. Therefore the labels on the six representatives are distinct. This count rules out any merger of a corner into a longer block. The two interior labels have block sizes $p-2$ and $r-l-2$ by counting integer intervals. Every remaining size is one.

If all block sizes are odd, the two interior lengths must agree since they differ by at most one. When a marker is present, both interior blocks are markers. The representatives $(1,0)$ and $(l+1,1)$ are adjacent in either case $l=0,1$. These give a contact between different blocks of equal size. This proves Fold.paired.

## A direct deterministic scan

List the actual scoring pairs $(i,j)$ with $i<j$ for which the two roots are distinct markers of the same size. Order these candidates by $i|w|+j$, which is injective. Retain a candidate if it comes first among **all candidates incident to either of its roots**. Two retained candidates sharing a root would each precede the other and hence be identical. Their actual endpoints likewise form a matching.

Suppose a retained component contains a marker. For any candidate using one of its two markers, the whole block belongs to the component. The other endpoint also belongs by closure under H adjacency. Hence its root is the other marker in this same component. There is at least one such candidate by Fold.paired. The least of these candidates passes both tests. The scan thus covers every marker guaranteed by component selection, and may also use others. Fold.extract gives the matching and the $22(U-S)$ omission bound. No component search is needed in the decoder. The proof of the time cost in a formal computational model remains separate.

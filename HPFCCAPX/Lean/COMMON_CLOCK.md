# Moving a clock witness to a common chart

[Fold.common_length](FccHP/Observe.lean) strengthens [the global length theorem](LENGTH_PROOF.md) without increasing either exceptional set. In any bounded patch with a view of the center and the two neighboring markers, the same actual pieces realize the lengths and normal pairs prescribed in that patch. The chart supplying the original clock witness can differ in orientation, origin and radius from the chart used to observe it.

## Recovering the axes

At a middle site $C$ the neighbors $C\pm v$ are interior H sites along the marker. Any adjacent interior H lies on a marker within one row, by the normal columns and the FCC step rule. Isolation forces it onto the same row. The axial displacement bound and distinctness then leave just $C+v$ and $C-v$. Two charts containing this middle therefore agree on the axial line. With $v$ fixed up to sign, the FCC frame test determines the normal line up to sign. [Axis](FccHP/Axis.lean) proves both facts.

## Recognizing the next marker in physical coordinates

Let the upper and lower gaps be $W$ and $L$. Measure positions relative to the middle $C$ on marker $z$. On the upper face, the base points in rows $z+1,\ldots,z+W$ are exactly
\[
                    B(r,j)=C+rp+jv,\quad 1\le r\le W .
\]
Indeed $u$ drops by one on leaving $z$ and stays constant through the next marker. On the lower face the same formula uses $(-d,-v,-p,-q)$ as the frame, runs downwards in row and uses gap $L$. Each base point is black with a white neighbor in the outward normal direction. One normal step inside the base, the site $B(r,j)-d$ is interior exactly at $r=W$. For $1\le r<W$ the point $B(r,j)-2d$ is white. These tests are used only at $|j|\le r$, within the patch margins. [Rays](FccHP/Rays.lean) proves them for both faces.

Suppose two charts now use the same outward normal $d$. The axial directions can differ by sign. Both forward steps are common neighbors of $0$ and $d$, so the other step is one of $p,p-v,q,q-v$. To distinguish the two rows, use $W,L>2$. The point $C+2p-v$ is black and $C+2q-v$ is white. The latter follows from the lower test at $r=2$ and $p+q=d+v$. If the new step were $q$ or $q-v$, that chart would put a black site at $C+2q-v$, a contradiction. Only $p$ and $p-v$ remain.

Now test the common row at distance equal to the smaller of the two upper gaps. The zero axial index in the second chart has axial index zero or minus that distance in the first. Thus the interior test applies to exactly the same physical site in both charts. It gives equality of the two gaps. Apply the argument to the opposite frame for the lower gaps. Reversal of the normal exchanges upper and lower. See [Ray](FccHP/Ray.lean) and [View](FccHP/View.lean).

## Preserving actual traversals

A minimum traversal from the P end visits, at times $2i,2i+1$, the points $B(W-i,j)+d$ and $B(W-i,j)$ for some $j$ that may vary with $i$. Changing the sign of the axial direction or replacing $p$ by $p-v$ changes only the existential axial index. [Passage](FccHP/Passage.lean) and [Coordinates](FccHP/Coordinates.lean) prove that this physical statement is equivalent to the earlier description by pairs in chart coordinates, including both endpoints.

[Sight](FccHP/Sight.lean) requires the two adjacent marker intervals to be present, with row margins and enough axial room for the tests just used. It then transfers every successful incident arm. In [Observe](FccHP/Observe.lean), Fold.Bounded.sees gives a sufficient margin of $2M+6$ in row and $2M+1$ axially. Fold.Clocked.observed applies the transfer to a witness from the averaging argument, whose margins follow from the radius choice. Under unequal incident lengths the one-arm-per-face conclusion holds in every such chart.

This comparison concerns charts sharing a middle in one slab. The [first PP theorem](PP_PROOF.md) begins the adjacent-slab analysis in [SYNC](../SYNC.md).

# Two faces in one frame

The checked statement is **Fold.local_slab** in [Slab.lean](FccHP/Slab.lean). Given $R\ge15390$, $T\ge6(2R+1)$ and $3N+4\le R$, the same discarded indices as in the [first width theorem](WIDTH_PROOF.md) suffice for all the following conclusions. No additional count is spent on extending the patch.

## Coordinates and heights

Choose a surviving center $x$. The width theorem gives the outward step $d$ to the nearer end, so the top black endpoint is $x+d$ and the bottom endpoint is $x-d$ or $x-2d$. Fix an FCC frame $(d,v,p,q)$ with axial step $v$, forward step $p$ and $q=d+v-p$. Work at
\[
 G(z,j,i)=x+zp+jv+id .
\]
Here $z$ is the row index and $j$ the axial index. The coordinates in STRIPS are $s=z+2i$, $t=z+2j$ and $z$. Taking dot products with $d,v,p-q$ recovers $s,t,2z$, respectively, from the displacement. Thus the coordinates are unique. See [Grid.lean](FccHP/Grid.lean).

For $|z|,|j|\le N$ there are heights $l(z),u(z)$, independent of $j$, satisfying
\[
 l(0)\in\{-1,-2\},\qquad u(0)=1,\qquad
 h(z+1)-h(z)\in\{0,-1\}\quad (h=l,u).
\]
The sites at these heights are black with white sites immediately outside. Indeed, an exit in direction $d$ must use the pairing $d$ because an additional exit along $-d$ would be antipodal. A good star with the required local margin cannot have two such opposite neighbors, since no single central direction touches both. Follow the [reversible trace](FRONT_PROOF.md) with step $p$ for nonnegative rows and $d-p$ for negative rows. Each step changes the signed height index by zero or one with the indicated sign. Extend every pair axially by at most $N$ steps. For the bottom use the frame $(-d,v,p-d,q-d)$. A height $h$ in that frame has index $-z-h$ in the original frame. This gives the same two allowed increments. See [Sweep.lean](FccHP/Sweep.lean).

## No split or collapse

On the initial row the gap $u-l$ is two or three. Suppose it is between one and three. On the adjoining row the gap is between zero and four by the step rule. The following argument works separately at every axial position.

1. The two exterior white sites exclude gap zero by the antipodal rule at the common black site.
2. Immediately inward from either endpoint the next site is black, also by the antipodal rule.
3. For gap four, the intervening central site is black since it has two black neighbors in opposite directions. This would give five black sites in succession. At the center of these five, a boundary would require an immediate white neighbor along the normal. An interior H has an alternating prefix and therefore projects to a boundary with an exterior white at distance two, again impossible.
4. For gaps one through three the forced black sites exhaust the interval. Any strictly interior site has both its normal neighbors black and hence cannot be a boundary site.

This is [Column.lean](FccHP/Column.lean). Induction outwards from zero gives the rectangular slab. Each cell needed in the induction lies in radius $3N+2$ since the height magnitudes are at most $N+2$. The local hypotheses thus have enough margin. The number of strict interior sites along every normal line is $u(z)-l(z)-1\in\{0,1,2\}$. In the unrestricted theorem these are unmarked H sites. Their identification with HHH middles requires the later word conditions.

## Exact mixed steps

[Panel.lean](FccHP/Panel.lean) treats either face in its own outward frame. Write $B(z,j)$ for its black site and $W(z,j)=B(z,j)+d$ for its white partner, possibly unoccupied. The four common neighbors of this pair are $B+p,B+p-v,B+q,B+q-v$. In the interior the sealed-pair lemma confines every mixed step to the pair and these four sites. At a cut between $z$ and $z+1$ the only allowed crossing colors are

| Outward height increment | Site on row $z$ | Site on row $z+1$ |
|---|---|---|
| $0$ | white | black |
| $-1$ | black | white |

From axial index $j$ on the lower row the upper-row index is $j$ or $j-1$. The same cut description holds for paths traversing it backwards. [Gates.lean](FccHP/Gates.lean) proves the full rule. At a physical height maximum both neighboring cuts use black on that row. Thus the white site has just one opposite neighbor. Goodness forces the pairing edge to be its only mark. At a minimum the colors interchange. See [Extrema.lean](FccHP/Extrema.lean). The cut capacities and the global frequency of such rows require further counting.

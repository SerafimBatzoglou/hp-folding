# A direct interior deficit bound

[Stack.stripe_loss](FccHP/StripeLoss.lean) proves a local estimate for the forward construction of [FINITE](../FINITE.md). It applies to **any** fold containing the specified visits. The proof only needs neighboring H sites and the HP bonds within the visits. This avoids extending the finite word to an infinite collection of marked paths for the score calculation.

## Accounting

For each H site $x$ let $d(x)$ be its number of H neighbors, **including** backbone neighbors. Let $T$ be the set of all sites of either color incident to a mixed backbone edge. With $h$ the number of H letters and $D$ the same incidence deficit as in soundness, [Fold.degree_budget](FccHP/Touched.lean) gives the exact identity
$$
D+2\sum_{x\text{ H}}d(x)+3|T|=24h.
$$
Indeed, if $m$ counts mixed backbone edges and $b$ counts indices incident to two of them, then $|T|+b=2m$. No site has more than two such incidences. The number of mixed lattice adjacencies, including vacant neighbors, is $12h-\sum d(x)$. Substitute into the earlier formula $D+6m=2\,\mathrm{boundary}+3b$. All terms are nonnegative in the displayed identity. The contact score itself still uses unordered nonconsecutive pairs only.

## A visit in routing coordinates

Write $l<a<r$ for three consecutive marker positions with gaps at least three. Use the chart of the [routing proof](ROUTING_PROOF.md). One visit has H sites
$$
(x,y,z),\qquad l\le x\le r .
$$
Its other sites are P at $(x,y-1,z)$ for $x<a$ and $(x,y+1,z)$ for $x>a$, on the same interval. Each such P is joined by an HP backbone edge to the H at its own $x$. [Paired](FccHP/StripeMarks.lean) asserts just these edges. This works in either traversal direction.

Put $h_v=r-l+1$. The $h_v-1$ edges above have $2h_v-2$ distinct endpoints. These all belong to $T$. Only the middle H remains unused in this count.

For [Full](FccHP/Stripe.lean), assume the following H segments exist at each of the three lane coordinates $z-1,z,z+1$.

| Height | Inclusive interval in $X$ |
| --- | --- |
| $y$ | $[l,r]$ |
| $y+1$ | $[l-1,a]$ |
| $y-1$ | $[a,r+1]$ |

The side segments are only the portions of the neighboring visits needed for this calculation. Other H neighbors can only help.

## Counting the neighbors

For zero change in $X$ the FCC steps in the chart are the two directions along each of $Y$ and $Z$. For a change of $+1$ in $X$, the changes in $Y$ and $Z$ independently belong to $\{0,-1\}$. Take opposites for $-1$. Each listed direction maps to a distinct Cartesian FCC neighbor.

In the same height the two lane neighbors always exist. Moving right at the same height gives two more neighbors except at the right endpoint, with a symmetric count on the left. This contributes six except for a loss of two at each end. At height $y+1$ the same-row neighbor exists for $x\le a$, and there are two backward neighbors for $x\le a+1$. At height $y-1$ the same-row neighbor exists for $x\ge a$, and there are two forward neighbors for $x\ge a-1$.

[Full.point](FccHP/StripePoint.lean) checks seven direction sets by kernel reduction, then uses the segment inequalities to obtain the lower bounds.

| Position | H neighbors guaranteed |
| --- | ---: |
| $l,r$ | 7 |
| $a-1,a+1$ | 11 |
| $a$ | 12 |
| All remaining sites | 9 |

[Full.total](FccHP/StripeCount.lean) sums these bounds. The two endpoints cost four relative to nine, the two sites next to the middle add four, and the middle adds three. This gives at least $9h_v+3$. Including the touched sites, the contribution to the left side of the accounting identity is at least
$$
2(9h_v+3)+3(2h_v-2)=24h_v .
$$
[Fold.interior_loss](FccHP/InteriorLoss.lean) adds this inequality over disjoint visits. Neighboring visits may be used to establish several degree bounds since the counted degrees have distinct centers. If $h_0$ H sites are outside the retained visits then $D\le24h_0$.

## Application and checks

The [grid proof](STACK_GRID.md) supplies these hypotheses from nine filled visits and the central HP pairs. They must still be realized in the actual fold. For marker $i$ and tile row $u$, the proposed height is $y=5(u+\lfloor i/2\rfloor)-i-1$. The previous marker at row $u+1$ for even $i$, or $u$ for odd $i$, supplies $y+1$. The next marker at row $u$ for even $i$, or $u-1$ for odd $i$, supplies $y-1$. Thus one row of margin in $u$, one lane in $z$ and one marker at each end suffice given the corresponding visits. Missing tiles and the auxiliary strands must still be counted, and the schedules must realize disjoint visits in the required word order.

Run `python3 -B stripe_check.py`. The checker constructs a finite Cartesian set of H sites from three adjacent marker indices, three rows and three lanes. It enumerates all twelve Cartesian directions directly and derives the touched positions from the HP string. It checked 1,024 neighborhoods with 10,240 central H sites. Removing one neighboring stripe violated the lower bound in every negative control. These checks use small widths and do not supply any hypothesis to Lean.

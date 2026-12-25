# The exterior joins of FINITE

[Route.Leads.spacers](FccHP/RouteSpacers.lean) proves the routing part of [FINITE](../FINITE.md). For every specified pair of strand ends it gives a self-avoiding FCC path of exactly $L$ steps. These paths are mutually disjoint, including their endpoints. They are indexed in word order. Only the two short initial paths of each join can enter the reserved region containing the main assembly.

## Inputs and conclusion

Use coordinates $(X,Y,Z)$ sent to the Cartesian FCC point $(X+Y+Z,Y-Z,X)$. [RouteChart](FccHP/RouteChart.lean) checks injectivity, lattice membership and the four required step directions including the diagonal $(-1,1,0)$ in routing coordinates. [RoutePath](FccHP/RoutePath.lean) uses paths on integer time intervals including both endpoints. Reversal preserves the length. Concatenation is valid if the two allowed regions intersect only at the common endpoint.

For $P$ packets and $g$ edges per class, write $N=216wP$, where $w$ is the bit count. The code uses precisely $B=g+NM+100$ and $L=10^5 B$ from Seven.spacing. The proof permits up to $10B$ joins. On each of the two exit planes $X=\pm30B$, each join has a distinct tip, and its $Y$ and $Z$ coordinates belong to $[-30B,30B)$. Each strand end to be connected has an initial simple path to its corresponding exit with length at most $100B$. These initial paths have disjoint allowed regions within $|X|\le30B,\ Y\le40B$. The assumptions are [Ready](FccHP/RouteChannels.lean) and [Leads](FccHP/RouteEnds.lean).

Every resulting path is a fold of $L+1$ consecutive P letters, including the existing final P of the earlier strand and initial P of the next strand. This leaves exactly $L-1$ inserted P letters, as in the compiler. The theorem requires neither an ordering of the tips by strand nor a parity condition on the input.

## Disjointness

Order the tips independently on each plane in descending $Y$, breaking ties by the join index. The rank is one plus the number of earlier tips. [RouteRank](FccHP/RouteRank.lean) proves its bounds and injectivity. Move outward in $X$ by the rank. At that plane rise to $Y=40B$, then move in $Z$ to the private coordinate $40B+i+1$ of zero-based join $i$.

The only possible interference between different approaches on one side is a ray meeting a rise at a smaller rank. The longer ray started lower or at the same height. In the tie case the original tips have distinct $Z$. Either way it misses the rise. The $Z$ segments are at distinct rank planes and above all initial rays. Opposite approaches are in distinct half-spaces. [RouteSeparate](FccHP/RouteSeparate.lean) handles the endpoints of these closed segments as well.

The remaining path stays in its private $Z$ plane. It has $Y>40B$ except for its two prescribed endpoints. Those endpoints are at distinct rank planes from every other join on the corresponding side. This proves disjointness for all choices of the crossing lengths simultaneously.

## Exact length

Let the two rank planes have $X$ coordinates $u>v$. [RouteRoof](FccHP/RouteRoof.lean) handles every remaining length $\ell\ge u-v+1$. Put $d=\lfloor(\ell-(u-v)+1)/2\rfloor$. Rise by $d$ at each end, and cross from $u$ to $v$ at this height. The resulting length is $2d+u-v$. If this is one too large, replace the last step of the first rise and the first step of the crossing by the single diagonal. The proof also covers $d=1$ and $u-v=1$.

After subtracting both initial paths there are at least $1000B$ steps available. Each approach costs at most $10B+70B+80B$ and the span is at most $80B$. Hence enough length always remains. [RouteSpan](FccHP/RouteSpan.lean) and RouteChannels combine the regions. RouteEnds adds the initial paths, checking every intersection. [RouteFolds](FccHP/RouteFolds.lean) transfers the path back to the indexed Fold type.

## Independent checks and remaining work

Run `python3 -B routing_check.py` for a reduced-scale site enumeration. It independently permutes four tips on each side, including ties and extreme coordinate values. It tests lengths $1000$, $1001$ and $100000$ at $B=1$. Across 2,308 joins and 2,707,460 sites, 1,154 joins need the diagonal. Reversing the ranks and duplicating a tip each trigger a collision. The test uses synthetic tips. It supplements the [finite assembly check](../finite.py), which uses long segments and reduced stack widths.

The [one-chain proof](PLAN_PROOF.md) supplies the initial paths and splices these bridges into the actual binary word, leaving both extreme ends free.

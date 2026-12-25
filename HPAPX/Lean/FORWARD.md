# Realizing a packing in the actual HP word

This note follows [CROSSES, Sections 2 and 3](../CROSSES.md). It tracks
the forward construction separately from the already checked decoding
direction. [Graph.forward](CubicHP/Forward.lean) realizes any packing in
one free walk of the actual binary word. [Graph.transfer](CubicHP/GraphTransfer.lean)
combines it with decoding for an approximate fold.

## Ordered walks and occupied cells

A [piece](CubicHP/Trace.lean) is a list of pairs consisting of a letter
and a site in $\mathbb Z^3$. A trace specifies the entire word, the first
and last sites, and unit steps. The separate property **Single** asserts
that the list of sites has no repetitions. For several pieces this can
be tested on their concatenation even before they have been connected
in chain order.

For a list $l$ of gate counts, [core](CubicHP/Core.lean) spells the
strand from first H through last H. A gap of count $q$ strictly between
two HHH runs is $PPP(HHPPP)^q$. The lemma **through_core** recovers
exactly this spelling inside the existing compiler. A gap has length
$3+5q$ and a core has length $3+\operatorname{span}(l)$. Reading a
plain core backward reverses its gate list. A [straight bar](CubicHP/Bar.lean)
spells any word at consecutive axial sites on a fixed transverse rail.

We also keep the multiset of all letter-site pairs. A rearrangement
preserving it preserves the full pattern of occupied H and P sites,
with multiplicities. In particular a permutation of a placement with
no repeated site cannot create a collision, even between H and P.

## Exactly one switch

Take the first triple on planes 0 through 2 and the next on 16 through
18. The thirteen intervening sites on each rail have three
[strips](CubicHP/Strips.lean).

| Strip | Planes | Letters |
| --- | --- | --- |
| Front | 3 through 6 | PPPH |
| Middle | 7 through 11 | HPPPH |
| Back | 12 through 15 | HPPP |

Write $a$ for the active data rail, $b$ for the center and $c$ for the
incoming supply rail. The [active path](CubicHP/Shuttle.lean) takes the
front and middle of $a$, the reversed middle of $b$, then the middle
and back of $c$. Lateral bonds at 11 and 7 join these parts. This
gives exactly a four-dimer gap. The reversal ending the previous
interval takes the front of $c$ and reversed front of $b$, joined at 6.
The reversal starting the next interval takes the reversed back of $b$
and back of $a$, joined at 12. Both give one-dimer gaps. All nine strips
are used exactly once, and reversal preserves their labeled multisets.

The passive data rail and the previous outgoing supply rail go straight
through the gate. The latter becomes the incoming rail of the next
interval. The new outgoing rail is $a$, and the active data uses $c$.
The [role change](CubicHP/Crew.lean) permutes the four leaves and
preserves adjacency to $b$. [The five-rail identity](CubicHP/Event.lean)
covers both choices of the active data strand.

## Any schedule, including consecutive events

[Requests](CubicHP/Requests.lean) uses the six-slot equivalence on
the actual names. A common B value gives complementary B slots.
The two data programs therefore have precisely one active strand
at each supply event and neither is active elsewhere. Cutting the
supply at those events gives [a common interval decomposition](CubicHP/Program.lean)
of the two data lists, the idle list of nominal widths, and the
three-pass supply list.

An [interval](CubicHP/Install.lean) spells the plain core straight
on both data rails. Its supply walk concatenates the incoming bar,
the high turn, the reversed central bar, the low turn and the outgoing
bar. These turns are included even when another interval comes next.
If there are no gates inside the interval, the bars are still triples.
This handles consecutive events and the first and last possible event
without an exception.

In [the induction](CubicHP/Assemble.lean), append the three bridges
to the three paths of the first interval, then append the paths
constructed for the remaining intervals with the updated role order.
The high turn of the first interval and the low turn of the remaining
intervals enter the five-rail identity. Consequently exactly two
turns remain outside the combined straight stack, one at each end.
Each concatenation spells the intended strand in order with unit steps.

## The triangle theorem

[The footprint](CubicHP/Footprint.lean) consists of five straight
copies of the idle core plus the two caps. Each cap occupies four sites
on each of two distinct rails, strictly before or strictly after the
main stack. Thus the canonical placement has no repeated site. The
multiset identity transfers this to the three paths jointly.
[FreeTips](CubicHP/FreeTips.lean) proves that the three left tips
are on distinct rails with empty outward rays. The same is true at
the right end, where a different permutation of roles may apply.

[Graph.cross_walk](CubicHP/CrossWalk.lean) now takes an actual edge
triple, its triangle proof, arbitrary packet names of positive width
and any transverse center and axial origin. It produces AB, BC and
AC traces of the exact strand cores with their footprint and joint
self-avoidance. This is local to a single triangle. The later estimate bounds the contact deficiency assuming a fold
covering all the required sites.

## The square patch

[Tile](CubicHP/Tile.lean) uses the center and four leaves from the
triangle proof and the three displacements $(2,0),(1,1),(1,-1)$
for idle rails. Set $n=\lfloor\sqrt g\rfloor+1$ and use one-based
row and column indices. The tile of AC edge $e$ is at
$(1+\lfloor e/n\rfloor,1+e\bmod n)$, in the $n$ by $n$ square, with
center
$$
 (3+2(i+j),\,2+2n+2(i-j)).
$$
These tiles are disjoint. The eight offsets are distinguished by
$(y\bmod 2,(y+z)\bmod4)$, and equal offsets at a common point force
equal centers and hence equal indices.

Use all eight rails of each matched tile in the score lower bound.
Omit unmatched tiles from that lower bound even though their idle
rails will be filled. The [neighbor check](CubicHP/Neighbors.lean)
covers each of the four steps from each of eight offsets by a tile
with both indices changing by at most one. Hence a missing neighbor
belongs to a missing tile of the enlarged square with indices from
$0$ through $n+1$. Each missing tile can expose at most $8\cdot4$
rails, counting all possible directions.

Let $T$ be the number of packed triangles, $j=g-T$, and $P$ the number
of matched rails with four matched neighbors. For positive $g$ the
number of omitted tiles in the enlarged square is at most
$j+15\lfloor\sqrt g\rfloor$. This follows by expanding
$(\lfloor\sqrt g\rfloor+3)^2-T$. Adding the $8j$ unavailable rails to
the [rim bound](CubicHP/Margin.lean) proves
$$
 8g\le P+40j+480\lfloor\sqrt g\rfloor .
$$
[Protected](CubicHP/Protected.lean) includes the empty graph.

## Counting the actual nonconsecutive contacts

Let $m=KM$ and let $a$ be the number of H letters in one idle strand.
[TotalMass](CubicHP/TotalMass.lean) proves the exact identity $h=8ga+4g$
for **every** graph. The simultaneous three-program induction gives
$5a+4$ for the H count of a matching triple of strands. Each data
program has the same H count regardless of its names, as each six-slot
group contributes 50 H letters to the gate cost. Varying the two outside
names in the triple identity shows that supply weight is also independent
of the names. Thus one may use the same identity even for triples that
do not match, then add the three idle strands per tile.

The number $L$ of word positions with two covalent H neighbors is at
most $8g(m+1)$. [AllMiddles](CubicHP/AllMiddles.lean) locates every such
position at a triple occurrence and bounds them by the total triple
count, including the idle strands and every supply pass.

For any fold with actual score $s$ the sum of H-neighbor counts over
the occupied H sites is at most $2s+h+L$. Indeed nonconsecutive pairs
contribute twice. A terminal has at least one covalent P neighbor so
contributes at most one covalent H neighbor. A middle can contribute
two. This calculation in [Hydrophobic](CubicHP/Hydrophobic.lean) uses
the walk's injectivity. It avoids identifying the two types of backbone
bond individually at switches.

Suppose all matched tiles are occupied by H at the H planes of the idle
strand. There are $aP$ H sites on protected rails in these planes.
Each has at least five H neighbors, four transverse and one axial.
At least $(m+1)P$ of them have six, since every nominal triple contributes
a different interior plane. The [layer proof](CubicHP/Profile.lean)
uses only the nominal word. The [site count](CubicHP/Filled.lean)
distinguishes all six directions in the cubic lattice.

Consequently $5aP+(m+1)P\le 2s+h+L$. Substituting $d=4h-2s$ gives
$$
 d\le(5a+m+1)(8g-P)+20g
   \le 166(m+1)(40j+480\lfloor\sqrt g\rfloor)+20g .
$$
Here $a\le33(m+1)$ by the word rating. Since $j\le g$ and
$\lfloor\sqrt g\rfloor\le g$, the following bound holds even at $m=0$.
$$
 d\le 100000\bigl(m\lfloor\sqrt g\rfloor+jm+g\bigr).
$$
[Graph.loaded_deficit](CubicHP/PatchDeficit.lean) is conditional on the
existence of this occupied stack in the single word. It is stronger
numerically than the $10^7$ estimate in the manuscript. The construction below
discharges the occupancy hypothesis, including the long connectors.

## From a packing to all strand interiors

The [placement invariant](CubicHP/Park.lean) records each strand, its
ordered trace, its two transverse tip coordinates and its last axial
coordinate. The first H is on plane zero. For the entire list of strands
we require joint self-avoidance, distinct left tips, distinct right tips,
clear outward rays and an explicit bounding box. The last H coordinate
is even and at most $90(m+1)$. Every site is between planes $-4$ and
$94(m+1)$, and both transverse coordinates of **every core cell**
lie between $1$ and $100(g+1)$. This last bound follows from the tile
and extra rail bounds, including the caps. Keeping it in the interface
is important because a bound only on tips would leave the interiors
uncontrolled at a crossing. The transverse parity of each tip is the strand's assigned
color. The invariant combines across disjoint sets of rails and is
preserved by permutation of whole strands.

For each AC index reserve its tile and three extra rails. The latter
are at
$$
 \bigl(10(g+1)+6e+2k,2\bigr),\qquad k=0,1,2.
$$
All have even coordinate sum. The [separation proof](CubicHP/Reserve.lean)
puts them strictly outside all tiles and distinguishes every pair
of index and slot. [Matched groups](CubicHP/Matched.lean) use a cross
and the three idle rails. [Unmatched groups](CubicHP/Unmatched.lean)
use the three separate extra rails instead of the cross and keep the
idle rails. On an extra rail the entire actual strand, including all
its supply visits if present, runs straight in its word order.

Complete the two partial maps from packed AC indices to AB and BC
indices to [permutations](CubicHP/CompleteEdges.lean). When inserting
a new pair into a partial assignment, swap its current image and its
desired image. Injectivity in each coordinate shows that both images
are unused by the previous assignment. This gives one group of six
strands for every AC index while preserving all prescribed triangles.
All occurrences of the AB, BC and AC lists appear exactly once, together
with $3g$ idle occurrences.

[Graph.placement](CubicHP/Placement.lean) combines these groups and
permutes the resulting list into the exact compiler order. The proof
lifts a permutation of the *source programs* to the list of their
physical placements. This also works when two programs are identical.
The list of placed cells contains the required H site on every nominal
H plane of every matched tile.

## Assembling a single walk

Attach one P on each outward ray at each tip. [Spaced](CubicHP/Spaced.lean)
checks that all the resulting pieces remain jointly self-avoiding.
Between consecutive padded strands use a bridge with exactly
$\operatorname{steps}-3$ P letters, excluding its two polar endpoints.
Indeed the required number of P letters between the two H sites is
$\operatorname{steps}-1$, and the padded strands contribute two of them.

[Routing](CubicHP/Wiring.lean) requires such a simple path for every
pair of ends. Every path must avoid all padded strands. Paths with
different sources and different destinations must be disjoint. These
are the only simultaneous pairs used by the chain.
[ChainWalk](CubicHP/ChainWalk.lean) proves the spelling, unit steps and
self-avoidance by induction in compiler order. Each new connection has
a different source and a different destination from every later
connection, including the immediately following one.

[ToFold](CubicHP/ToFold.lean) converts the result into the actual free
walk on the word indices and identifies its occupied H sites. For the
empty list of strands the word is the single letter P.
[Graph.forward_of_routing](CubicHP/Threaded.lean) deduces the forward
bound for any edge-disjoint packing given this routing property. We now prove **CanRoute** for every such list of $6g$ strands.

## Routing the exterior connectors

Write $Y=100(g+1)+1$. Rank the right rails and the left rails separately
by decreasing $y$, breaking ties by decreasing $z$. Each rank is the
[number of strict predecessors](CubicHP/RailRank.lean), at most $6g$.
A preceding rail itself witnesses a strict inclusion between the two
predecessor sets. Hence distinct rails on one side have distinct ranks.

For the connector from $t$ to $u$ let $i$ be the rank of the right rail
$R$ of $t$, and $j$ the rank of the left rail $L$ of $u$. Use
$$
 D_R=100(m+1)+1+i,\quad D_L=10+j,\quad Z=Y+1+i.
$$
From the padded tips at $x=s_R=t.\mathrm{last}+1$ and $x=-s_L=-1$,
build two [outward arms](CubicHP/Arm.lean). Follow the respective ray
to $D_R$ or $-D_L$, move up to $y=Y$, increase $z$ to $Z$, then move
up to a common height $T\ge Y+1$. Each leg omits its initial site.
Join the tops along the open $x$ interval at $(T,Z)$, traversing it and
the left arm in reverse. [Overpass](CubicHP/Overpass.lean) proves the
spelling and unit steps through both bends at the top. The number
of sites excluding the padded tips is
$$
 c(T)=2D_R+2D_L-s_R-s_L+2T-R_y-L_y+2Z-R_z-L_z-1.
$$
The final $-1$ comes from the open interval. Put $b=\operatorname{steps}-3$.
The stated upper bounds on ranks and coordinates imply $c(Y+1)\le b$.
Both $s_R,s_L$ are odd. Thus $c(Y+1)$ modulo two is one plus the sum
of the two rail colors. This is the parity of $b$, since the compiler
adds one step exactly for unequal colors. Raising $T$ by
$(b-c(Y+1))/2$ gives exactly $b$ polar sites.
[Slack](CubicHP/Slack.lean) proves both arithmetic conditions over
integers before [Link](CubicHP/Link.lean) converts to list lengths.

Three checks establish simultaneous self-avoidance.

1. On each arm all four successive legs are simple and disjoint by
   their coordinate ranges. The two arms have opposite signs of $x$.
   Above $Y$ an arm is at its outermost $x$, outside the open span.
2. [PaddedBox](CubicHP/PaddedBox.lean) extends the clearance bounds to
   all tips, using distinct right rails to compare different last
   planes. Each ray therefore starts beyond the padded core sites on
   its rail. The other arm legs lie past the two end planes, and the
   open span is above every padded core.
3. For two connectors with distinct outputs and distinct inputs,
   [ArmOrder](CubicHP/ArmOrder.lean) separates the arms below or at $Y$.
   Rays on a given side have distinct rails. The transverse parts have
   different depths. A ray hitting another transverse part would have
   larger initial $y$ than the other arm, hence strictly smaller depth,
   contradicting the hit. Above $Y$ every site of a connector has its
   private $Z$, different for the two outputs. This argument permits
   the destination of one join to be the source of the next.

This proves [Build.canRoute and Graph.forward](CubicHP/Forward.lean).
As a separate executable test, [EmitRoutes](EmitRoutes.lean) compresses
the actual polar paths into runs of identical step vectors.
[The checker](check_routes.py) checks all 36 ordered joins on six
straight strands, including equal heights, extremes of the allowed box,
both colors and self-joins. Its interval tests check every occupied
lattice site because each run is axial and unit speed. All 450 pairs
required to coexist are disjoint. A deliberate backtrack preserving
the endpoints and length must fail the simplicity test.

## Approximate folds and the recovered packing

Let $B=2^r$, $g\ge B^2$, $M\ge B^2$, $m=KM$ and $K=4+6r^4$.
Fix any comparison packing missing $j$ triangles. Write $d$ for the
deficit of a fold whose ratio is at most $1+a/B$ with $0\le a\le2$.
[Approx.budget](CubicHP/Optimum.lean) compares it with the constructed
fold of deficit $\delta$ and gives $Bd\le B\delta+4ah$.
Use $B\lfloor\sqrt g\rfloor\le g$, $B\le m$ and $h\le1000gm$.
Then [FoldLoss](CubicHP/FoldLoss.lean) gives
$$
 B(d+g)\le 300000m(g+Bj).
$$
For $t$ triangles missed by the actual decoder, the [coding proof](CODING.md)
gives $BMt\le B\,10^{37}K^6(d+g)+192\Delta g M$.
Substitute and cancel $M>0$ to get
$$
 Bt\le 10^{43}K^7(g+Bj)+192\Delta g
 \le (10^{50}+192\Delta)r^{28}(g+Bj).
$$
The last step uses $K\le10r^4$ and $r\ge4096$.
[Code.transfer_exists](CubicHP/GraphTransfer.lean) fixes the family
before the graph, the fold and the comparison packing. Neither the
encoder nor the decoder takes a comparison packing as input.
[Graph.transfer](CubicHP/GraphTransfer.lean) also works for any
implementation satisfying the proved image inequality. The existence
proof still uses choices of field and representation data. This theorem
does not supply a running time or the reduction from general APX problems.

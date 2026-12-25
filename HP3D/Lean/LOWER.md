# Constructive half of the Lean verification

The target is the proposition `HP3D.Homogeneous`. The original
construction uses a choice of layouts on blocks with nearly
uniform local statistics. [Fixed blocks](FIXED_BLOCKS.md)
explains why this suffices. The following verified comparison
is common to those layouts.

## Geometric accounting

For a finite site set S put V(S) equal to its number of ordered
adjacent pairs. In [Geometric](HP3D/Geometric.lean) a valid
fold with H set S, h H's and rH nonempty H runs satisfies

    V(S) + 2 rH = 2 score + 2 h.

In fact V(S) plus the boundary counts twelve incidences for
each H. The existing score identity subtracts that same boundary.
For the word given by a list a of h gaps, each entry representing
H followed by that many P's, rH is at least the number g of
positive gaps, even with a positive last entry. Put r equal to
the number of positive groups and l equal to the number of gaps
with at least two P's. Define

    credit = 117520 V(S) + 322820 g + 130140 r + 133920 l − 1116440 h.

The exact coefficients are those of the signed comparison at
scale 235040, after paying for at most h−g consecutive H bonds.
Every eligible bridge satisfies credit ≤ 10 gain + 176280,
where gain uses the best bridge and 176280 is the fixed end cost.
Thus credit at least h + 176280 on sufficiently large uniform
blocks suffices. The precise hypothesis is `Lower.OnUniform`.
Alternatively, credit at least 2h − C on every sufficiently
large block, for a fixed C, suffices with no uniformity assumption.

[Links](HP3D/Links.lean) allows split layouts. Within each
disjoint piece count its ordered pairs. Add twice the number of
adjacencies from one piece to the next. This sum is at most the
volume of the union, which can in turn be bounded by the volume
of the whole H set. Translating a piece preserves its internal
count, and only relative shifts affect the crossing count.

## Physical placement

[Placed](HP3D/Placed.lean) works in the oblique coordinates
already used by the exact branch. A piece with gap list a starts
and ends at H and takes exactly the sum of 1 plus each gap length
in steps. It has a containing region, a straight-run budget and
a set of credited H sites. Every credited site has an actual
H index. An uncredited H still uses a distinct physical site.
Concatenate two pieces by identifying the final H of the first
with the initial H of the second. If their regions meet only
there, the combined path is simple and inherits both sets of
credited H sites. Their straight-run budgets add.

If the first and last heights bound the region, start one
vertical step above a virtual origin, translating the entire
walk. The resulting displacements form a bridge. A final P
tail can be appended vertically. These two modifications cost
at most two runs, independent of the tail length. The lemma
`Placed.earns` applies the previous credit calculation to the
original credited set, since its translate lies in the bridge's
actual H set.

[Ports](HP3D/Ports.lean) uses two disjoint parallel rays whose
tips are adjacent and have a diagonal crossover. For m ≥ 2
interior beads, the earlier ladder proof takes m−1 steps on
the rays. Entry and exit each add one step. For a single P use
one common tip, and for HH use the direct edge. The total
budget is at most five straight runs. The containing region
consists of both rays and the two H endpoints.

[LanePair](HP3D/LanePair.lean) and [SheetLanes](HP3D/SheetLanes.lean)
verify both traversals of three kinds of gap. At a right turn,
start one ray to the right of the end of each row. Their
abscissae agree or the upper one is one less. The left seam
goes up a level with the same two displacement choices and both
rays point left. Along a row of ordinate y in {0,1} at height z,
the gap on the unit interval starting at x owns the exterior
slot at (x+1−y,z) on its own face. A single P needs only this
slot. A longer gap may use either adjacent slot as its second
ray. A shared point of two exterior slots forces equality of all three labels.

[Stations](HP3D/Stations.lean) assembles a track of H sites if
it is injective, each gap is placed with at most five runs in
its prescribed region, and the exterior portions of the regions
are pairwise disjoint and avoid every station. The proof uses
induction, adding one gap at the front. With the height
condition the budget of five runs per H includes the virtual
first step and the final tail.

## Movable layers

[Loans](HP3D/Loans.lean) restricts an assignment of distinct
neighboring HH steps to the interior long gaps of a row. An
interior gap cannot have a partner outside the row. For the
two end gaps use the outside indices −1 and n, where n is the
number of gaps. They do not conflict with any interior assignment.
With a single gap only the first rule is needed. In particular
a row of at most three H's accepts every input.

[Row](HP3D/Row.lean) converts each loan to two consecutive slot
positions in space. Two different gaps cannot ask for the same
slot. The slot's owner uses it only on a positive gap, a borrower
can only access a zero gap or an exterior index, and the loans
are injective. All stations are distinct and none belongs to any
exterior slot. Assembly gives the whole row in either traversal.

[Deck](HP3D/Deck.lean) puts one such row on each face, with a
right turn between them. At the two occupied ordinates all sites
stay at or to the right of the left endpoint in that row. The
two turns at either end of a row can therefore use the full
exterior rays, including for unequal row lengths. The
[stack](HP3D/Slab.lean) exposes only the two left endpoints of the
whole path. The route between successive layers uses only those
two levels and extends left at its two incident rows. Its
intersection with either stack is just the incident endpoint.
The resulting stack still exposes its first and last endpoints.
Arbitrary iteration costs at most five runs per H, accounting
also for the virtual initial step and the P tail.

[LayerCount](HP3D/LayerCount.lean) gives a first score certificate.
Use two rows of three H's at each level. No loan is required.
There are nine internal edges per level and thirteen crossings
to the next, checked directly at the origin and transported by
translation. Adjacent levels join at x = 0 with alternating
entry face. With n+1 levels the volume is at least 44n+18 by
induction. For h = 6n+6 gaps this proves a bridge score of at
least 16n+3+g. Leave at most five final gaps for a straight
bridge. Each costs at most eleven in the tripled comparison,
so for all lists the verified bound is

    3 value(4,a) ≥ 8 h + 3 g − 94.

Substituting in the signed price suffices for the local margin
when 5g ≥ 4h and h ≥ 2500, even on discarding r and l.
This comparison makes no assumptions about matching or uniformity.

[Menu](HP3D/Menu.lean) now covers the eight shapes of
[BORROW](../BORROW.md). Write the gaps with the earliest flag
in the low bit. A clear bit on a long gap requires a distinct
adjacent HH partner. For a cut through the matched word, retain
just the assertion that each row with clear interior can be
placed. This assertion passes to suffixes. The kernel checks
the two forbidden masks for each shape against both possible
row orders. The right endpoints align. Thus any allowed move
occupies a whole level and consumes k−1 internal gaps, leaving
the outgoing gap free.

[Cross](HP3D/Cross.lean) checks the internal counts and all
128 crossing payments by counting links between actual finite
sets in the FCC lattice. For each predecessor, phase and new
shape, there exists a shift achieving the listed payment.
The choice suffices whether or not it is optimal. Translation
gives the same payment at any height and horizontal position.
It also preserves the left endpoints needed for the next seam.

## Verified moving-layer prices

The two estimates in [LayerOffers](HP3D/LayerOffers.lean) are
valid for every list of h actual gaps with g positive gaps. Put
d equal to the number of set bits among the first h. It suffices
that every clear row interior can be routed. In particular one
may set bits at the unmatched longs of any partial matching.
With S = value(4,a) the two inequalities are

    12 S ≥ 35 h + 12 g −  9 d − 1438
    50 S ≥ 149 h + 50 g − 60 d − 4402.

These give the rates of [CORE_BAND](../CORE_BAND.md) rows
33 and 34. Their larger fixed losses avoid needing a third
certificate for the optimal short ending. Without any matching,
d can be taken equal to l. Combining the first inequality with
the six-site estimate gives the local margin for 3g ≥ 2h and
h ≥ 6000. No limit argument enters any of these inequalities.

For triples (A,B,C) = (47,9,12) and (199,60,50), respectively,
the kernel proves the following statement. Given phase p, a
preceding shape i and the current bit word m, there is an
eligible shape j of size k such that

    A k + V(1−p,j,m >> k) ≤ V(p,i,m) + C (E_j + X_pij) + B d_k.

Here d_k counts ones in the lowest k positions. The [two
proofs](HP3D/Borrow1.lean) use the [same checker](HP3D/Rates.lean)
with [different prices](HP3D/Layers1.lean). No property of the
external search is needed. Each V uses 22−size(i) bits. All
prices are in [0,511] by definition.

[Movable](HP3D/Movable.lean) iterates a winning choice down to a
tail of at most nine H's. The induction retains the first
physical layer of the suffix as a subset of its credited sites.
Consequently all crossings used in the sum are present in the
joined stack. The outgoing gap at each cut pays for the seam.
The prices telescope because the suffix inherits the same word
shifted by k. Charge 511 for the first price and 9A for the
tail. Use predecessor zero at the beginning and subtract its
fictitious crossing, bounded generously by 42. The straight
tail needs no reward. The error is thus 511 + 9A + 42C.

### How 134,217,728 inequalities are checked

Write m = x + 1024 z with x < 1024. Each check handles every
possible z modulo 4096. [Parallel](HP3D/Parallel.lean) proves
the arithmetic of base 8192 digits. No digit sum may reach the
base, so no carry is possible. For k = size(i), split the
22−k price bits into 10−k low bits selecting a page and 12
high bits selecting a digit. The digit stores the complement
511−V. [Window](HP3D/Window.lean) verifies both addressing rules.

* The destination page for shape j is indexed by x >> size(j).
  Its digits give all 4096 complements in the needed order.
* The source page has index x mod 2^(10−k). In that page the
  remaining k bits of x fix the low bits of the digit index.
  Select those digits at stride 2^k, recover V, and repeat
  the resulting block 2^k times.

Each eligible shape adds the source, destination complement
and constant 3585 + C(E+X) + B d_k − A k. This constant lies
between 0 and 6285. The resulting digit is at least 4096
exactly when the price comparison holds. An ineligible choice
contributes zero. Bitwise OR over all eight choices must set
bit 12 in each digit. [Batch](HP3D/Batch.lean) lifts the
checked groups of 16 low words to both phases and all eight
predecessors, covering every bit word. This works even when
the actual suffix has fewer than 22 H's.

The committed Lean files are self-contained. Optional witness
regeneration from Lean uses `python3 tools/make_layers.py`
with a C++17 compiler. The [generator](tools/make_layers.py)
uses the original BORROW search. Only the Lean kernel checks
the witnesses and infers the score bounds.

## Joint scan labels

[Ordered](HP3D/Ordered.lean) proves the maximum matching claim
without decomposing the alternating paths. Mark an edge eligible
if its gap endpoints are zero and long, in either order. In
forward order, select an eligible edge exactly when its predecessor
was skipped. Map each edge of any other matching to itself if
selected, otherwise to the preceding edge. This is injective
because consecutive edges are disallowed in the other matching.
Reverse the construction using successors for the backward scan.
Both ordered matchings are maximum, so they have the same size v.

[Unmatched](HP3D/Unmatched.lean) verifies that the partner
operation is an involution on used positions and sends a used
long to a zero. Sending each selected edge to its long endpoint
is a bijection onto the used longs. Thus the unmatched bits
give a valid loan witness, with exactly x = l−v ones in both
scans. The moving-layer estimates now apply with this x.

[Coupled](HP3D/Coupled.lean) records each capped gap with the
two possible directions of each scan's arrow, measured in the
original coordinates. A single has no arrow. At any position
the two arrows of one scan cannot both occur. A forward arrow
pointing left forces a backward match at the position since
it is the right endpoint of an eligible edge. A backward
arrow pointing right similarly forces a forward match. These
tests put every label in the 15-symbol alphabet. Adjacent
arrows must pair across eligible edges and each eligible edge
must have its left endpoint used forward and its right endpoint
used backward. Lean counts 43 permitted transitions. The
resulting label path starting at an added single closes
back to that single after exactly one plus the list length.
This is the small COUPLED graph, before adding history for
the sheet polynomial.

## Sheet repairs

[Intervals](HP3D/Intervals.lean) allows a route between two
scheduled stations to span any positive number of gaps. Its
territory consists of the closed interval of proposed stations
and the reserved exterior regions of the intervening gaps.
Consecutive territories intersect only at their common station,
by injectivity and disjointness of the exterior regions. Each
route covers every claimed site in its interval. Induction on
remaining length proves physical placement of all claims, with
the budget still at most five straight runs per gap.

[Elbow](HP3D/Elbow.lean) and [ElbowRow](HP3D/ElbowRow.lean)
verify the two-gap repair on either face in either traversal.
Its two exterior tips are the ordinary entrances for the
two gaps. If both gaps have at least two P's, put the entire
intervening string, including the middle H, on the ladder.
For a single P in the second gap, climb to the first tip,
use the ladder to end with the middle H at the second tip,
and pass through the vacated station to the final H. Reverse
the roles for a single P in the first gap. The endpoint H's
are always credited. In either single case the proof also
credits the new middle site explicitly.

### First broad sheet estimate

[RepairMask](HP3D/RepairMask.lean) keeps the ambient forward
matching. For slot allocation alone, pretend each unmet request
other than at the last step has a single P. Every other interior
long retains its loan. A final long uses the exterior spare.
The step after an unmet request is positive, since the forward
scan covers the earlier endpoint of each eligible edge.

[Repaired](HP3D/Repaired.lean) scans the row from its initial H.
Use two consecutive gaps together at an unmet request when
possible, then advance by two. Otherwise use the ordinary route
and advance by one. The two slots of a repair were reserved
by its two positive gaps, so intervals are disjoint off the
stations. Every H station except one immediately following an
unmet request is credited. The count below conservatively
ignores the relocated H even when its location is known.

[Paired rows](HP3D/PairDeck.lean) and [stacks](HP3D/Wide.lean)
give two W-site rows on each of N levels, consuming h = 2WN
gaps including the tail. The credited H set covers the rectangle
except at most d sites, where d counts all unmatched longs in
this interval of the original word. Gaps on turns and seams
are unrestricted and the final P run is retained.

[Wall](HP3D/Wall.lean) checks the nine neighbors on the infinite
two-face slab directly in the FCC coordinates. In the full
rectangle every interior site has all nine. Even on counting
only those sites the ordered edge count is at least
9h − 36(W+N). Deleting d sites loses at most 18d ordered
edges, counting both orientations of every edge at a hole.
Hence the [finite bound](HP3D/WallScore.lean) is

    2 value(4,a) ≥ 7h + 2g − 18d − 36(W+N).

In a [limiting sample](LIMIT.md), W = n²m and N = n. Then
36(W+N)/h ≤ 36/n. [FlatSheet](HP3D/FlatSheet.lean) proves
Q ≥ 7/2 + G − 9x, with no hypothesis on x or G. This is
only the estimate using horizontal loans. The more precise
sheet polynomial needs transfers between rows and additional
contact credits.

### Transverse and shifted local routes

Use repair order on face y. Put u = 2y−1. The H endpoints are
at abscissas X+u,X and height z. Write A for the entrance at
(X,y+u,z), C for the one at (X,y+u,z−u), and B for the one at
(X+u,y+u,z−u). Superscript + indicates one step outward.
The lemmas below include the two traversal orders and all actual
lengths, with the stated regions. They establish local feasibility.
The assignment, disjointness and savings for simultaneous choices
remain separate obligations.

* [Transfer](HP3D/Transfer.lean) routes a long on A,C or on B,C.
  The two entrances touch their respective H's, they are adjacent
  and each pair admits a diagonal for the odd crossover.
* [Raised](HP3D/Raised.lean) uses B,A instead. At even length
  join the rays at equal depth. At odd length use the intermediate
  point on the C ray one step deeper. Both steps are legal, the
  rays have distinct fixed coordinates, and the point C stays free.
* [AtTip](HP3D/AtTip.lean) and [Cascade](HP3D/Cascade.lean)
  use B,A as first and last P with all remaining P's routed
  between them by the ordinary ladder on C⁺,A⁺. The last variant
  uses B,C and the elevated tips above C and its successor.
  First and last are adjacent and the first elevated tip touches
  both. This handles two and three P's without extra space.
  The first variant uses just the base of B and the upper part
  of C. Hence successive variants can partition a ray by depth.
  These detours need at most seven straight runs.
* [Reposition](HP3D/Reposition.lean) places a new middle H.
  In EXCHANGE, follow A,C with the last point C used for H.
  Continue from C via the successor's own entrance and its
  horizontal or transverse spare. In UPSTREAM use A and its
  translate one plane in the opposite direction. The relocated
  H is at the similarly translated successor entrance. Start
  the second ladder right at this H and finish at the ordinary
  successor entrance. This handles even a single P. In both
  cases the two portions meet only at the relocated H and
  together cost at most ten runs. The old H station is excluded
  from the asserted region. The single-gap moves into a vacant
  site are proved separately by checking both incident steps.

### Independent row offsets

[Offsets](HP3D/Offsets.lean) and [SlideIndex](HP3D/SlideIndex.lean)
use 2N rows numbered from zero. On row k, begin with index wk
plus an arbitrary shift d(k) in [0,t), adding X for increasing
rows or w−1−X for decreasing rows. The abscissas are signed.
At a turn the two right endpoints sum to 2w−2 plus the
difference of the shifts. Divide this difference by two,
giving the larger part to face zero. At a seam the two left
endpoints sum to the old shift minus the next. Give the larger
part to the old row. Both rules advance the sequence index by
one and use the allowed alignments. The start and finish formulas
give indices 0 and 2wN−1. For w ≥ 2t+6 every row covers
the entire common interval [t,w−t−1].

[SlideSeal](HP3D/SlideSeal.lean) permits a row to occupy its
own stations, exterior sites and even central sites strictly
inside the common interval, all at heights 0 through N−1.
The two end lanes of any row therefore avoid the other rows.
Given disjoint row placements, [Lineup](HP3D/Lineup.lean)
inductively joins each to its successor using the two end
lanes at that join. The partial walk lies in the completed
regions and the current row with its incoming lane. This
invariant leaves its outgoing lane free. The row budget of
seven runs per gap includes the shifted detours. A seam
requires at most five. The total budget includes the two end
extensions, giving a bridge eligible for value 6.

In [SlideBuild](HP3D/SlideBuild.lean), Build.volume_le pays
for all geometric contacts of sites credited by the rows.
Build.score compares the result with the fixed rectangular
wall. For row costs covering its omitted sites in [0,w−1],
the bound is 7h+2g ≤ 2 value + 18 sum(cost) + 36(w+N).
Each cost must include any omissions caused by shifting an end.

### Simultaneous basic transverse loans

[Occupied](HP3D/Occupied.lean) uses the forward scan of the
ambient list, even at both ends of a cut. Keep the assigned
zero in signed local coordinates, allowing one step past either
end. Unmatched requests at the last step get a separate end
slot. Every horizontal use of an internal slot implies its
reservation bit M, positive or matched. The [row rule](HP3D/BorrowRow.lean)
gives approved requests their transverse spare. Pair the
remaining requests in chain order with their positive successors,
skipping requests already consumed. An omitted station must
follow an unmatched long whose request was denied.

In [Booking](HP3D/Booking.lean) map a slot at X to the same face
one plane away in direction −u. Take it if that row exists,
t+1 ≤ X ≤ w−t−2 and the target M bit is false.
Every such X is internal on both rows. For either row the gap
index is the block origin plus a fixed base plus its own shift.
[FreeSlot](HP3D/FreeSlot.lean) permits all home uses with M true
on this band, and all approved visits. Two visitors to the same
site would have the same face and source height. A visitor and
a home user would require opposite values of the very same bit.
All exterior sites stay between the extreme heights.

For each station column t+2 through w−t−3 with an existing
target row, charge one potential deletion if the preceding
gap is unmatched and its target reserved. Elsewhere charge one
unconditionally. [Trial](HP3D/Trial.lean) bounds omitted sites
by the sum of these charges and proves the finite score bound
above for every offset vector. This first product uses the
forward scan throughout. The stronger sheet needs both scans
and further routing and contact credits.

### Alternating scans and restored H's

[Retrace](HP3D/Retrace.lean) reverses a physical placement.
Reverse the list of straight runs and negate their directions.
The same physical H sites have witnesses at complementary indices.
[ReverseScan](HP3D/ReverseScan.lean) identifies the left matching
of the reversed gap list with the original right matching by
induction on the edge position, including the two end edges.
Under reversal the debt potential changes sign and the cut
index is complemented. Thus the rate of M remains G+v in both
orders. The corresponding unmatched rates also agree.

[ScanFrame](HP3D/ScanFrame.lean) reverses both rows of odd
heights while choosing routes, then puts the result back into
chain order. In both frames the station after a gap at X has
abscissa X, and the next gap is at X−u. Each test reads the
full ambient list in that frame. The [slot partition](HP3D/Host.lean)
uses the receiving row's own M bit, regardless of the order
of the source. [Alternating](HP3D/Alternating.lean) builds a
valid bridge with simultaneous basic transverse loans.

In [Holes](HP3D/Holes.lean) an interior station at X is skipped
exactly when its request is blocked and X+u was not skipped.
Every unskipped station is credited. If the station is skipped
and the successor gap is a single, the tip at X−u and the station
at X−u are both credited. The latter assertions are about the
sites of actual H's in the same fold.

### Two edges recovered per single partner

In [Recovered](HP3D/Recovered.lean) let S be the reference
wall, D the declared deletions, K = S \ D the retained sites,
B a credited set containing K, and E = B \ S. Each station
has at most nine neighbors in S. The disjoint decompositions
of S and of K ∪ E give

    V(S) + V(D) + V(E) + 2 links(E,K) ≤ V(B) + 18 |D|.

Here V counts ordered pairs and links counts edges from its
first argument to its second. This identity leaves distinct
accounts for further contacts. [SecondEdge](HP3D/SecondEdge.lean)
uses two units of geometric credit at a moved H. Its neighbor
at the next station is retained. A second neighbor q in S
is either retained or deleted. In the latter case, credit
the original deleted edge from the skipped station to q.
The two cases use different accounts.

[RepairSites](HP3D/RepairSites.lean) proves that for a skip
at (X,y,z), the new H at (X−u,y+u,z) touches both the next
station and q = (X−u,y,z+u). All such new H sites are distinct
and exterior. The skipped station touches q as well. A reversed
claim on this edge would have to use the same face and the
opposite height increment, impossible since u is fixed and
nonzero on that face. [SingleGain](HP3D/SingleGain.lean)
declares every station outside the common band deleted, as
well as every skip. Within the interior it recovers four
ordered edges for each skip with a single successor. This
reduces the geometric cost there from nine to seven.

### Consecutive blocked requests

In [PairDiscount](HP3D/PairDiscount.lean), write b for the
blocked bit at the current station, c for that of its successor,
and u for the test that the successor is a single. Then uc = 0.
Let p and q indicate whether the preceding and current repairs
start. In the interior q = b(1−p). The following inequality
holds for every such choice of bits in ordered edge units.

    (18−4u)q + 9pb ≤ 18b − 4bu − 9bc + 9qc.

Indeed b = 0 is immediate. For b = 1 and p = 0 we have equality.
For b = p = 1 the right side is at least 9. Thus every adjacent
pair of blocked requests saves 9/2 geometric edges. Off the
interior charge 27, enough for a full deletion and incoming 9.
[PairSum](HP3D/PairSum.lean) cancels the two boundary terms
along each row with at most nine units lost per row.

The three interior terms now use two independent rows each.
On the source row use the masks D, D with a single successor,
and D with another D following. On the target row use M, M,
and M with another M following, respectively. The repair order
on the target row also advances in the same spatial direction.
[PairAverage](HP3D/PairAverage.lean) bounds each product error
by 4/n in absolute value, covering both signs of the coefficients.
[GridAverage](HP3D/GridAverage.lean) averages the two scan orders
with an error for one extra level when n is odd. Together with
the rim and ends this costs at most 509/n in the normalized
ordered inequality. [SlidePairs](HP3D/SlidePairs.lean) passes
to the limit and gives the first line of SLIDE (2).

### Vertical and cross-face credits in the same fold

[Forced](HP3D/Forced.lean) uses F = D with no preceding D.
If F holds and the target slot is reserved, the miss must
start a repair. Its predecessor is in the common band, has
no D, and cannot have started a repair. Write F₁ for F with
a single successor. Restrict these extra credits to stations
at least six rows from each end and at least t+3 columns
from either side. This ensures that every neighbor used below
is in the previous interior. The bounds with this slightly
wider margin suffice in the limit.

* [Vertical](HP3D/Vertical.lean) uses the edge from (X,y,z)
  to (X,y,z−u) whenever both endpoints start forced repairs.
  It gives two ordered units back because both stations are
  deleted. This edge cannot be an earlier refund since X is
  constant. Nor can it recur reversed since u is constant on
  the face. If both tests use F₁ there is also a vertical
  edge between the two exterior H sites, worth two more units.
* [Across](HP3D/Across.lean) uses the three edges from each
  forced deletion on each face to forced deletions at
  (X,1−y,z), (X+u,1−y,z) and (X,1−y,z+u). Each claim is
  worth one ordered unit. The three destinations are distinct,
  and an ordered edge determines the starting station.
  Reversing a claim can use the other ordered unit, even if
  one orientation is lost to the margin.

[SlideGain](HP3D/SlideGain.lean) separates the accounts by
the face coordinate. It combines both kinds of vertical edges,
the earlier two-edge refunds and all three cross-face directions
in the same loss inequality. Its finite score estimate applies
to every choice of the offsets.

### Reallocating part of a column or a vacated station

[Tokens](HP3D/Tokens.lean) normalizes each face by multiplying
X and z by −u. Increasing the first coordinate by one follows
the scan, increasing the second moves to the transverse target.
At each integer pair use three distinct resources, the station,
the first site of the outer ray, and the rest of the ray. Even
on different faces, two resources meeting in a physical cell
must have the same face, coordinates and type. Indeed stations
are internal and rays external. Meeting rays agree on X, z and
the side of the sheet. The first site and the rest are disjoint.

[Solo](HP3D/Solo.lean) proves ten one-gap templates. They cover
HH, the ordinary single and two moves of a single into another
row, both horizontal spares, the ordinary transverse spare,
the lift and both shifted routes. In particular a shifted
route uses only the **base** of the preceding transverse column
and the **top** at the target besides its own column. This
works for an isolated diagonal bypass as well as for a series
of shifts. The bound is seven straight runs per gap.

[Duo](HP3D/Duo.lean) proves five paired templates, two ordinary,
one upstream, and both possible spares in an exchange. In the
ordinary two-long case it uses the ladder directly, so the
missing station is available to another piece. With a single
partner it reserves that station for the P. The formal statement
records the actual location of the moved H whenever it is used
for a credit.

[Jobs](HP3D/Jobs.lean) assigns the starting H to a piece. The
common endpoint belongs to the next piece, with the final H
forming a piece by itself. [PatchRow](HP3D/PatchRow.lean)
concatenates pieces in scan order. Uniqueness of assignments
ensures that consecutive subwalks intersect only at the common
endpoint. [PatchSheet](HP3D/PatchSheet.lean) returns the actual
bridge credit inequality from a valid assignment in all rows.
The hypotheses still require correct lengths and pairing,
locations clear of the seams, and uniqueness for every resource.
These tests are explicit obligations of any simultaneous policy.

### A simultaneous bypass and lift policy

Use the uncut matching and the common interior of each shifted
row. We keep the ordinary transverse loan for every unmatched
long with an unreserved target. Additionally consider a request
in F for which the predecessor and successor positions are in
the common band and the target row exists.

* If the target and its predecessor are both unreserved, lift
  the long to those two slots. Do this even when no upstream
  request will use the vacated slot. The long already had an
  ordinary loan, and the preceding gap cannot consume it.
* If the target is a single with an unreserved predecessor,
  bypass it using the shifted ladder. It uses the preceding
  base, the ray above the single, and its own column.
* When an F request has a lifted target it can borrow the
  released column. This is the original two-level lift event.

The precise guards are in [LiftRule](HP3D/LiftRule.lean).
The extra test for both neighbors in the common band changes
only the margin. The final gap of a row never needs a foreign
loan. Its exterior horizontal fallback remains available.

[Dispatch](HP3D/Dispatch.lean) pairs the remaining misses anew.
[Requests](HP3D/Requests.lean) and [Regroup](HP3D/Regroup.lean)
charge the resources of a two-gap job to its contributing
indices. On one level, ordinary and assigned columns are
disjoint by the matching. Visitors to that level come from one
row only. Two such requests can compete only if adjacent, with
the latter using its predecessor's target. This requires F and
rules out the preceding request. [Board](HP3D/Board.lean)
therefore only needs to check the host's own use of each
requested resource. [Available](HP3D/Available.lean) checks
the three permissions. A free gap has no horizontal use.
A single with an unreserved predecessor cannot be a partner,
so its upper ray is free. A lifted F cannot be a partner either,
and uses neither part of its old column. The positive gaps in
the latter two cases cannot be matched zeros.

[License](HP3D/License.lean) converts these local facts into
the full bridge hypotheses. The resulting theorem
`Patch.lift_earnings` supplies the H's credited by every job
simultaneously at every legal offset vector.

### Releasing a horizontal assignment

At a matched long, move the spare to the transverse target
whenever that target is in the band and unreserved and the
successor is not requesting a transverse loan. This is
independent of whether the released slot will be used. At
an initial unmatched long in F with such a released target,
use that target as the new transverse spare.

[Reroute](HP3D/Reroute.lean) treats the owner's change as a
separate operation. A gap with a horizontal spare is not an
unresolved request, so changing its mode cannot affect the
denial bits or the greedy pairing. No local use changes apart
from giving up the old spare. The uniqueness of the matching
ensures there is no other owner. The old target is a zero
and uses no primary slot. The new spare cannot compete with
the successor's route since the successor is not requesting.

[ReleaseSlot](HP3D/ReleaseSlot.lean) shows the owner's test
is independent of all instructions on requests. A newly
accepted requester previously missed, since the assigned
zero is reserved and is neither a single nor a long.
[ReleaseRule](HP3D/ReleaseRule.lean) compiles the revised rows
into one board. Even an unused spare of a consumed owner
is covered by the resource proof. Only the owner's switch
preserves the pairing. The newly accepted requests are removed
before greedy pairing as required.

### Using a vacancy

Test three successive rows at the same X for F with a single
successor, F with a long successor, and a positive outside F
and T, respectively. [HardTarget](HP3D/HardTarget.lean) and
[Vacancy](HP3D/Vacancy.lean) prove that the first two positions
start their respective repairs on the RELEASE board. In fact
both targets are positive so neither is a released zero. The
third row prevents both a bypass and a lift at the middle
request. The middle long is not a fresh single and it cannot
be lifted with a positive third row.

The new two-gap template in [Duo](HP3D/Duo.lean) returns the
first displaced H to its station. The long uses the same two
columns as the ordinary repair and the following P visits the
middle row's empty station. [Bare](HP3D/Bare.lean) proves this
station is free of **all** old resource claims. The job that
would start there is inactive, and the two-long repair makes
no central claim there. [Vacate](HP3D/Vacate.lean) proves
the only new claim is for that station. Its address determines
the requester, so all these changes coexist. Implementing this
as a replacement after pairing leaves the other jobs intact.
This gives exactly the restored station in the credited H set.

### Actual residual pairing and unspent credits

[Residual](HP3D/Residual.lean) identifies the stations lost on
the vacancy board. A canceled vacancy source has a single
successor. That successor cannot itself be a request. Hence
replacing the pair after the scan has the same effect on
missing stations as canceling its source before the scan.
[Cancellations](HP3D/Cancellations.lean) characterizes all
four cancellations exactly in the interior, a bypass, borrowing
from a lift, receiving a released zero, or the vacancy move.
Each occurs at a blocked F, so a preceding repair is impossible.
Proactive changes of spares at other positions leave this list
unchanged.

Use the earlier notation b,d for consecutive blocked bits, u for
a single successor and p,q for consecutive *actual* repair starts
at the previous and current position. Write c for cancellation.
Then q = b(1−c)(1−p), c implies b and excludes p, and ud = 0.
[Rebates](HP3D/Rebates.lean) verifies the exact local identity

    (18−4u)q + 9pb + (9+5u)c + R = 18b − 4bu − 9bd + 9qd.

R vanishes unless b = 1 and d = 0. In that case it equals
9(1−u) for a cancellation, 9−4u when consumed, and zero
otherwise. Thus a consumed last miss has either five or nine
ordered units still available. A canceled request with a long
successor that does not miss has another nine. These residuals
will be needed for later changes.

[BaseLedger](HP3D/BaseLedger.lean) proves the bound with the
whole term (9+5u)c + R summed over the interior. It proves
retention of the next station and the two-edge refund for
every surviving interior repair with a single partner. It
leaves the other between-repair edges for separate counting.

### Edge credits on the revised sheet

[EdgeFund](HP3D/EdgeFund.lean) defines a residual credit for
each ordered pair i,j of deleted stations. Let W be the chosen
set of repairs with a single partner and a credited moved H.
Add one if the old stations touch. Add another if both are in
W and their new sites touch. Subtract one if the refund from
i in W uses the edge to j, and likewise for j to i. Those two
subtractions cannot both occur, and each requires adjacency.
The result is symmetric and nonnegative.

[RepairCredit](HP3D/RepairCredit.lean) sums this formula.
The sum before subtractions is the ordered volume of the
deleted set plus that of the moved set. The two deductions
cost exactly twice the number of refunds made through
deleted neighbors. Adding the direct links to retained sites
gives at least four ordered units per member of W **plus**
the whole residual sum. This proves the stated credit against
the volume of the same physical walk.

[Diagonal](HP3D/Diagonal.lean) evaluates the credits. A
vertical pair pays at least one, or two when both moved.
Every cross-face edge pays at least one. For the diagonal
from (X,y,z) to (X+u,y,z−u) only the second repair could
have spent the edge. If it did, and the first is in W, both
moved sites touch because the two movements are translations
by the same vector. Thus this direction pays whenever the
first is in W or the second is outside W, covering both
DIAGONAL and the two-long extension of SPAN.

[EdgeIndex](HP3D/EdgeIndex.lean) and [EdgeSum](HP3D/EdgeSum.lean)
sum one orientation of each of three cross-face directions,
and both orders for the vertical and diagonal directions.
The latter two change height with a fixed sign on each
face, with only the diagonal changing X. These seven classes
of ordered edges do not overlap. The bound is for the actual
deletions after cancellations. Further work is needed to price
them in terms of independent row masks.

## Rejected shortcut with compact horizontal layers

This is a diagnostic in exact Python arithmetic. No Lean proof
depends on it. Run `python3 tools/probe_layers.py` from Lean.
It rules out the following particular route to the signed estimate,
without giving an obstruction to the approximation theorem.

Use oblique coordinates. In each successive plane choose one of
the 59 sets in the script. A five-digit entry abcde specifies
0 ≤ x ≤ b, −a ≤ y ≤ e, −c ≤ x+y ≤ d. The final eight sets are
two-row rectangles. Traverse a Hamiltonian path from (0,0) to
(0,1), alternating with the reverse orientation. Translate the
next plane by 0 or −1 in x from its predecessor. Internal long
gaps require a common exterior tip of their endpoints and a second
exterior tip displaced from that tip by the H step or its negative.
Tips must be distinct and avoid the two left seam tips at (−1,0)
and (−1,1). Ignore all further restrictions on the P paths.
The last gap of a plane is unrestricted.

Repeat fifteen long gaps followed by forty-five zeros. For every
phase, starting index modulo 60 and shape, enumerate all eligible
paths. The only pruning of a partial path, besides reaching the
terminal too early, excludes a future nonterminal vertex without
two remaining possible neighbors including the current tip.
Assign the exterior pairs by trying all disjoint choices.
For each legal transition i to j let y count the internal edges of
j plus its best crossing from i. In the oblique coordinates the
three lower neighbors of (x,y) lie at (x,y), (x+1,y), (x,y+1).
Use the two possible relative shifts. Nonconsecutive levels have
no edges. The integer check verifies all 258,656 inequalities

    5 y − 21 |j| ≤ potential(before) − potential(after)

with potentials from 0 to 175. An arbitrary fictitious predecessor
can only raise the first payment. Telescoping gives at most
4.2 geometric edges per H in the limit, or 252 per period.
The signed estimate would need 60005160 / 235040 > 255 per
period even without the positive margin. Bounded end corrections
cannot remove the gap. This test explains retaining the original
construction program. It does not rule out other shapes, other
detours, or a proof against a different upper bound.

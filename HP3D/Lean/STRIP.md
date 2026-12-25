# Folded strip in Lean

This construction is shared by [STEEP](../STEEP.md),
[PLAIN_STRIP](../PLAIN_STRIP.md) and several further offers.
We can afford any fixed end loss since the lower bound concerns
the limiting sample. All volumes below count **ordered** edges.

## Two unequal sides

[StripSpine](HP3D/StripSpine.lean) puts three bar sites in each
level on each of two faces. Their x coordinates are 0 through 2,
their y coordinates 0 and 1. The six together have volume 18,
and each consecutive pair of levels adds 26 directed crossings.
Thus a stack of q positive levels has volume at least \(44q-26\).

A section of a single side, with n levels beginning at z, supplies
the y=0 half of these bars. Let A contain all further H sites
claimed on this side, at the same levels and with \(y\le0\).
Let W contain both halves of the bar in each of these levels
and in one additional level on either end. Give the section
\[
 M=22n+\mathrm{vol}(A)+2\,\mathrm{links}(A,W).
\]
Here links counts edges from the first set to the second.
[StripExtra](HP3D/StripExtra.lean) shows that joining two
successive sections gives at least the sum of the two M's plus
twice the links between their extra sets. The two padded walls
can overlap since the sets sending links into them are disjoint.

[StripMirror](HP3D/StripMirror.lean) aligns the top levels at
zero, keeping the first side at heights \(1-n,\ldots,0\) and
inverting the second side by \((2,1,0)-p\) from levels
\(0,\ldots,m-1\). Put \(k=\max(n,m)\). Temporarily include the
full bar at all levels from \(-k\) through 1. It contains both
padded walls. The two sets of extra H sites are disjoint and
avoid this bar. Their mutual links are free to discard.

[StripVolume](HP3D/StripVolume.lean) deletes the fictitious
sites. There are \(6(k+2)-3(n+m)\) of them, each costing at most
24 in volume. The temporary bar contributes at least
\(44(k+2)-26\). Thus for the actual union S of the specified
H sites,
\[
 M_1+M_2\le\mathrm{vol}(S)+226+50|n-m|.
\]
This bound needs no assumptions on the positions of bends,
the gap lengths, or the details of the menu. Those data still
have to realize the two lists and the promised H sets.

## Connecting the two sides

A side certificate begins and ends at x=0 in its local y=0
plane. This is the natural cut after an even number of moves,
since each move toggles the phase. Restrict all points on that
side to its assigned levels and \(-65\le x\le65,\ y\le0\).

[StripCrown](HP3D/StripCrown.lean) routes any number of steps
\(s\ge5\) from \((0,0,0)\) to \((2,1,0)\) above both sides.
Go up one, take an \(s-4\) step ladder along z from \((0,0,1)\)
to \((0,1,1)\), move two in x, then go down one. The diagonal
rung realizes the other parity. No contact is required on the
intervening beads. [StripSides](HP3D/StripSides.lean) joins
this path to the two actual walks after inversion.

[StripArms](HP3D/StripArms.lean) consumes the remaining flanks.
From the bottom of either side descend one level and go straight
out, to the left at y=0 and to the right at y=1. The inverted
side has x at most 67 and both have x at least −65. With 66
gaps on each flank the arms therefore attain the x extrema of
the entire assembly. They cannot meet one another or the
opposite side, even for different bottom levels.

[StripTurn](HP3D/StripTurn.lean) exchanges x and z, which
interchanges two of the three cubic coordinates and preserves
all steps, volume and straight segment counts.
[StripScore](HP3D/StripScore.lean) then applies the bridge
optimizer to the exact input t, reserving its last outgoing
gap. Given the two side certificates, the stated margins and
the turn budget (side costs plus 13), this gives
\[
 M_1+M_2+2\,\mathrm{positives}(t)\le
 2\,\mathrm{value}(N,t)+2|t|+226+50|n-m|.
\]
Here N is the optimizer's budget parameter. A separate
argument is needed to choose the two sides from a paid list.

## Cutting a paid list

[StripTickets](HP3D/StripTickets.lean) groups consecutive moves
in pairs, so each pair can start at the left endpoint and end
at the left endpoint. A ticket records a nonempty input word,
a positive height at most six and a nonnegative ordered payment.
It includes the outgoing bridge. [StripSupply](HP3D/StripSupply.lean)
specifies the following uniform property for a list with bound D.

* Every ticket has payment at most D.
* On any nonempty contiguous sublist and at any starting height,
  one can realize a side on a prefix of that sublist's concatenated
  word. Its levels are the sum of the ticket heights. Its straight
  segment count is at most D times the number of tickets. Its M
  pays the sum of their amounts up to a single loss D.

This permits the final bridge to be left out, and the entry
into the first move to lose its fictitious predecessor.

[StripCut](HP3D/StripCut.lean) starts with at least 213 tickets.
Set aside 66 on the left and 67 on the right. On the remainder
of total height H, choose a prefix reaching \(\lfloor H/2\rfloor\)
with overshoot at most five. At least 80 tickets were available,
so even after losing the next five tickets there is a nonempty
second side. Their heights differ by at most 40. Any unused final
bridge of the first side joins the five-ticket middle. Any unused
final bridge of the second joins the right flank. Reserve the
last gap for the optimizer. The cuts cost at most \(138D\), the
two side certificates at most \(2D\), and the mismatch and end
volume loss at most 2226. The two side costs plus 13 fit the
budget when \(N\ge D\).

For at most 212 tickets, charge the entire list at \(212D\).
Thus [StripValue](HP3D/StripValue.lean) proves, for any certified
list on a contiguous interval of t paying at least v,
\[
 v+2\,\mathrm{positives}(t)\le
 2\,\mathrm{value}(N,t)+2|t|+2226+212D .
\]

## The two obligations

[StripPrice](HP3D/StripPrice.lean) and
[StripReduction](HP3D/StripReduction.lean) need fixed natural
numbers D,C for each bid. For every gap list t let h be its
length, G its positive count, R the number of H runs of size
at least two including the terminal H in the calculation.
The missing proof must supply a certified list as above with
\[
 (A+200)h+J \le 100v+(B+200)G+E R+C .
\]
For steep use \((A,B,E)=(744,138,145)\) and \(J=0\).
For plain use \((720,75,112)\) and sum the six-line maximum
in [RUN_STACKS](../RUN_STACKS.md) over H runs, evaluating it
on the run length minus one. The formula for the total income
of the bid on this histogram is exactly
\((Ah-BG-ER+J)/200\). The fixed errors disappear on division
by the sample length. The conditional theorem
`Kind.comparison` gives all 25 run offers and the low-match
price from these two coverage proofs.

## Interlevel bridges and skipped H sites

[StripSpan](HP3D/StripSpan.lean) stores a wire between two
interior positions, bracketed by one edge on each side.
For n steps between those positions the completed wire
takes \(n+2\) steps. For original gaps \([0,n]\) it places
the restored middle H at the first interior position.
For \([n,0]\) it places that H at the last.

[StripBend](HP3D/StripBend.lean) and
[StripSlot](HP3D/StripSlot.lean) reserve the outward horizontal
segments at the two levels, continuing in negative y only at
the end abscissa −64 on the left or 64 on the right. At equal
abscissae use the direct edge for one step and the common
outward neighbor for two. For at least three, advance both
ends one unit horizontally and recurse on the remaining path.
At the end abscissa use a vertical pair of parallel rays in
negative y and the FCC diagonal for the required parity. The
induction is on the remaining horizontal distance, so the
turn bound is independent of the lengths of P runs.

[StripWiden](HP3D/StripWiden.lean) handles the other two
cases at the right end. In local heights 0 and 1, a decrease
from x=3 to x=2 can use a direct edge. For longer paths use
\((3,0,1)\) just before the upper endpoint. For an increase
from x=2 to x=3 require two or more steps and use \((3,0,0)\)
just after the lower endpoint. For three steps its last
interior site is \((4,0,0)\), changing to \((4,0,1)\) from
four steps on. [StripJoin](HP3D/StripJoin.lean) proves the
complete position table of [BRIDGE_CREDIT](../BRIDGE_CREDIT.md),
with at most 134 straight segments.

[StripBonds](HP3D/StripBonds.lean) and
[StripPaid](HP3D/StripPaid.lean) account for a bridge given
any nonempty list w of original gaps. Take each covalent
H–H bond oriented in sequence order. The path is injective
so these bonds are distinct and have no reversed copies.
On a path of at least two steps each such bond has at least
one internal endpoint. Count both orientations while reserving
all edges between retained endpoints. This pays
\(|w|-\mathrm{positives}(w)\) from the internal sites and
their links to the retained endpoints. A direct step needs
no internal payment. For a restored H next to a retained
endpoint we can instead charge every link from its certified
position to a specified set of retained donors. The application
must supply these donors and use disjoint sites. The same
accounting lemmas apply to the interiors of the individual rows.

## From local checks to all intervals

[StripBay](HP3D/StripBay.lean) reserves the two end slots of
a section. They are on different levels, or at opposite ends
of a single level. The bridge between two sections therefore
meets each at exactly its designated endpoint, while the two
outer slots remain clear.

For a section with extra set A, the ordinary paid H set consists
of A and the near half of the bar. Restored H sites C contribute
a further u contacts justified by
\[
 2u\le\mathrm{vol}(C)+2\,\mathrm{links}(C,A\cup W).
\]
The sites in C belong to the actual walk and avoid its designated
endpoints and ordinary H set. When a join is made, both padded
walls fit into the larger padded wall. The bridge can ask for
donors among both extra sets and the four levels of bar around
the join. These also fit. [StripSection](HP3D/StripSection.lean)
adds the three payments and includes the crossing links from
one extra set to the other. The proof that the restored sets
stay disjoint uses the physical walks, including their endpoints.

[StripSettle](HP3D/StripSettle.lean) turns all restored sites
into additional extras at a cut. They are on the correct side
and levels, and every site in the near bar was already retained.
Expanding volume and links of \(A\cup C\) gives an increase of
at least \(2u\) in M. The virtual bars are still present at this
point. Their end cost is paid only once in the calculation for
the two sides above. [StripToll](HP3D/StripToll.lean) shows how
the ordinary and restored-site bridge bounds supply the joint
payment.

[StripMove](HP3D/StripMove.lean) stores the internal gap word
and the final bridge separately. For every starting level the
move delivers a section with a given payment. It also declares
a payment for the transition to the next move. A neighboring
pair must justify this amount from its extra sets and bridge.
Grouping neighbors as one move preserves both external tests
since the relevant extra sets only grow.

[StripChain](HP3D/StripChain.lean) inducts on the list of pairs.
The total loses at most the outgoing payment of the final pair.
The cost is bounded by charging each pair its own segments plus
134. Both claims hold on every contiguous sublist because the
tests involve only single pairs and consecutive pairs.
[StripBook](HP3D/StripBook.lean) proves `Move.Valid.supply`,
and `Move.Valid.bound` gives the corresponding finite optimizer
bound. We still need actual catalogue entries and a proof that
their allowed transitions can reach the two demands.

## Arbitrarily long detours inside rows

[StripTravel](HP3D/StripTravel.lean) uses a pair of positions
\(a,b\) with simple paths for every positive length in a set
\(S\). For a fresh site \(x\) adjacent to both, extend to
\(x,b\). Use the direct edge at length one and prepend \(x,a\)
at all larger lengths. At a corner one can instead remove two
sites \(x,y\) together if \(x,y,a\) and the shortcut \(x,a\)
are available. For lengths one and two use the single-site
argument. For larger lengths prepend both sites. Reversing
a path permits either leg to move. Each operation increases
the segment budget by at most two.

[StripPixels](HP3D/StripPixels.lean) encodes the footprint
inside the strip by
\[
   x+16+33\min(12,-y)+429z .
\]
Here \(-16\le x\le16,\ y\le0,\ z\ge0\). A bit at depth twelve
reserves the whole remaining negative y ray. Thus disjoint
masks imply disjoint regions even arbitrarily far out.
[StripRays](HP3D/StripRays.lean) checks two parallel rays
with a diagonal rung. Testing offsets 0 through 12 covers every
offset by saturation. These rays provide the base case with
three segments. [StripScript](HP3D/StripScript.lean) removes
the sites used in each instruction before checking the rest.
Freshness follows by deleting exactly the bits tested present.
Each accepted script has at most 60 instructions, hence costs
at most 123 segments between the two interior entrances.

Run `python3 Lean/tools/strip_lanes.py` from HP3D to generate
[StripLanes](HP3D/StripLanes.lean). It includes both phases
of the 113 ordinary shapes with switches and all 610 additional
arches, plus the 44 crossing paths. In the generated list of
467 distinct routes, 331 have bends or finite approaches.
There are 5,789 extension instructions, 102 with a corner.
Lean checks groups of twelve to bound peak memory. The generator
uses a smaller bend box than PORTS. Its search and catalogue
coverage are outside the trust base. Later certificates have to
show that each route actually used is in this checked list and
fits its own row.

## From long routes to rows

[StripArc](HP3D/StripArc.lean) tests an arc between two retained
H sites. It may permit a direct step, one specified internal
site, or every number of internal sites greater than one.
For the last option it looks up a proved long route by index,
checks the two entrances and reserves its entire mask.
Both endpoints must avoid the interior. The two alternatives
are allowed to use some of the same sites because only one
will actually be used. [StripArcs](HP3D/StripArcs.lean) checks
1,340 arcs generated by `python3 Lean/tools/strip_arcs.py`.

[StripCharge](HP3D/StripCharge.lean) takes the original gap
list for the arc and asks for the option matching its total
step count. Even if several residues were omitted we can
claim all internal covalent bonds by the preceding restoration
argument. For a single omitted H next to an endpoint we can
alternatively claim all its links to retained donors. The two
ends themselves still contribute as retained H sites. No arc
costs more than 125 segments.

[StripMarks](HP3D/StripMarks.lean) and
[StripTrack](HP3D/StripTrack.lean) accumulate two bit masks.
One stores the retained sites and the other all occupied
positions, including reservations for all supported alternatives.
Start with a singleton at the right end. Prepend an arc if its
end matches the current start and its remaining reservation is
disjoint from the suffix. By induction the resulting path is
simple, its retained H set is the first mask and its payment is
at least the sum on the arcs, provided the shared donor set
includes the retained sites. The donor set itself will have
to be justified at the section level.

## Testing a section at height zero

[StripGuard](HP3D/StripGuard.lean) bounds the mask by the first
bit of the next level. Within the screen a bridge slot meets a
row only at depth zero, since the infinite part of the bridge
is at x = −64 or 64. Test the bit interval strictly to the
left of the endpoint at 0 or strictly to the right of a positive
endpoint. When this interval is empty at both ends the entire
reservation fits the required bay.

[StripPins](HP3D/StripPins.lean) identifies the three mandatory
H bits at each level with the bar on the near side. A disjoint
mask E in the same levels thus supplies legitimate extras.
The union of E with the padded bar contains the ordinary
retained sites. [StripPanel](HP3D/StripPanel.lean) checks that
these retained sites are exactly the held mask, along with
the endpoints, slot and disjointness checks. For any assignment
of original gaps supported by the arcs this gives the advertised
section price plus twice the sum of internal credits.

[StripShift](HP3D/StripShift.lean) translates the result to any
starting level. Translation preserves adjacency, simplicity and
the number of segments. The required near bar is covered by
the translated near bar and the translated donors fit into
the new donors. The tests therefore need only the one height.

## Declared patterns and branch coverage

[StripIndex](HP3D/StripIndex.lean) reads eleven bits per arc.
The lookup always returns a member of the checked list, including
for an out-of-range index. A bad index thus cannot invent an arc.
The full row test still has to succeed with the returned arc.

[StripDonor](HP3D/StripDonor.lean) verifies each extra contact
bound using a list of distinct adjacent H sites in the shared
donor set. A donor is either an extra or on the padded bar.
Indexing the donor sites one level higher accommodates the virtual
level below zero. [StripRates](HP3D/StripRates.lean) combines
the lists into a bit mask of thresholds without counting any
one list twice. For each restored position bit r in its four-bit
field asserts at least r+1 adjacent donors.

[StripTerms](HP3D/StripTerms.lean) uses one twelve-bit digit per
arc. The three low bits permit a direct step, a path with one
internal site and a path with more than one. The remaining
three fields of three bits give lower bounds on links for
restoring an H at the single site, at the first site of a long
route and at the last. A zero field allows no additional claim
but the ordinary bond restoration still applies.

[StripSwitch](HP3D/StripSwitch.lean) proves that when the two
positive lengths are allowed and a direct step is forbidden,
we may split the digit into two variants, keeping just the
relevant length bit. This leaves all payment fields intact.
Induction on positions shows that every request on the original
gaps is covered by some variant with the very same payment.
[StripCatalog](HP3D/StripCatalog.lean) accepts a single route
that covers all lengths, or checks one route for every variant
with matching list lengths. Its theorem `Batch.grants` delivers
the section at any height and for any request permitted by
the advertised digits.

## The generated catalogue

Run `python3 Lean/tools/strip_rows.py` from HP3D. The 29 data
modules import one another in sequence to bound concurrent
builds. Each kernel check covers at most 72 paths. Large sets
of paths for the same shape are split into smaller lists and
then recombined by the exact rule for Boolean conjunction over
a concatenation.

[StripLibrary](HP3D/StripLibrary.lean) concatenates the checked
batches in lookup order. Entries 0 through 722 are phase zero,
723 through 1445 are phase one and 1446 through 1489 correspond
to the 44 supplied crossing records. The first 113 shapes per
phase include the typed switches, the other 610 are arches.
There are 30,354 patterns across the two orientations and the
crossings. They require 52,442 physical row witnesses because
some positive bits split into single and longer gaps. The
926 restored positions with positive additional claims come
with explicit neighboring H witnesses. `Library.placed`
allows any advertised pattern of any batch at every height.
The subsequent combinatorial proof must use a pattern that
is actually in this catalogue.

## Counting by shifts of masks

[StripBitCount](HP3D/StripBitCount.lean) bounds the number
of set bits from below by clearing a bit at a time. Replacing
m by m AND (m − 1) for m positive gives a subset of its bits,
and the smaller integer cannot contain every original bit.
Thus even a bounded loop that stops early gives a lower bound.

[StripStencil](HP3D/StripStencil.lean) checks a fixed mask
excluding wraparound positions. From the remaining positions
the six positive differences in the index are 1, 33, 34, 428,
429 and 462. These represent the oblique coordinate steps
(1,0,0), (0,−1,0), (1,−1,0), (−1,0,1), (0,0,1), (0,−1,1).
Intersect the lower-index mask with the upper-index mask
shifted right by each difference. [StripHits](HP3D/StripHits.lean)
proves that every hit gives a bond and their indices and
differences distinguish all the bonds. The opposite orientation
has the opposite strict ordering, so both may be added for
links between two sets. For links of one set to itself we
can count each increasing pair twice.

[StripOffsets](HP3D/StripOffsets.lean) translates the extra
sites by (0,−1,1) to accommodate both halves of the padded
bar in mask coordinates. [StripMeter](HP3D/StripMeter.lean)
gives the panel payment in unordered units, eleven per level
plus increasing pairs of extras and all the certified links
to the padded bar. The join gets increasing pairs from the
lower panel to the translated upper panel. [StripIssue](HP3D/StripIssue.lean)
converts the resulting bounds to the ordered units of a move.

[StripPool](HP3D/StripPool.lean) uses the two extras and only
the four levels of bar at the interface. [StripClaim](HP3D/StripClaim.lean)
prices a single restored H at the actual first or last interior
site. [StripRewards](HP3D/StripRewards.lean) proves the binary
rule. For 00 use the single site. For 01 the first site is
independent of the positive length. For 10 take the smaller
of the payments when there are two and three interior sites.
Every longer bridge has the same last site as the latter.
The case 11 needs no restored-site payment.

[StripFlags](HP3D/StripFlags.lean), [StripBid](HP3D/StripBid.lean)
and [StripFlagJoin](HP3D/StripFlagJoin.lean) lift offers on
binary gap flags back to every matching original gap list.
A single zero flag needs a direct step. Every other nonempty
part can use the two positive-length options. A nonsingleton
part recovers at least its number of zero flags as covalent
bonds. For a two-flag part we may take the maximum of this
and the appropriate restored-H payment. A bridge may widen
when its flags are anything except a lone zero, and is always
nonempty.

For a separate regression check run
`python3 Lean/tools/check_strip_rows.py`. It regenerates the
catalogue and compares with the original algorithms' tables.
The checks matched 36,250 ordinary and arch masks across the
two orientations, 95,316 internal payment triples, all 44
crossings with their shortcuts, 1,045,458 transition payments
and 61,250 bridge bonus triples. These comparisons help detect
transcription errors. The kernel proof uses the geometric
bounds directly and does not rely on the regression check.

[StripLookup](HP3D/StripLookup.lean) proves the table has
1,490 original entries and 94 dense entries. Every entry has a nonempty menu with between
two and 47 internal arcs, the required slot endpoints and at
most three levels. Lookup reduces the supplied index modulo
1,584. Theorems `Library.realize` and `Library.passage`
state the resulting guarantees for any binary quote and any
allowed transition between indexed panels.

## From a binary list to a fold

[StripCall](HP3D/StripCall.lean) instantiates each request on
the actual chain, preserving every gap. The request identifies
its internal flags, its nonempty outgoing bridge and two payments.
The first payment is earned inside the row. The second is
verified against the following row. At the last row it can be
discarded using the bound on a single pair.

[StripDuo](HP3D/StripDuo.lean) pairs consecutive requests, starting
at zero and returning to zero. Every panel has at most 47 arcs.
The cost including both bridges is bounded by
2 × (47 × 125 + 134) = 12,018 segments per pair.
[StripList](HP3D/StripList.lean) proves that any valid list
of pairs on a consecutive binary substring supplies actual
tickets on the same substring of original gaps, with identical
total payment. The induction keeps the first join valid for any
preceding pair. Thus the earlier two-face result applies.

[StripBinary](HP3D/StripBinary.lean) reduces the two strip
claims to the following integer test. Start the run length at
one. A zero flag increases it, and a one ends the run and
resets the length to one. End the last run even for empty input.

| Test | Zero | One | End of run of length m |
|---|---:|---:|---|
| STEEP | 944 | 606 | −145 if m ≥ 2, otherwise 0 |
| PLAIN | 920 | 645 | stripGain(m) minus 112 if m ≥ 2, otherwise 0 |

The charges follow by induction including both ends of a
linear string. For each test we need constants D ≥ 12,018 and
C such that every binary word admits a valid list on a substring,
with pair payments at most D and total charge at most 100 times
the total ordered payment plus C. The statement
`Library.comparison` then supplies the run layouts and the extra
estimate replacing bid 32. Proving the two binary tests and
completing the other bounds and circulation comparison are
separate remaining tasks.

## Certificates at successive cuts

[StripTrain](HP3D/StripTrain.lean) lets the binary calculation
work with single requests. The facing condition and the rule
for a legal bridge force the two orientations to alternate.
Drop an initial returning request if present, pair from then
on, and discard an unpaired final request if needed. If each
request earns at most M unordered units, the paired list loses
at most 4M ordered units and satisfies the uniform bound
D = 12,018 + 4M. The proof tracks the exact contiguous substring.

[StripRelay](HP3D/StripRelay.lean) uses signed credits, in units
of 1/200 of an unordered contact. A credit relation permits
a set of pairs (first catalogue index, credit). A plan on a
word is a valid chain on a prefix with the indicated first
index and with 200 times its payment plus its credit at least
the stated demand. The empty chain can use any permitted pair.

A relay from A to B on u at cost z sends any plan on t at
demand v with credit B to a plan on ut at demand z+v with
credit A. It suffices to do the following for each permitted
pair (j,r) in B. Choose a nonempty chain reading u, entered
at some permitted pair (i,s) in A, with last request able to
join any request of index j. Its payment w must satisfy
200w+s ≥ z+r. This choice may depend on j. In particular,
several different prefixes can fund the same cut. The proof
also covers an empty suffix plan. Relays compose and can
give up surplus.

[StripRenew](HP3D/StripRenew.lean) proves the induction for
any collection of claims (f,A,z). Terminal claims supply a
plan for z−C. Otherwise write f=ut with u nonempty, give a
claim (t,B,v), and prove the relay on u at cost z−v.
Induction on length gives a plan for z−C on every claim.
For each f an initial claim with credit bounded above by B
and demand at least F(f)−B gives the ordered bound with
additive error 400M+2B+C. No number of cuts enters this error.

[StripBill](HP3D/StripBill.lean) rewrites both tests with
charges evaluated from the right. Let L(t) be one plus the
number of leading zeros in t, and let G be zero for STEEP or
stripGain for PLAIN. A zero before t costs its basic charge
plus G(L(t)+1)−G(L(t)). A one gets the discount exactly when
t starts with zero. The original target equals this bill
minus one further discount if the word begins with zero.
In particular the two coverage formulations are equivalent.
The cost of a prefix plus the bill of the remaining suffix
equals the full bill, including when a long run crosses the
cut. These are general reductions. Constructing the particular
relays covering all strings remains necessary.

## Dense layers for the long-run correction

The 1,490 original entries cover ordinary, arch and crossing
rows. The long-run insertion in [RUN_STACKS](../RUN_STACKS.md)
uses a further 47 shapes in two orientations. They have
indices 1490+j and 1537+j with 0 ≤ j < 47. This changes the
uniform bounds above compared with the ordinary library alone.

[StripSolid](HP3D/StripSolid.lean) checks a direct HH path
given its ordered sites. The final site is the known slot
endpoint. Every arc is tested for adjacency, its contribution
to the disjoint masks and the endpoint and slot conditions.
The only digit offered is 1, the direct step. [StripStacks](HP3D/StripStacks.lean)
checks all 94 entries in the kernel. [StripDense](HP3D/StripDense.lean)
proves both orientations have the same extra mask and size,
the claimed opposite endpoints, equal meter and join payments,
and an available quote on exactly the all-zero interior.

The counter now keeps up to 48 hits per direction. With the
previous limit of 32 it could omit some of the 45 vertical
contacts between the extras in two copies of shape 42. The
same bit-count proof works at either limit. The kernel checks
that shape 42 consumes 48 flags with a single exit, has meter
133 and pays 120 between copies. Its extra payment after
subtracting 48 is thus 85 at the bottom and 205 after itself.

Regenerate with `python3 Lean/tools/strip_stacks.py`. The
existing `python3 Lean/tools/check_strip_rows.py` checks
both catalogues and 280,684 additional transition cases.
The command `python3 -c 'import run_stacks_checks as r; r.prices(r.geometry())'`
independently counts contacts in cubic coordinates and checks
the original numerical construction.

## The unbounded numerical estimate on zero runs

[StripRecipes](HP3D/StripRecipes.lean) lists 116 explicit stacks.
Run `python3 Lean/tools/strip_recipes.py` to regenerate them.
Only upper endpoints and row indices enter Lean. Let n be the
sum of the sizes, and w the sum of the meters and all links
between successive rows, without any links to outside rows.
[StripStackPrice](HP3D/StripStackPrice.lean) verifies on each
interval [a,b] that the list is nonempty, has even length, and

    n + 29 ≤ a
    920 n + 720 + stripGain(b+1) ≤ 200 w.

With v = w−n the second inequality is exactly
200v ≥ 720(n+1) + stripGain(b+1). Size is tested at the low
end, and the monotone correction at the high end. The closed
intervals cover 144 to 664. Whenever b ≥ 569 the list must
also contain row 42.

[StripStackTail](HP3D/StripStackTail.lean) adds two copies of
42 immediately next to an existing copy. The old external
and neighboring interfaces do not change. Size rises by 96
and w by 506, giving room for 101,200−88,320 = 12,880
in additional correction. All six lines of the maximum defining
stripGain rise by at most 134 × 96 = 12,864. Thus for every
z > 664 we can use z−96 ≥ 569 and keep the mandatory copy.
The kernel theorem `Dense.all_sizes` gives the exact numerical
stack inequality for every z ≥ 144. This step does not yet
splice the stack into a chain.

## Preserving contacts at a replaced join

For every pair A,B in the original catalogue and any two
dense layers S,T in either orientation, Lean proves

    across(A,B) ≤ across(A,S) + across(T,B).

In particular the first and last inserted layers need no
coordination. This covers all original entries including
the crossings. No claim about replacing a dense-to-dense
join is required here.

Here is a short certificate avoiding a product of four lists.
Let U be a mask containing the extras of every original entry.
For each increasing direction d let R(d) be a fixed mask in
the coordinates of the destination. Consider a contact from
bit i of A to bit j = i+d−429·levels(A) of B. If j is marked
in R(d), charge the contact to j in B. Otherwise charge it to
i in A, testing against U XOR R(d) at j. In a fixed direction
both endpoints determine the contact. Thus neither charge
counts the same endpoint twice within one direction. Summing
the first account over all directions gives receive(B), and
the second gives send(A).

[StripBitExact](HP3D/StripBitExact.lean) proves that clearing
the lowest bit drops at most one bit. Together with the earlier
strict decrease this proves exact counting up to the fuel
limit and monotonicity. [StripSplitContacts](HP3D/StripSplitContacts.lean)
proves the assignment bound even with capped counts. A
saturated account already covers that direction's entire
capped count. If neither saturates, cardinalities suffice.

[StripSplitMasks](HP3D/StripSplitMasks.lean) contains U and
the three nonempty destination masks. They were found by
assigning one variable to each of the 110 possible interlevel
links, bounded between zero and one. Constrain the load on
each original mask by the worst available dense join on its
side. An integral solution supplies the bit masks. Only the
verified inequalities matter. Lean checks that U contains
every original mask, that send and receive fit against dense
shapes 2 and 6, and that every dense shape contains at least
one of these two masks. [StripInterfaces](HP3D/StripInterfaces.lean)
then gives the assertion by monotonicity.

An independent replay in cubic coordinates is available as
`python3 Lean/tools/check_strip_interfaces.py`. It tests
460² distinct old mask pairs, minimizing over both inserted
ends separately.

## Inserting stacks in an actual bridge

[StripSegment](HP3D/StripSegment.lean) composes chains specified
by their first index and the index of an external successor.
Every meter is at most 897 and every cross payment at most 288.
[StripThread](HP3D/StripThread.lean) builds a stack by alternating
the orientations, charging the exact meter and the link to the
next dense layer. It accepts a continuation for the final layer.
With an even number of layers this final layer exits on the
same side as the original predecessor.

[StripGate](HP3D/StripGate.lean) starts with an original bridge
whose payment uses at most the old link plus the plain bridge
payment. This hypothesis matters. It does not rely on retaining
an optional bonus for a pair of flags. Split the bridge
f 0 g at the chosen zero. The first new bridge reads f 00.
It may widen since it has at least two flags. The last dense
layer uses 0 g, with no width increase required. Their plain
payments sum to at least the old one plus one. This holds
even if either f or g is empty.

Give the first new bridge its actual link to the inserted
stack. Give the last layer the receive account of the old
successor. Together they pay the old link. The last layer can
transfer that same account to the end of another stack if its
bridge is split again. This is the induction in
[StripInflate](HP3D/StripInflate.lean). With original payment
bounded by M and bridge length at most Z+1, the uniform bound
after all insertions is M+Z+1,187 per request. It includes
room for the full first bridge f 00.

[StripRecover](HP3D/StripRecover.lean) applies the numerical
result to any run of z ≥ 144 zeros. It finds a deletion length
n and a payment v with n+28 ≤ z and
920n + stripGain(z+1) ≤ 200v. Any surviving zero on a bridge
can receive the n zeros and the chain earns v additional
unordered units. This is the local insertion theorem. One
must still select a bridge in each shortened run and assemble
the chain for the full word.

## Simultaneous restoration and the base PLAIN claim

[StripMarked](HP3D/StripMarked.lean) aligns an eligibility bit
with each shortened flag. A marked expansion can place an
even stack at an eligible zero or leave the flag untouched.
It splits at any boundary in the shortened word, splitting
the expanded word and the payment exactly. If no position
is eligible then the expansion is the identity. On a bridge
any marked expansion is an instance of the insertion theorem,
including several insertions on the same bridge.

[StripSpacing](HP3D/StripSpacing.lean) requires at most 27
consecutive ineligible flags in every suffix. Call an expansion
flexible if it exists for every such eligibility pattern. A
shortened run with at least 28 remaining zeros can expand at
a single eligible position. The selected position can depend
on the chain. Flexibility is preserved under concatenation.

[StripShorten](HP3D/StripShorten.lean) proves this precise
comparison. Write B for the base PLAIN bill with zero charge
920, one charge 645, and discount 112 on a one followed by a
zero. For every original word w there are f and v such that

    correctedBill(w) ≤ B(f) + 200v

and f can expand flexibly to w with added payment v.
For a zero run of length z ≥ 144, use the numerical stack and
leave at least 28 zeros. The inequality for the run includes
its whole correction. Every positive-length zero run stays
nonempty, so the preceding one keeps exactly its discount.
Short runs are unchanged. This also treats runs touching
either end of the input.

[StripStock](HP3D/StripStock.lean) marks exactly the bridges
of an original chain as eligible. Each is nonempty and every
interior has length at most 27. The eligibility condition
therefore holds, and all restorations give a valid chain on
the full word with at least the original payment plus v.

[StripPlainReduction](HP3D/StripPlainReduction.lean) proves
`Dense.BasicCoverage.coverage`. The remaining base claim is
that for every f of length at least 28 there is a complete
chain of original rows with payment u satisfying B(f) ≤ 200u+C.
The chain specifies a successor index at its final cut. Each
interior has at most 27 flags, each bridge length at most Z+1,
and each request pays at most M, for uniform M,Z,C. Each join
must be legal and use only the cross payment and plain bridge
price. If f has fewer than 28 flags then the all-ineligible
pattern is allowed. It forces v=0 and gives the absolute
bound 27 × 920 = 24,840. Thus the shorter inputs do not
require any base certificate. The general pairing result
handles both outer orientations.

## A common test for the base prices

[StripBare](HP3D/StripBare.lean) checks entries 0 and 723.
Either bare row can take any two internal flags and use the
entire remaining nonempty suffix as its bridge. The row pays
eleven with bridge payment set to zero. The designated next
index is the opposite bare row.

[StripBalance](HP3D/StripBalance.lean) and
[StripBalancePay](HP3D/StripBalancePay.lean) give a second
form of the signed cut induction for complete chains in the
original catalogue. For each claim (f,A,z) with at least three
flags, certify one of these alternatives.

* With at most Z+3 flags remaining, admit a bare row with
  credit r such that z ≤ 2,200+r+C.
* Split f=ut with u nonempty and at least three flags in t.
  Select a claim (t,B,v). For every permitted pair (j,r) of B,
  provide a chain of the original rows reading u with first
  index i, next index j, payment w and initial credit s in A
  such that z−v+r ≤ 200w+s.

The second condition is `Train.Fund`. The chain has the same
bounds as in `Dense.BasicCoverage`. The theorem
`Train.Balanced.complete` gives a chain reading the exact word.
`Train.Balanced.plain` incorporates the run correction.
`Train.Balanced.pays` also handles arbitrary bills, including
STEEP, by using a uniform bound on all words of length below
three. A concrete family of claims and its certificate are
still required.

## From eleven binary estimates to the target theorem

[StripWindow](HP3D/StripWindow.lean) counts tests of five successive
positive-gap flags with zero padding on the right. Every test starting
at least five positions before the cut sees its true context. The
error in a count on a block of length \(m\) is at most four, so the
normalized error tends to zero. [StripEvents](HP3D/StripEvents.lean)
identifies the eight tests 1, 01, 111, 1111, 11011, 11110, 101 and
1001 with \(G,R,T,W,Z,K,Y,D\), respectively. A shorter test ignores
the remaining symbols of its window. Shift invariance identifies the
counts with the corresponding events in the full history graph.

The table in [StripNine](HP3D/StripNine.lean) has one row for each of
3, 5, 6, 7, 19, 20, 35, 36 and 37. For a word of length \(m\) with
\(g\) positive flags, write \(H\) for the base times \(m\) plus the
integer combination of the eight counts. The row has denominator \(d\).
[StripInvoice](HP3D/StripInvoice.lean) asks for
\[
               200(m-g)+\lceil 200H/d\rceil\le100v+K.
\]
Here \(v\) is the paid value of a covered substring, and \(K\) is a
uniform error. There is one rounding for the entire string. Substituting
the physical bound for \(v\) leaves \(H/d\) at most the block value
plus a constant. Normalizing and taking limits proves exactly the
corresponding offer. Expansions of \(a,b,c\) and all nine identities
are checked in Lean.

[StripGoal](HP3D/StripGoal.lean) packages the remaining work.
The theorem `Detour.Library.via_prefixes` needs the two base prefix
certificates, the nine integer inequalities above, and two compact
circulation tests. The tests are comparison on all 37 indices and
the regional test without index 32. The index set equality is checked
in the kernel. The theorem is conditional. Its hypotheses contain
the outstanding numerical work.

## One six-class test for both 36 and 37

Scale the numerators of 36 and 37 by 32 and 5 to denominator 480.
Subtract \(1280m+480g\) from both. The remaining charges are
\(a(m-g)-bR+(b-a)Y+(b-2a)D\), with
\((a,b)=(288,1184),(275,1080)\). Here the letters stand for actual
window counts. [StripSixCharge](HP3D/StripSixCharge.lean) charges each
completed zero run of length \(z\) the larger of zero,
\(288z-1184\) and \(275z-1080\). The last unfinished run costs
\(288z\). Cutting through a run therefore never decreases the sum of
the two bills, since the completed price increases by at most 288
per extra zero. [StripSixCost](HP3D/StripSixCost.lean) proves the
inequality for both numerators, allowing the refunds on patterns
101 and 1001 exactly. No changes to the binary word are needed.

[StripSixClasses](HP3D/StripSixClasses.lean) keeps one account per
phase and starting offset 0, 1, 2 in a three-flag overlap. The credit
of a path is 480 times its physical row payments minus 1760 times
the length of its input, including any discarded tail. A stop at a
prefix must transfer all six accounts by a permutation, for every
possible overlap, earning at least six times the prefix bill in sum.
Induct backwards starting with empty paths when fewer than 40 flags
remain. Subadditivity of the bill and invariance of the sum under
permutation pay for the whole word, up to a constant. One path
reaches the mean and its offset costs at most two positions. Because
the physical strip theorem allows a paid substring, there is no
startup cost for reaching different phases. The implication from
the finite tree condition to both affine bills is verified. Checking
the proposed stops is a separate step.

## Kernel replay of the SIX tree

[StripSixProof](HP3D/StripSixProof.lean) proves `Six.paid` unconditionally
for offers 36 and 37. It imports a [dictionary](HP3D/StripSixData.lean)
of 380 instructions. Each 46-bit instruction gives an original row
index, its interior length, a permitted mask, the starting coordinate,
the promised payment and either a fixed successor row or an arbitrary
successor with a given entrance. [StripSixMasks](HP3D/StripSixMasks.lean)
tests every submask against actual typed paths. The last exit has one
arbitrary flag. [StripSixStep](HP3D/StripSixStep.lean) checks its
legality, cross contacts, the uniform cap 100, and the claimed gain
under composition. [StripSixBook](HP3D/StripSixBook.lean) verifies
instruction sequences, checking each index and matching the required
remaining length and entrance.

For a stop on \(v\), put 111 before \(v\). Every real overlap is a
submask of this string. From each input class, read the indicated
path after dropping its initial offset. The path must leave exactly
three flags less the output offset. [StripSixRoute](HP3D/StripSixRoute.lean)
proves that any certified continuation can then be used, with the
three flags of overlap advanced by exactly \(|v|\). The exit permutation
is checked by injectivity. The sum of the six gains must cover six
times the common bill. [StripSixTree](HP3D/StripSixTree.lean) permits
either such a nonempty stop or checking both children while the depth
is below 40. All 827 leaves pass at depth at most 36, including the
single one leaf. There are 16,418 row uses of 51 oriented rows.

To regenerate the proposed data, run `PYTHONPATH=. python3 Lean/tools/strip_six.py`
from HP3D with NumPy. For a separate check, run
`PYTHONPATH=. python3 Lean/tools/check_strip_six.py`. It parses the
emitted files, recomputes the payments by the predecessor convention
of the original SIX calculation, checks the phase, offset, all permitted
submasks, permutation and total price, and counts 13 tight leaves. A
first export had reversed the two arguments of the inter-row contact
function. The kernel rejected the table and all 380 corrected entries
passed. Neither Python computation is trusted in Lean.

[StripSeven](HP3D/StripSeven.lean) removes 36 and 37 from the open
list. The remaining strip hypotheses are STEEP, base PLAIN and
offers 3, 5, 6, 7, 19, 20, 35.

## L225. A common finite proof format for the eight remaining tests

[StripProlong](HP3D/StripProlong.lean) appends a flag to a nonempty
chain by extending its last exit. This preserves its paid amount.
The longer exit has length at least two, so the single-flag legality
restriction disappears. The bound on the exit uses the total number
of consumed flags, which will be bounded at each restart.

In [StripFrontier](HP3D/StripFrontier.lean) and
[StripRequests](HP3D/StripRequests.lean), a request \((w,i,r)\) after
observing \(u\) means that \(u=vw\) and a chain reading \(v\) with
next row \(i\) has earned at least \(r\) more than the charges so far.
Credit at its starting row counts toward this sum. An empty chain uses
only its starting credit. A table of requests makes a simultaneous
claim of existence, so different requests can have different witnesses.

On observing \(x\) with charge \(c\), the old request can fund the
new request with suffix \(wx\) and credit at most \(r-c\). It can
also discharge \(wx\) using a certified chain of payment \(b\), giving
the next row credit at most \(r+200b-c\) and empty suffix. With empty
suffix and nonempty past it may instead extend the preceding exit and
retain credit \(r-c\). Each requested output must have such a source.
This proves the transfer even if only a subset of possible requests
is retained and the same continuation is reused at different nodes.

[StripShared](HP3D/StripShared.lean) reads a window of four flags.
Advance one position by adjoining either possible fifth flag, charging
the first flag and transferring the requests for that branch. A stop
requires a nonempty past and must fund every credit in one start table
for the new window. Induction on the proof tree gives a nonempty funded
cut leaving at least four flags. The charges telescope to the exact
difference of the two bills.

[StripRestart](HP3D/StripRestart.lean) takes depth at most \(K\), exit
parameter \(Z\ge K\) and row payment bound at least 11. For words of
length at least \(K+4\) the tree always has enough flags. On shorter
words of length at least three, a bare row suffices. Its credit has a
uniform lower bound, and the bills on this finite set have a uniform
upper bound. The initial table has a uniform upper bound on its credits.
These two constants affect only the ends of the entire word.

[StripLocal](HP3D/StripLocal.lean) proves that a five-flag window gives
the exact increment for both basic bills and every invoice of
denominator 200. For an invoice the increment is the base, plus 200
on zero, plus each signed coefficient whose pattern occurs at this
position. Division in the full invoice cancels exactly. In particular
the proof permits negative increments.
[Train.eight](HP3D/StripEight.lean) reduces the complete theorem to
certifying these finite rules for STEEP, base PLAIN and offers
3, 5, 6, 7, 19, 20. It does not yet supply the eight tables.

Build with `LEAN_NUM_THREADS=2 lake build HP3D.StripEight` in Lean.

## L226. Repeatable cuts on sparse and uniform inputs

For a preceding physical row \(i\), [StripWallet](HP3D/StripWallet.lean)
allows a next row \(j\) only at a legal entrance. An increase in
entrance coordinate needs an exit other than a single zero. A credit
of \(200r\) is backed by at least \(r\) crossing contacts between the
two rows, taking \(r\le256\). At the next cut a different physical
successor may be used for each demand. The chain pays its own meter
and interior and bridge rewards, and reserves the claimed crossing
for the next credit. The cap keeps all row amounts uniformly bounded.
This is a one-step instance of Fund.

[StripLoop](HP3D/StripLoop.lean) checks two alternating pairs against
the physical catalogue. [StripLoopFunds](HP3D/StripLoopFunds.lean)
proves the following transfers for any row cap at least 384, with
no lower bound on the exit parameter. Each one starts and finishes
at the same credit table and so can be repeated.

| Previous row | Next two rows | Length | Meter per row | Crossing per row | Payment | Surplus over 944 per flag |
|---|---|---:|---:|---:|---:|---:|
| 804 | 72, 804 | 22 | 35 | 17 | 104 | 32 |
| 857 | 134, 857 | 40 | 57 | 41 | 196 | 1440 |

The last column is in units of 1/200. The first loop allows any
submask of 30 on its first ten positions and of 15 on the ten
positions starting at offset 11, low bit first. Both exits are
arbitrary. This gives \(2^{10}=1024\) inputs including all zeros.
Since the charge of any symbol in STEEP or base PLAIN is at most
944 independently of the rest of the word, the surplus holds with
arbitrary suffix. The second loop uses two all-zero interiors of
length 19 and also permits arbitrary exit flags. Neither statement
by itself guarantees access to its starting credit table.

Build HP3D.StripLoopFunds. Independently run
`PYTHONPATH=. python3.13 Lean/tools/check_strip_loops.py`
from HP3D. This reads the four instructions, enumerates the allowed
interiors and both subsequent bits, and counts crossing contacts
directly from the extra sites. The price check also uses the original
predecessor convention. It reproduces both minima in 4,112 checks.
A preliminary check subtracted the smallest legal entry to isolate
the crossing. That gave a false failure because the bare predecessor
can be forbidden for a widening join. Direct counting avoids that
assumption.

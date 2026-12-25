# From the chosen schedules to the clipped mixed score

[ArmScore](CubicHP/ArmScore.lean) proves a numerical bound for the actual
two mixed plans at the chosen meeting point. Write k for the minority
count, d for the meeting height and v for the sum of doubled piece
payments. After clipping there are \(8\ell\) markers on each side.
Let G be the sum of the nominal gross credits of surviving intervals on
both lists **after** the collision repairs. Then
\[
               3(k+d)+v \le 2(24\ell+G+1876).
\]
This is a theorem about marker lists. To finish the mixed part of the
199/500 proof one must still produce a polynomial-time fold with
\(24\ell+G\le\mathrm{score}+548\). The previous overall allowance was
2424, so \(1876+548=2424\) leaves the final cutoff unchanged. The
geometric argument in the paper uses much less than 548 here.

## Emitting the markers

[ArmTags](CubicHP/ArmTags.lean) distinguishes ordinary intervals with
or without direct credit, singles and doubles. A single carries its
gross contact count c. A double of size h carries \(3h\) and a bit
indicating whether two ordinary intervals were reserved. The fee is
8 for a double with this bit, 16 for other doubles and zero elsewhere.
The net credit is gross minus fee. The lower bound on the number of
secondary witnesses is \(h+4\) on a double and \(\lceil c/2\rceil\)
elsewhere. Call this lower bound the demand.

Each [small action](CubicHP/ArmOffers.lean) has enough secondary H's
for its demand. A direct marker uses one in its own entry. A branch
uses the entries from its start through the end of the consumed
interval, disjoint from the reserves. For coupled, boosted and unit
branches the last entry by itself covers the demand. For a timed
octet the union of its three entries suffices. These are counts.
The proof of the placement of the actual witnesses is separate.

Every double starts at rank two modulo four. A positive offer with
\(q\ge h+2\) must have \(h\ge8\) even with the cheaper fee. All
singles off rank two earn at most eight. On rank two the fixed menus
are bounded and a plain or tipped single of strength \(h\ge32\)
cannot be optimal. Use the old double at strength \(h-3\), with
identical reserve, omissions and outgoing phase. Its early witness
test is weaker by one primary, and it needs just \(h+1\) secondary
witnesses. Its doubled payment before omission charges is
\(6h-50>4h\). The suffix can remain unchanged. Therefore even the
strongest selected single pays at most 62.

[ArmPlan](CubicHP/ArmPlan.lean) proves by induction on a maximal
schedule that it emits exactly the promised number of markers, with
an ordinary predecessor for every active branch and two for the cheap
doubles. For p input sites, m emitted markers and payment V it gives
\[
              3p+V=3m+2\sum\mathrm{net}.
\]
An ordinary action keeps one marker. Each branch keeps its reserves and
its start, pays its direct credits and subtracts three per omitted site
in doubled units. Optimality passes to the suffix by prepending the
same first action to every competitor.

[ArmPiece](CubicHP/ArmPiece.lean) also handles the prescribed long
decision by emitting \(c-1\) ordinary markers followed by the double.
Whenever a piece pays zero its plan is straight and its last marker
has no credit. A loan removes that last marker before appending the
new plan, which counts one extra site and emits the borrowed marker
again. Neither credit nor demand is lost, and the incoming phase
decreases by one. [ArmScan](CubicHP/ArmScan.lean) proves the invariant
over the surviving suffix boundaries. Thus the equality above sums
over both readings with \(p=k+d\). Each side's total demand fits its
actual secondary count.

## Trimming each side

The [complete blocks](CubicHP/ClipBlocks.lean) are groups of four
markers. Only a protected double, \(h\ge18\), can require a dummy to
complete a block. Add a nominal ordinary marker precisely when the
list length is three modulo four and the last tag is protected. This
is sufficient since protection occurs only at rank two. Consequently
at most three discarded tail entries remain, all unprotected, each
worth at most 62. An unprotected block is worth at most
\(8+8+62+8=86\). A block of demand below 12 contains no double and
is worth at most twice its demand, hence at most 22.

Write B for the number of complete blocks. The verified capacity
bounds give \(B\ge2\ell+1\), fewer than \(\ell\) protected blocks,
and at most \(2\ell+1\) blocks of demand at least 12. Delete the first
\(B-(2\ell+1)\) light blocks. Then delete the first unprotected
survivor at or after the middle. The count of protected blocks
ensures one exists. The [selection](CubicHP/ClipSelect.lean) uses
prefix counts and their inverses. If there is no complete skipped
block between the tracks, the first block of the second track is
protected. Its branch will have to supply three primary sites for
the turn in the physical proof.

[ClipMap](CubicHP/ClipMap.lean) maps each retained rank to its original
rank, preserving its residue modulo four. Set an ordinary zero-credit
interval at each track end, at rank zero of the list, at the first
two positions of the second track and at rank three before every
broken join. This also covers deletion of leading blocks. An active
start with an unaltered predecessor still sees its original predecessor.
A two-reserve start is internal to its block and both earlier positions
remain ordinary. The selected lists satisfy the full spacing hypotheses.

For clarity these choices are conservative variants of the implementation.
The proof uses demand to prioritize blocks, deletes the earliest eligible
light blocks, inserts a dummy only to save a protected double and
silences an entire affected boundary interval. It uses displacement
only for the offers that paid the cheap fee. The mathematical guarantee
requires a solver, with no particular tie-breaking in Python.

## Opposite tracks

[Shift](CubicHP/Shift.lean) makes all decisions against the original
clipped lists. Put \(N=8\ell\) and \(m=N-2-i\) for a double at i.
The only possible opposing hits are \(m-1,m,m+1\), all off rank two.
A pair must occupy the two extremes by spacing. If both are present
and the fee is eight, move the exterior back one rank and remove just
the hit at \(m+1\). Its presence excludes the neighbors m and \(m+2\).
Otherwise remove all hits. A moved double still has its two ordinary
predecessors. If two opposing doubles could meet after the shifts,
their original ranks would have to sum to N by congruence. The hit
needed for either move would then be adjacent to the other double.

Lean proves that effective starts on the same track are separated
by at least two. Across lists, if either surviving start is a double,
their effective indices sum to a number outside
\([N-3,N-1]\). The contact [charge](CubicHP/ShiftCost.lean) sums
over ordered pairs of ranks. Each erased single is covered at least
once, and each double is charged at most its fee. Thus the surviving
gross total is at least the pre-repair net total.

## Total cost

[ClipCost](CubicHP/ClipCost.lean) bounds broken joins by the number
of removed blocks. Indeed the original index of the jth survivor
is at least j plus the number of previous broken joins. Each silenced
position costs at most eight. With \(u=B-(2\ell+1)\) the per-side
cost is at most
\[
       22u+86+3\cdot62+8(u+1+5)=30u+320 .
\]
The sum of the two u values is at most 34 even with dummies. Thus
at most 1660 net credits are lost. The original marker count exceeds
\(16\ell\) by at most 144, costing at most another 216. This proves
the displayed inequality.

## Regression

Run `python3 -B check_shift.py` after building. The Lean repair
functions matched `every.resolve` on 1,054 pairs of separated lists
including 33 displacements and 1,003 removals. In these tests the
cheap bit is set exactly when the two predecessors are ordinary,
so both implementations have the same displacement options. The
proof covers arbitrary lengths and also allows a more expensive
double to keep its original position even with both predecessors free.

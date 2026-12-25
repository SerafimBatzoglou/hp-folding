# The path from turn zero to the east wall

This joins the [complete rows](ROWWALKS.md) and the [lower turn visits](MARKERS.md). Coordinates are relative to the notch midpoint. The path starts at the inner foot of turn zero, traverses every row and the floor in order, and ends at the east wall.

## Clearance at the joins

[LeadSites](TriAPX/LeadSites.lean) first strengthens the vertical estimate on the body of every row. The high cells are at or below the bound $\mathrm{top}<-T-3K_*$, the low ones at or below $-2M-2T$, and the approaches rise at most one step above their base. Thus if $y\ge -T$ we are on a lead. For the abscissa $a$ of its foot,
\[
  |x-a|\le -1-y.
\]
This holds on the vertical lead and with equality on the diagonal lead, independently of which way we read the row.

[TurnZones](TriAPX/TurnZones.lean) takes the interval of radius $2M$ around the first socket of each turn. Both feet are within $M$ of that socket. The upper lead segments, down to level $-T$, remain strictly within the interval since $T\le M$. So does the whole turn. Distinct intervals are disjoint by the $20M$ same-side spacing and the separation across the central grid.

Any overlap of a row with a turn must therefore involve an incident foot of that turn. The turn stays on levels $-1,-2$. At $-2$ a lead is at most one step from its foot, but by the padding every excursion of the turn is at least ten steps away from both feet. At $-1$ a lead is exactly at its foot. [TurnContact](TriAPX/TurnContact.lean) concludes that the only possible overlaps are the specified common endpoints. The supply disks are below the turns.

## Assembly and timing

[RowSpine](TriAPX/RowSpine.lean) uses the existing Spine construction with $q+2$ numbered turns. Connector $i$, for $1\le i\le q+1$, is row $i$, indexed by $i-1$ in the generated table. The established disjointness theorems supply all the hypotheses of Spine, including the exact overlaps at concatenation. This gives a single Route with an injective map from times to sites.

Let $a_0$ be the first turn's socket time minus ten. Adding $a_0$ to the start time of each piece of the spine gives its absolute start time on the insert clock by the common row recurrence. The original spine construction carried only the traces of the numbered pieces. [SpineTrace](TriAPX/SpineTrace.lean) proves the complementary trace for each connector by induction on the assembled prefix, including times zero and the final step of that connector. [SpineReading](TriAPX/SpineReading.lean) and [SpineTests](TriAPX/SpineTests.lean) transport every turn marker and every test disk to this joint path with explicit interval bounds. This includes the release disks.

## Entry and exit

[SpineBounds](TriAPX/SpineBounds.lean) confines the path strictly between the walls and strictly above the bottom. At or above level $-T$ no site has $0\le x\le Z+28M$. On level $-1$ every site with nonnegative abscissa is between the first inner foot and last outer foot, inclusive. Indeed, any row endpoint there belongs to one of the turns, and the first and last turns delimit all turns on the right.

[EastExit](TriAPX/EastExit.lean) appends the straight run at height $-1$ from the last outer foot to the east wall. It meets the previous path only at their common endpoint. The resulting path avoids all supply disks. Its absolute finishing time is the entire generated insert length. The remaining prefix has duration $a_0$ and must contain the supply markers and gates.

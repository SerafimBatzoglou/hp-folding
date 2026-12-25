# Common limit of the construction tests

[Fixed blocks](FIXED_BLOCKS.md) reduces the theorem to
`Homogeneous`. This note describes a second verified reduction,
closer to the limiting estimates in the written argument. It
suffices to give a contradiction from a term L of the Lean type
`HP3D.Profile.Limit`. See [UniformLimit](HP3D/UniformLimit.lean)
and [LimitingScore](HP3D/LimitingScore.lean).

## Sampling a block

A test is any Boolean function of the entire list a of gap
lengths and an index in it. [Ambient](HP3D/Ambient.lean) tags
every position with any finite collection T of these tests.
Admissible blocks are infixes of such marked lists. This gives
the precise inheritance required by the variance argument.
A block starting at s with length h uses the means of the
original tests at s through s+h−1. Its ith aligned piece of
length m starts at s+im.

Suppose the required uniform estimate fails for every choice
of parameters. Use n ≥ 1, with q = 2n³, base n, run parameter n
and tolerance 1/n. For every T we obtain a block of length
h = qm, m ≥ n, with both properties below.

* Every aligned m-piece is within 1/n of the block mean for
  each test in T.
* The block has 10 gain < h at run budget (n+1)h.

The numbers permit a nominal layout of n levels with two rows
of width n²m per level, shifts of range nm and aligned pieces
of length m. The lengths are measured in H residues. In
particular m need not be chosen before seeing the bad block.

## Simultaneous convergence

Order pairs (j,T) by the natural order and inclusion. At each
pair take the sample above with n = j+1. Extend the eventual
filter of this directed order to an ultrafilter and map it by
the samples. Then n tends to infinity. Every fixed test
eventually has the stated small discrepancy, by taking T
containing that test. This quantification does not require
uniform convergence over all possible tests at once.

Each mean lies in [0,1], so the same ultrafilter gives a limit
for every fixed test. For every positive tolerance the aligned
pieces all approach that limit, since the discrepancy is at
most 1/n and the block means converge. The best eligible
bridge value divided by h lies in [0,6] and converges along
this very same filter to Q. Any fixed multiple of 1/h tends to
zero. The ultrafilter construction uses ordinary classical
choice. Neither it nor the selection of parameters is a step
of the polynomial-time machine.

## Verified inequalities

Write G, R and Lg for limiting frequencies of positive gaps,
positive starts and longs, and x and v for unmatched and
matched longs in the ambient forward scan. [SliceCounts](HP3D/SliceCounts.lean)
identifies G and Lg with the corresponding block counts
after division by h. The ambient positive starts use the
true predecessor in the source word. They undercount the
block groups by at most one. It suffices here that they never
overcount. No loan crossing a cut is needed at a row interior.
So both [layer prices](LOWER.md) work with the actual ambient
unmatched bits, without changing a single label.

Divide the failure inequality by h, keeping the end constant
176280/h, then take limits. The layer bounds with budget 5h
are available eventually since n tends to infinity. They
lose only constants per block. Lean proves

    235040 Q + 87780 G + 130140 R + 133920 Lg ≤ 881401
    8 + 3 G ≤ 3 Q
    35 + 12 G ≤ 12 Q + 9 x
    149 + 50 G ≤ 50 Q + 60 x
    x + v = Lg.

The first inequality permits only 1/235040 above the required
signed price per H. Combine the second and third inequalities
to eliminate Q and x from the first. The resulting bound is

    968460 G + 390420 R + 401760 v ≤ 629963.

In particular G < 0.65048. This is a necessary condition for
failure. The proof still needs other constructions and the
joint comparison to rule out every possible limit.

The [first broad sheet](LOWER.md) also yields 7 + 2G ≤ 2Q + 18x.
Substitution in the signed inequality gives another necessary
condition, 322820 G + 130140 R + 133920 v ≤ 58761 + 1981440 x.

## Conservation of limiting frequencies

[Averages](HP3D/Averages.lean) works with a real-valued
observable f of the ambient word and an absolute position.
The change f(i+1)−f(i) has limiting average zero whenever f is
bounded. The sum on any sampled block leaves just two endpoint
terms. This also proves invariance of every indicator rate
under a fixed forward shift.

[Flow](HP3D/Flow.lean) reads one edge at each position of a
finite directed graph. Require that the head at one position
is the tail at the next. For every fixed edge weight, its
limiting average is the sum of the weights times the limiting
edge frequencies. The frequencies are nonnegative, sum to one
and annihilate the difference of any vertex potential across
an edge. In particular, to lower bound the limiting average
by b it suffices to lower bound each edge weight by b plus
that difference.

For a first use of this rule, number the [15 scan labels](HP3D/Coupled.lean)
from zero. The function taking one at labels 1, 10 and 12
and zero elsewhere has change equal to the forward paid-long
indicator minus the backward one. [ScanPrices](HP3D/ScanPrices.lean)
verifies this directly on all allowed transitions. On any
interval of an ambient word the paid-long counts therefore
differ by at most one. Both scans have the same limiting
matched and unmatched rates without recomputing either scan.

[History](HP3D/History.lean) uses the full uncompressed graph.
An edge has seven consecutive symbols and one bit recording
whether the most recent completed nonempty zero run had length
at least two. Its endpoints use the first and last six symbols
respectively. The bit changes at a positive start and otherwise
persists. Lean proves the transition law and the representation
of G, R, Lg, v in both orders and x on this single circulation.
No equivalence to the minimized 784-state graph or evaluation
of the sheet polynomial is assumed.

## Averaging the basic shifted sheet

[Independent](HP3D/Independent.lean) proves exact factorization
of finite expectations. Swap one coordinate of an offset vector
with a fresh independent offset. The swap is its own inverse,
so the total sum is unchanged. A factor ignoring that coordinate
is unchanged by the swap, and the factor that uses it can now
be averaged separately. This works for an arbitrary finite set
of rows.

For W = n²m and T = nm the source and target read windows of
T consecutive gap indices. [Rolling](HP3D/Rolling.lean) rounds
down a window start to an aligned multiple of m relative to the
block. Its count changes by at most m, by canceling the overlap.
The aligned window consists of n whole parts. On good samples
their densities are all within 1/n of the overall density. Hence
every window mean lies within 2/n of that same density.

Apply this to the unmatched test D and the reservation test M.
Write x⁺ and M⁺ for the two sample densities increased by 2/n.
The [finite sheet](LOWER.md) uses different coordinates for the
two tests of every interior station. [ShiftAverage](HP3D/ShiftAverage.lean)
therefore bounds the expected charge there by x⁺ M⁺. At the
two extreme heights, or within T+2 columns of either end,
pay in full. [SheetRim](HP3D/SheetRim.lean) bounds the extra
charge by 4W + 4n(T+2) ≤ 16W. The resulting bound for h = 2nW is

    7 + 2g/h ≤ 2 value/h + 18 x⁺ M⁺ + 180/n.

Every matched edge pairs one zero with one long. The difference
between the local assigned-zero and matched-long counts is the
change of a potential of absolute value at most one, recording
the edge crossing a cut. Consequently M has limiting rate G+v.
[Transverse](HP3D/Transverse.lean) takes the common limit, giving

    Q ≥ 7/2 + G − 9x(G+v).

This uses just the basic loans. The full multilevel sheet has
additional payments and a different pairing order.

## The complete SLIDE estimate

[Probes](HP3D/Probes.lean) permits a list of arbitrarily many
tests, one per distinct row. Swapping the first offset with
a new independent choice leaves every other factor unchanged.
Induction gives exactly the product of the window means.
Telescoping the replacements of those means by sample rates
costs at most 2k/n for k factors since each stays in [0,1].

[ExtraMasks](HP3D/ExtraMasks.lean) gives the lists for the
[new credits](LOWER.md). Along a vertical pair the second
source mask F or F₁ implies M at the same station, so the
list is just F,F,M or F₁,F₁,M on three successive heights.
A cross-face claim uses F,M on each face. The two rows on
each face are distinct and the two faces disjoint. The third
direction changes parity, the other two preserve it.

For scan order b write f_b and u_b for the limiting frequencies
of F and F₁. Write μ = G+v. Relative to the consecutive-miss
bound, in geometric units per H the additional score is

    μ(f₀f₁ + u₀u₁) + μ²(f₀² + f₁² + f₀f₁)/2.

Indeed each vertical term pays twice in ordered units, and the
cross-face terms count both orders. [ExtraSum](HP3D/ExtraSum.lean)
allows (2·2·6 + 3·8)/n = 48/n error per interior station.
The extra price lies in [0,7]. The margin costs at most 28
widths times seven and the parity imbalance one width times
seven. Thus the extra terms cost at most 299 widths of error.
[SlideAll](HP3D/SlideAll.lean) combines this with the earlier
errors in one inequality with normalized error at most 659/n.
The theorem `Limit.slide_value` gives the exact polynomial
lower bound after passing to the limit. This is for SLIDE,
before the later routing upgrades in WINDOW_SHEET.

## A common mean on realized sheets

[Scenes](HP3D/Scenes.lean) and [BulkMean](HP3D/BulkMean.lean)
root a sheet at a uniform station after choosing all offsets
uniformly and independently. Take the limit along the same
ultrafilter as the score. Every bounded function of this object
has a mean, linear in the function. An inequality holds in the
bulk if it holds outside some fixed margin m in row index and
t+m at either column end, where t is the offset span. There
are at most (6m+4)W exceptional stations out of 2nW. Thus bulk
inequalities between bounded functions pass to their means.

[Relative](HP3D/Relative.lean) describes a displacement by two
integers in the oriented coordinates of the initial face and
a bit indicating whether to cross faces. The inverse negates
both integers on the same face and keeps both across faces.
For each move there is a uniform margin large enough that the
move stays in the sheet, has this inverse and transports any
fixed interior condition. The parity of the scan changes just
when the height displacement is odd.

[Transport](HP3D/Transport.lean) sums a nonnegative function
after the move over this trimmed domain. Injectivity bounds
the result by the full sum before moving. The means therefore
satisfy the same inequality. Applying it to the inverse and
using cancellation in the bulk gives equality. In particular
events can be counted at either end of an edge, even if the
event itself depends on arbitrarily many stations.

### Limiting physical payments

[StationBound](HP3D/StationBound.lean) bounds the local refund
by 23 and the neighbor share by 14 in ordered units. Keep the
refund and keep the share only in the margin-six interior. Its
nonnegativity and the finite neighbor score prove the sum
bound in [Patched](HP3D/Patched.lean). Average over offsets,
using the pair-price estimate with error 928W. The remaining
36W+54n is at most 90W. Dividing by 2nW leaves error 509/n.
In the limit clipping is immaterial. Thus

    7 + 2G + mean(refund) + mean(edge) ≤ 2Q + neutral(pairPrice).

The rightmost term is the ordered loss provision averaged
over the two scan directions. All payments on the left come
from one physical construction.

### Joint events on distinct rows

[Queries](HP3D/Queries.lean) allows a list of tests, each at a
fixed relative address. The face-change bit and relative height
form a key. Distinct keys imply distinct physical rows in the
interior. Multiple tests on one row must be combined into one
mask first. Choose m equal to two plus the sum of the move
radii. Inside this margin all addressed positions are in band.

For k tests, [QueryError](HP3D/QueryError.lean) applies the
independent-offset calculation to get error at most 2k/n per
interior cell for the product of the corresponding sample
frequencies. Outside, both numbers lie in [0,1]. The strip
and the imbalance of scan parities cost at most (6m+4)W and
W respectively. Thus [QueryMean](HP3D/QueryMean.lean) yields
absolute error at most (4k+6m+5)/(2n). Each fixed test has a
limiting rate in both scans. Consequently the probability of
the joint event is exactly the average of the two products,
switching scan within a product at every odd relative height.

## Conditional CORE_BAND reduction

[GroupCounts](HP3D/GroupCounts.lean) splits R into the rates of
completed zero runs of length one, two, and at least three.
Denote these by Y, D, d respectively. A transition from a
longer zero run to a singleton has frequency F. Such a
transition ends at a singleton, so F ≤ Y. At each edge the
transition indicator plus the change in the memory bit is at
most the indicator of a completed longer run. Summing yields
F ≤ R−Y.

[CoreBand](HP3D/CoreBand.lean) defines the 37 offers with the
paper's numbering. The proposition `L.Achieves i` says the
ith price is at most Q. Only 33 and 34 have unconditional
proofs so far. The signed estimate places Q strictly below
3U/4 + 1/100000, since 1/235040 < 1/100000.

If offers 4, 8 and 32 are attained, the streak bounds and
linear elimination over the reals give

    2793707483675000 G > 460858228065371 + 418829443200000 v.

If offers 36 and 37 are attained, combining them with 33 gives

    1087796875 G + 502200000 v + 365246875 Y + 242468750 D < 664680689.

Consequently, conditional on those five outstanding prices,
0.1649629500 < G < 0.6110338284. Lean verifies the elimination
and outward rounding. These are conditions on the same limiting
profile, not a distributional assumption about the input.

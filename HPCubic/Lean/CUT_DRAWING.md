# Scheduling and scoring a circular drawing

For each of the 64 pairs of [edited rows](ROW_EDITS.md), the
algorithm now fixes the actual chronological order, the choice
of cut, all four tracks, and the bonus demands. The following
proof reduces the geometric part to drawing through prescribed
centers and exhibiting the local bonuses inside each row.

## From ranks to backbone times

Write k for the common number of retained markers on each parity.
When \(k>0\), an unedited center of rank r is the retained time
of the r-th occurrence of that parity. Its timestamp is in the
word, has the correct parity and carries H. The times are strictly
increasing. In a reversed reading, use rank \(k-1-r\) and subtract
the time from the even padded period \(P=|w|+2+(|w|\bmod 2)\).

[RowGaps](CubicHP/RowGaps.lean) proves that the letter is short
exactly when consecutive centers are two steps apart. For
consecutive retained ranks the code directly tests the gap.
With intermediate ranks a gap of two is possible only with one
intervening retained site and two unit steps. The crossing table
codes precisely that case as 1. Reversing the row preserves this
test. Equal parity makes every other gap at least four.

[RowOrder](CubicHP/RowOrder.lean) orders a slot by twice its
reading rank plus its dummy bit. The construction filters strictly
increasing original ranks and can add a dummy only at the final
rank of its block, after the real marker. Induction on the actual
partition relates this test to the corresponding letter of the
whole row. The final endpoint has its own rank.

[RowDates](CubicHP/RowDates.lean) puts a dummy two steps after
its real marker in reading time. It has at least two steps left
before the next real center. Reading time stays strictly increasing.
Undo the reflection for a reversed reading and reverse the slot
list. All times are now strictly increasing, within the original
word, with their original parity. No H condition is needed for
a dummy.

[RowCalendar](CubicHP/RowCalendar.lean) merges the two increasing
lists. Times cannot tie across parities. The output is a permutation
of the two edited lists and is strictly increasing in physical
time. Filtering by parity returns each input in chronological
order, by uniqueness of strictly sorted permutations.

## Four tracks and clipping

For a cut at j in a list of m slots, read offset r at index
\((j+r)\bmod m\). Let q be the total number of odd slots.
Keep the even slots in the first q positions and the odd slots in
the rest. [CutLanes](CubicHP/CutLanes.lean) relates this offset
calculation bijectively to the [cut averaging](CUTS.md) sets.
The two counts are equal. Call their common value L.

If \(L<5\) the earlier estimate requires no drawing. Otherwise
put \(n=\lfloor(L-3)/2\rfloor\). Each parity contributes its
first n and last n selected slots, forming the lower and upper
tracks. Index each resulting row by \(0,\ldots,2n-1\). Its two
track starts correspond to selected indices 0 and L−n. The last
index of the first track and the first index of the second
differ by at least four in the selected list.

[CutClock](CubicHP/CutClock.lean) increases the times after
wraparound by P, then translates the first selected even time
to zero. The resulting times are strictly increasing within
one period. The entire even row precedes the odd row. Center
times preserve parity. Consequently each upper turn has even
length at least eight and both closing links have odd lengths.
Reduction modulo P recovers the actual H at every real slot.

[CutInterior](CubicHP/CutInterior.lean) retains bonus obligations
at indices with one predecessor and three successors on a forward
track. A reversed track requires three predecessors and one
successor. In each case this leaves \(\max(n-4,0)\) obligations
on a track. Their union therefore omits at most 16 positions
among the \(4n\) centers. Let B be their total bonus and D the
number of dummies among the centers actually drawn. The computed
lower bound is

\[
              V=\max(0,6n+B-4-3D).
\]

The selected indices are injective and belong to the respective
cut sets. Hence charging D costs no more than charging all
selected dummies. A walk of score at least V satisfies the
precise retained-set requirement of the 232-loss proof.

## Center contacts

Use the center coordinates from [Weave](CubicHP/Weave.lean) at
row size \(2n\). The lower tracks run forward and the upper
tracks run back along the diagonal. Each link joins an even
index i to an odd index j. [CutGrid](CubicHP/CutGrid.lean)
checks three disjoint matchings by their actual lattice
coordinates.

| Matching | Partner j | Excluded even indices | Size |
|---|---|---|---|
| Horizontal | i | none | \(2n\) |
| Shifted horizontal | i−1 | 0 and n | \(2n-2\) |
| Vertical | \(2n-1-i\) | 0 and \(2n-1\) | \(2n-2\) |

The two omitted vertical pairs could be backbone neighbors at
the junctions. For every remaining pair, at least one other
center separates the endpoints going forward and also around
the wrap. This argument covers \(n=1\). Each dummy removes at
most one edge from each matching. Thus at least \(6n-4-3D\)
distinct links have two real ends.

[CutContact](CubicHP/CutContact.lean) turns those links into
nonconsecutive HH contacts whenever the path hits the specified
centers at the required times. [CutDrawing](CubicHP/CutDrawing.lean)
then adds two sets of bonus contacts, one inside each row time
interval. They are disjoint from one another and from the
center links, which cross between rows. The proved circular
unrolling lemma preserves these contacts on the linear input.

## Choice and precise remaining hypothesis

[CutWinner](CubicHP/CutWinner.lean) chooses the cut maximizing V
for each pair, assigning zero to cuts with \(L<5\). Draw that
cut or use the straight path on a short cut. Combine the 64
candidates by actual score. This selection uses the guaranteed
clipped values, so it may choose different cuts from the Python
provisional-weight comparison. The proof only uses that the winner
covers every cut's V. This suffices for the same 232 allowance.

The remaining hypothesis of `chosen_suffices` asks for a
position evaluator per fixed pair, with polynomial time for
the resulting candidate. Whenever the winning cut is used,
its path must be an injective unit-step circuit of period P,
reach the centers on schedule, and earn the local bonuses. The
choice of tiling, chronological merge, retained subsets and
center-contact count have all been discharged.

## Independent tests

Run `python3 -B check_cut_grid.py` after building. The
[replay](check_cut_grid.py) reads the actual matching and
interior sets from [Lean](CheckCutGrid.lean). On widths 1
through 40 it derives neighbors directly from coordinates and
compares both clipping directions. For ten words it checks
all 64 original Python row pairs and every cut. Of 21,312 cuts,
2,192 were short. All 19,120 remaining drawings passed step,
injectivity, real center, retained contact and score checks.
There were 592 drawings with dummies, 5,872 with positive
bonus demands and 8,348 crossing the original word boundary
inside a track. The first dense examples produced no dummies,
so the test adds a sparse input and requires all three kinds
of coverage. These tests sample the geometry using the original
Python plans. They do not certify arbitrary drawings or identity
of the two optimizers.

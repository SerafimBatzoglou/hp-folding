# From a maximizing partition to the circular ledger

Given one of the [selected row plans](ROW_OPT.md), we can now
specify all the edits and bonus obligations before drawing anything.
Lean proves that their signed totals satisfy the hypotheses of the
[circular average](CUTS.md) on **any interleaving** of the two
edited lists. What still needs proof is the geometric payment of
these obligations for an appropriate interleaving.

## Local arithmetic

[RowEdits](CubicHP/RowEdits.lean) gives the exact table of 75
recipes. The key is the optimizer tag. Each entry fixes a route
of [tiles.plan](../tiles.py), a price column, the deleted marker
offsets, a bonus and the offset of its anchor. Two flags specify
a separate one-contact credit at the last interval's start and
a dummy two steps into that interval when it is long. Offsets
are zero-based in reading order. An ordinary block has no edits
or credit. Earlier rules can promise less than a given drawing
actually obtains. Only the amounts specified in this table enter
the bound.

Let a move occupy n intervals, with original markers numbered
from 0 through n. It owns markers 0 through n−1, and the next
move owns the shared endpoint. Write r for the number deleted,
d for the number inserted and B for the sum of the two credits.
The signed quantities for [TilePrices](CubicHP/TilePrices.lean) are

\[
  \Delta=r-d,\qquad 2G=2B-3(r+d).
\]

For example, rule 100 uses **exchange**, deleting marker 1 and
claiming four bonuses at marker 0. A long last gap inserts one
dummy, giving \((2G,\Delta)=(2,0)\). A short one gives \((5,1)\).
Both cover the 35 column. Rules 159 and 160 use **notch**, deleting
markers 1, 2 and 3 and claiming five at marker 0, hence
\((2G,\Delta)=(1,3)\). These require the special notch column.
On rule 89 the offset route claims four at marker 0 and one
direct credit at marker 2. Both anchors survive the deletion
of marker 1. The result is \((7,1)\) for the 120 column.

For each table the kernel checks every catalogue entry. Its
column pays exactly the optimizer fee. Both choices of the
last-gap flag satisfy the signed constraints, which also covers
rules with a forced short or long final interval. All deleted
offsets are distinct and strictly internal. The primary credit
is at most nine. Its anchor survives and is distinct from any
separate direct anchor. The marker preceding any insertion
survives as well.

These position tests hold at the number of compulsory prefix
tests and persist for every larger width. Induction on the scan
shows the actual width is at least that number. Thus the kernel
checks apply to arbitrarily long reset patterns. For a zero-fee
ordinary block only positive width is needed.

## Adding the edits

The move produces \(m=n-r+d>0\) slots before its right endpoint.
We have \(n+d-m=r\), so substituting the two signed quantities
above gives the three fields of the previously proved edit
identity. [RowLedger](CubicHP/RowLedger.lean) applies this identity
to each move and adds the results by induction on the partition.
The empty suffix contributes a single real endpoint, no edits
and no bonus. This establishes for a row of k original markers
with \(k>0\)

\[
  P=k-\sum\Delta>0,\qquad
  3P/2-3\sum d+\sum B=3k/2+\sum G.
\]

The sum of the tile prices is exactly the selected optimum.

[RowSlots](CubicHP/RowSlots.lean) constructs the individual slots.
Each has the original rank in reading order, an owning move
index, a dummy flag and a bonus. Filter out the deleted offsets,
label the two possible anchors, then append the optional dummy.
It carries the rank of the preceding real marker. The survivor
count follows from finite set subtraction and distinct deletions.
Summing the indicator of each surviving anchor recovers its
credit exactly once. The dummy has zero bonus. Concatenate over
the moves and append the final real endpoint. The resulting
length, sum of dummy flags and sum of bonuses agree with the
three totals used above. Every individual bonus is at most nine.

## Merging and remaining geometry

[RowMerge](CubicHP/RowMerge.lean) colors the slots by parity.
For a permutation of the concatenated lists, sum an arbitrary
function on one color by extending it by zero to the other.
Permutation invariance of list sums recovers the original row
sum. Taking the function to be one, the dummy flag or the bonus
proves all the marginal equalities. The pointwise bound survives
because every merged element belongs to one of the lists.

[RowProof](CubicHP/RowProof.lean) applies the argument to all 64
pairs. The row price and edit hypotheses are discharged. The
remaining statement in `edits_suffice` requires one polynomial-time
solver and, for each pair, a permutation whose cuts satisfy the
payment bound. The intended permutation is chronological, after
restoring time signs in reversed readings. The proof must still
place the dummies in actual gaps, draw the four tracks and turns,
and obtain enough distinct nonconsecutive HH contacts after
clipping. No chronological or geometric property was assumed
to prove the marginal equalities.

## Independent attempts to falsify the recipes

After building, run both tests from HPCubic/Lean.

* `python3 -B check_row_edits.py` reads the recipes from
  [CheckRowEdits](CheckRowEdits.lean), forces the indicated
  full-span offer through the original optimizer, then compares
  exact deletions, dummy positions and anchor payments. The
  original track routine draws the block with neutral guards.
  The test checks unit steps, injectivity, diagonal centers at
  their required times, and counts contacts directly from
  coordinates using only retained H times of the block. All
  30,292 cases passed, with 27,824 deletions, 5,348 dummies and
  1,720 separate direct bonuses.
* `python3 -B check_row_joins.py` selects one reproducible
  specimen for each rule, lengthens gaps and varies the longer
  runs. It draws all 5,625 ordered pairs both intact and under
  all subtrack cuts containing their shared marker. Clipping
  drops the bonus requirement for the first and last three
  edited positions. All 61,009 clipped tracks passed, including
  5,114 with positive remaining demand.

These are finite stress tests. They leave open the universal
geometric proof, including arbitrary waits, seams at the ends
of the original linear word and interactions with the turns.

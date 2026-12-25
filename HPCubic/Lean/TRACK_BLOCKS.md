# Proving the circular track one block at a time

[TrackProgram](CubicHP/TrackProgram.lean) reduces the remaining
circular construction to two precise statements. The first asks
for polynomial access to the chronological list of edited markers.
The second asks for polynomial-time positions inside individual
positive-charge blocks, together with correctness on the blocks
actually used. This continues [the circuit proof](CUT_CIRCUIT.md).
The partition is the one in [SLABS](../SLABS.md) with the explicit
end convention from [RESET](../RESET.md) and [EXCHANGE](../EXCHANGE.md).

## What a block has to prove

In the direction used for pricing, number the markers on a track
from 0 to \(m=n-1\). Their elapsed times \(t_i\) are strictly increasing
even integers with \(t_0=0\). In reverse order both the rank and
the time differences reverse. Thus subtracting from the common
duration still gives strictly increasing times with the same parity.
Let \(h(t)\) mean that the corresponding circular position holds
a real H. A dummy can be visited at its scheduled time without
requiring \(h\) there.

Write \(B(i)\) for the slot's credit. The amount charged before
marker k is
\[
 C(k)=\sum_{j=0}^{\min(n-4,k-1)-1} B(j+1)
\]
with natural subtraction and an empty sum allowed. Its increment
is \(B(k)\) exactly when \(0<k\) and \(k+3<n\), and zero otherwise.
At m this recovers exactly the clipped track quota. See
[TrackSchedule](CubicHP/TrackSchedule.lean).

Split at 0, m and at every change of the optimizer move owning
the slot. A block from a to b owns the half-open range \([a,b)\),
but includes the two endpoint centers in its drawing. It has width
\(k=b-a\), duration \(D=t_b-t_a\), and charge \(C(b)-C(a)\).
[TrackOwners](CubicHP/TrackOwners.lean) proves that all owned slots
have one owner and every positive charge includes an anchor of that
owner in the clipped interior. The terminal slot of a row has its
own owner. A slot is still needed at the far end of a clipped block,
even when the subsequent move is outside the track.

[TrackBoard](CubicHP/TrackBoard.lean) requires a simple unit-step
path on \([0,D]\) that visits \((j,j,0)\) at \(t_{a+j}-t_a\) for
every \(0\le j\le k\). It has to exhibit the specified number of
distinct contacts at nonconsecutive times within the block, with H
tested against \(h(t_a+t)\). For all times strictly before D require
\[
 x\le y,\quad z\le0,\quad 0\le x+y<2k .
\]
Only when b is the last marker may \(x+y=2k\) also occur.
This exception allows the second-step extensions on a reset
that is cut short. It cannot cause an overlap with a later block.

## Assembly proof

Translate sites by \((a,a,0)\) and times by \(t_a\). Every site of
the earlier prefix strictly before the join has \(x+y<2a\).
Every site of the later piece, including both endpoints, has
\(x+y\ge2a\). Thus the union is simple except for the identification
of the two copies of the shared center at the same time. The
endpoint equalities give both incident backbone steps. Translating
the later contact pairs and taking their union preserves distinctness,
since an edge with both endpoints in the overlap would need both
times equal. The charges telescope. This proves
[TrackJoin](CubicHP/TrackJoin.lean) for arbitrary durations and widths.

At time t, [TrackPlan](CubicHP/TrackPlan.lean) selects the greatest
boundary a with \(t_a\le t\). At equality it returns the center
itself. Otherwise it takes the least boundary b greater than a
and queries the corresponding block at \(t-t_a\). Both searches
are maxima of integer scores with zero reserved for ineligible
indices. The evaluator therefore agrees with each placed drawing
on its entire closed interval. Induction on the right boundary
assembles the whole track, starting with the single point at time
zero. The sum inequalities imply \(y\ge0\) and \(x\le m\), with
\(y=0\) forcing \(x=0\) and \(x=m\) forcing \(y=m\). These are
exactly the horizontal boundary conditions of the canonical drawing.

[TrackPlain](CubicHP/TrackPlain.lean) discharges every zero-charge
block by placing a seam at each marker inside it. For an even gap d
at least two, descend from the starting center to depth \(d/2-1\),
cross to its corner ray, ascend to the ground and step to the ending
center. The only sums before the endpoint are 0 and 1. The same
route gives one contact between times 0 and \(d-1\) if both are H
and \(d>2\). This latter lemma is available for direct bonuses.

## Time proof

* [TrackTime](CubicHP/TrackTime.lean) verifies the searches, fallback
  and coordinate translation given width, timestamps, cumulative
  charge, boundary tests and a local evaluator.
* [CutSelectTime](CubicHP/CutSelectTime.lean) counts a selected
  parity and retrieves markers from a rotated window by inverse
  prefix counts. [TrackClockTime](CubicHP/TrackClockTime.lean)
  calculates the elapsed times and cumulative charges.
* [CutPrizeTime](CubicHP/CutPrizeTime.lean) evaluates the actual
  clipped score bound, sums the dummy flags and maximizes over
  all cuts. It also queries the owners used at the block boundaries.
* [TrackCircuitTime](CubicHP/TrackCircuitTime.lean) handles
  reflection, placement, turns, links and unrolling to the linear
  input. [TrackProgram](CubicHP/TrackProgram.lean) adds the guard
  for a short or unused cut and supplies the evaluator to the
  established bit-machine and scoring proof.

These are polynomial-time machine proofs with the input and output
encodings of the target. In particular the cost proofs cover total
extensions of the indexing formulas, including queries outside
the valid marker range. The local geometric specification is imposed
only at blocks that are used.

## Independent checks

Run `python3 -B check_track_plan.py` from this directory after building.
[The replay](check_track_plan.py) compares the actual
[Lean dispatcher](CheckTrackPlan.lean) with a separate forward
scan. For widths 0 through 6 it tests every possible internal seam
mask and every possible support of the charges, varying even gap
lengths and positive amounts. The local active route returns a
distinguishable encoding of both indices and local time. All other
queries return real coordinates. The 2,731 schedules tested 111,215
positions in 3,338 ordinary and 5,764 active blocks, including
single-marker tracks.

The second check forces all 75 original Python route types using the
Lean recipe fields. For each physical word it tries both minimal and
stretched gaps and all positive-demand clippings. A neutral guard
outside a complete boundary activates tags that need to see a
neighbor. The guard contributes no points or hits to the test.
A first experiment omitted this context and the Python drawer
silently skipped the right detour on rules 4, 121 and 144. Restoring
the neighbor activates the intended route. For every block the test
checks the local pins, unit steps, injectivity, slab bounds and
contacts on real retained H times only. The 60,584 offers gave
137,784 positive blocks. All 77,040 right-clipped tests used the
terminal ray before the endpoint, confirming the need for the free
end convention in this implementation. There were 160 left-clipped
positive cases. These are finite tests of the proposed local
specification. Universal payment remains to be proved in Lean.

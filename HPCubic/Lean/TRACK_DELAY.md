# Delay with either entrance

[TrackDelayTime](CubicHP/TrackDelayTime.lean) discharges tag 3 for
arbitrarily long delays. The proof uses the first and second
intervening hydrophobic residues exactly as in [reset.py](../reset.py).

## A cut cannot remove the paid prefix

[TrackDelayPattern](CubicHP/TrackDelayPattern.lean) unpacks the
optimizer scan. There are at least four gaps, no edits, and a
short last gap. All the credit belongs to gap one, counting from
zero. If the block ends early, the positive credit implies that
its starting marker plus four lies strictly before the marker
count. The block ends at the last marker in that case. Hence the
block contains at least three gaps, including both paid endpoints
and the start of the suffix. All suffix gaps have zero credit.
Either the end is free or the last gap is still short. These
are exactly the hypotheses of the reflected suffix lemma in
[TrackSuffix](CubicHP/TrackSuffix.lean).

## Two ways to reach the turn

The second gap has label 3 or 13. There are at least two retained
H's strictly inside it. The first and last are at least three
steps from the nearer endpoints on the corresponding sides.
Every inner retained H has parity opposite to the two markers,
so consecutive inner ones differ by at least two steps. Therefore
the **second** inner H is at least five steps from the start and
three from the end. [TrackSecond](CubicHP/TrackSecond.lean) proves
this from the retained indices, including the reverse reading.

For a two-step first gap, reflect the [right detour](TRACK_PAD.md)
and read it backwards. The reset of that drawing is now the
entrance. The corner is the second inner H just identified, at
odd distance at least three backwards with at least five steps
remaining. [TrackLeft](CubicHP/TrackLeft.lean) transports the
simple walk, pins, slab inequalities and both contacts through
the reflection. Otherwise the first gap has length at least
four. Use the [underpass](TRACK_UNDER.md) through the **first**
inner H. In both cases the suffix leaves the closing ray of
the prefix immediately and cannot revisit it.

[TrackDelay](CubicHP/TrackDelay.lean) establishes these conditions
for the physical clocks. The bit machine computes both delays,
tests the first gap, and returns the selected site in polynomial
time. No bound on the length of the intervening run enters the
proof.

## Check

After building, run `python3 -B check_track_delay.py` here. The
test forced 1,680 physical offers and compared 91,393 coordinates
on 1,627 distinct drawings against Python. These included 244
short entrances and 912 early endings. It checked both contacts
on every drawing, all steps, injectivity, pins and the outer
boundary. The dependency audit follows the proof through
`after_delay_suffice`, which still requires join and the remaining
fixed tiles.

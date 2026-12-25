# Rear padding and the two-contact underpass

[TrackRearPad](CubicHP/TrackRearPad.lean) discharges tags 5, 6, 122
and 145 from the route evaluator needed for the 199/500 proof.
Read offsets in the pricing direction, in the local frame where
marker \(i\) is at \((i,i,0)\). Use positive depth below the plane,
so the third coordinate returned to the assembler is minus this depth.

## Why one drawing works

[TrackRearPattern](CubicHP/TrackRearPattern.lean) reads the special scans
and fixed masks. All four rules leave the first three original markers
intact and charge at most two contacts, only to gap one (numbered from
zero). The first gap has even length \(h\ge4\). The next has an
interior retained H whose distances \(a,b\) from its ends are both
odd and at least three. [TrackInner](CubicHP/TrackInner.lean) proves
this for the first intervening H, in both directions, from the
actual physical row. The closing marker of gap two comes two steps
after the third original marker. It is either an original marker
or the dummy inserted by the optimizer. No claim about an H at
the dummy is needed. [TrackBelowClock](CubicHP/TrackBelowClock.lean)
transfers these statements to the elapsed times and letters on the
local board and proves that the suffix charge vanishes by telescoping.

Route from marker zero to marker one by going down the initial ray
to depth \(h/2-1\), stepping to column \((0,1)\), climbing to depth
one there and taking the last two steps through \((1,1,1)\) to
the surface. Follow the reversed planar hook of length \(a\) from
marker one to \((1,2,0)\). Go down at \((1,2)\) to depth
\((b-1)/2\), cross to column \((2,2)\) and return to the surface.
This is the stretched exit from [reset.py](../reset.py), also used
here when more than three steps remain. At three steps it gives the
original [slabs.py](../slabs.py) exit.

[TrackUnderParts](CubicHP/TrackUnderParts.lean) and
[TrackUnder](CubicHP/TrackUnder.lean) prove the unit steps, injectivity,
and the slab bounds. The first and last parts have disjoint columns
below the plane. The reversed hook is simple, avoids the origin
and stays away from the final marker. The H at the turn contacts
markers one and two, with both index differences at least three.

## The internal boundary

The exit can visit the ray \(x+y=4\) before marker two.
[TrackSplice](CubicHP/TrackSplice.lean) therefore permits the first
piece to touch the common boundary, provided every subsequent
point of the second piece is strictly beyond it. The short next
gap ensures just this for the ordinary suffix. A reflected suffix
also works if its final gap is short or its outer end is free.
[TrackSuffix](CubicHP/TrackSuffix.lean) proves both cases.
[TrackUnderTime](CubicHP/TrackUnderTime.lean) composes the bit
machine for any requested site with the existing plan and timestamp
evaluators. The time proof allows arbitrarily large spacers.

## Cross-check

Run `python3 -B check_track_under.py` here after the Lake build.
The check forces 5,684 physical pattern instances (4,032 insertions),
adds stretched examples in both suffix directions, and compares the
Lean evaluator with Python's delay construction and ordinary walks.
It matched 151,606 positions across 2,958 distinct requests including
682 three-step exits. It also tested both contact witnesses on every
drawing, all pins, the internal seam, outer clearance, injectivity
and adjacency. The audit requires the lemmas in the proof of
`after_pads_suffice`. No test output is an input to that proof.

# Two contacts at the first corner

[TrackFrontPad](CubicHP/TrackFrontPad.lean) discharges tags 4, 121
and 144, including the dummy insertion, the two nonconsecutive
contacts and the polynomial-time computation of each position.

## Geometry

Let \(D\) be the gap between the two real centers and \(t\) the
time of the first intervening retained H, measured from the left
center. Assume \(D\) even, \(t\) odd, \(t\ge3\) and \(D-t\ge5\).
The following edited gap must have duration two.

In coordinates relative to the left center, descend at \((0,0)\)
to depth \((t-1)/2\), step to the \((0,1)\) ray, and return to
ground at time \(t\). This places the intervening H next to both
\((0,0,0)\) and \((1,1,0)\). Each contact spans more than one
backbone step.

Step to \((0,2,0)\) at time \(t+1\). Descend there to depth
\(m=(D-t-3)/2\), step to \((1,2,-m)\), then to \((1,1,-m)\),
and ascend to \((1,1,0)\). This takes \(1+2m+2=D-t\) steps
after the corner visit. Since \(m\ge1\), the subsequent two-step
reset through \((1,2,0)\) to \((2,2,0)\) is disjoint from the
excursion. Throughout, \(x\le y\), height is nonpositive, and
\(0\le x+y<4\) before the last endpoint.

[TrackDetour](CubicHP/TrackDetour.lean) checks injectivity, every
step, the three prescribed centers, the slab and the two separate
hits at arbitrary allowed lengths. [TrackPad](CubicHP/TrackPad.lean)
suppresses exactly the seam between the detour and the reset. It
places ordinary ladders on all other gaps, provided they have no
charge. This works at any offset in the board.
[TrackPadTime](CubicHP/TrackPadTime.lean) proves the machine bound
from the clock and the two parameters.

## Physical hypotheses

[TrackBulk](CubicHP/TrackBulk.lean) checks the interval encoder.
Symbols 3 and 13 mean at least two intermediate retained H's with
both outer switches indirect. The first and last intermediate
indices have parity opposite to that of the centers. The outer
spacings are odd, and being indirect they are at least three.
The two distinct intermediates have equal parity, so are separated
by at least two steps. Thus the first intermediate in either
direction gives \(t\ge3\), \(D-t\ge2+3=5\).

[TrackProbe](CubicHP/TrackProbe.lean) computes positions in the
retained order from the rank of a primary marker, stepping forward
or backward according to orientation. Subtracting the primary tick
gives the relative time. Its proof uses the actual finite input
word and establishes the cost of these queries.

[TrackPadPattern](CubicHP/TrackPadPattern.lean) derives the two
original intervals from the special scan for tag 4 and the masks
for 121 and 144. There are no deletions. The second gap is short
for 4 and 144. Tag 121 permits an arbitrary second gap and inserts
a dummy two steps after the middle center whenever necessary.
[TrackPadReset](CubicHP/TrackPadReset.lean) identifies the second
edited endpoint in both cases. A dummy carries no bonus and its
remaining suffix is filled by the ordinary ladder. No H is required
at the final endpoint of the two-gap detour.

## Independent checks

Run `python3 -B check_track_pad.py` from this directory.
[The replay](check_track_pad.py) forces the Python optimizer to
select each matching pattern and checks the retained sites and
dummy against the expected schedule. It covered 952 physical
offers, including 672 insertions. It also varies both spacer lengths,
the offset of the detour and the suffix independently. Separate
long cases stretch one or both spacers past 100 steps.

[CheckTrackPad](CheckTrackPad.lean) evaluates the Lean coordinate
function on each distinct request. All 1,160 drawings agreed with
the original corner construction at all 47,112 positions. The
checks include every step, distinctness, slab, pins and 2,320
designated contacts.

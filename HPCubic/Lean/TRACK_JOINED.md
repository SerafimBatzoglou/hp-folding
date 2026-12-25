# Join and the end of the variable-length cases

[TrackJoinTime](CubicHP/TrackJoinTime.lean) proves the timed
drawing of tag 2. Thus all three families that can wait arbitrarily
long for a reset have Lean proofs. Only complete fixed tiles remain
in [fixed_tiles_suffice](CubicHP/TrackJoinTime.lean).

## Which markers survive

The join deletes the original marker of offset one. After deletion
the first two markers are original offsets zero and two.
[TrackJoinSlot](CubicHP/TrackJoinSlot.lean) proves the index
translation for all surviving slots. [TrackJoinPattern](CubicHP/TrackJoinPattern.lean)
uses the scan and the positive anchor to prove there are at least
two edited intervals even after clipping. If the move reaches its
original end, its final interval is still the short reset. Otherwise
the last ray is free. There is no charge beyond the first interval.

Let the first edited interval end at time \(d\). Its corner at
time \(t\) is the first intervening retained H of the original
label 2. This gives at least three steps to either original marker,
and the deletion adds at least two to the remaining distance. Thus
\(t\ge3\) is odd and \(d-t\ge5\).
[TrackJoinClock](CubicHP/TrackJoinClock.lean) reads these facts off
the actual word and proves that times zero, \(t\) and \(d\) all
carry H.

## The two-gap turn

If the next edited interval has length two, take the usual
[right detour](TRACK_PAD.md). For longer intervals use
[exchange.joined](../exchange.py), proved in
[TrackJoined](CubicHP/TrackJoined.lean). Read the following coordinates
as columns, with positive depth below the plane.

* Go down at \((0,0)\) to depth \((t-1)/2\) and up at
  \((0,1)\). The resulting ground corner touches both end markers.
* Step to \((0,2)\), use depth \((d-t-5)/2\) to cross to
  \((0,3)\), then return at ground level through \((1,3)\) and
  \((1,2)\) to \((1,1)\).
* Descend one step at \((1,1)\), move under the used ground point
  at \((1,2)\), and use columns \((1,2)\) and \((2,2)\) to
  reach the next marker. The depth of this crossing is half the
  second gap minus one.

The last part avoids the earlier use of \((1,2)\) by staying
strictly below the plane until the endpoint. In contrast, ending
the ordinary right detour at its middle pin and starting a reflected
ladder there could reuse a point below ground in column \((1,2)\).
The two-gap route avoids that collision.

The long turn touches the final ray of its two-gap prefix early.
If it occupies the entire block, a long final gap implies a free
end. Otherwise the reflected ladder suffix immediately leaves this
ray. [TrackJoinEnd](CubicHP/TrackJoinEnd.lean) proves these cases,
including the short version that needs no clearance exception.
The machine reads the original H clock and two edited gap lengths
and evaluates the selected piece at the requested index.

## Cross-check

Run `python3 -B check_track_joined.py` after the build. It forced
1,344 physical offers, tested several clipping positions and compared
122,371 Lean positions on 1,955 drawings with Python. The checks
included 3,910 contact witnesses, 1,359 early endings, of which
547 ended after just two gaps, and both geometries. The kernel
audit follows the join and delay proofs from `fixed_tiles_suffice`.

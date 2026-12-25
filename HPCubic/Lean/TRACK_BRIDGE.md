# Two bridges ending in a short interval

Rules 93 and 107 have original marker times \(0,u,d,d+2\)
and drop the marker at \(u\). The last gap has label 1, hence
there is an H at \(d+1\). The first interior H is at an odd
time \(t\) with \(3\le t\le u-3\). The first arch reaches
\((0,1,0)\) at \(t\), which touches the origin.

## Short middle gap

Suppose \(d=u+2\). At \(t+1\) step to \((0,2,0)\).
Both variants must reach \((1,2,-1)\) at \(u\).

* Rule 107 uses a staircase on the ground and at depth one,
  returning to \((0,2,-1)\) at \(u-1\), then takes one step east.
* Rule 93 descends to depth one and takes an arch between columns
  \((0,2),(1,2)\), finishing at depth one.

The proof in [TrackBridgeSpan](CubicHP/TrackBridgeSpan.lean)
places both paths in \(y\ge2,\ 2\le x+y\le3\), with every
site of positive first coordinate strictly below ground.
This separates them from the first arch and leaves room to finish
through \((1,1,-1),(1,1,0),(1,2,0),(2,2,0)\).

[TrackBridge](CubicHP/TrackBridge.lean) counts the three pairs
\((0,t),(t,d),(u,d+1)\). Both variants preserve the positions of
all five time indices, and every difference is at least three.

## Long middle gap

If \(d\ge u+4\) reuse the [adjacent turn](TRACK_TURNS.md),
with the turn at \(u+1\). The three pairs remain valid, and
\((t,u)\) is a fourth contact. The recipe counts only three.

[TrackBridgeTime](CubicHP/TrackBridgeTime.lean) checks the input
masks, identifies the pins and compiles the two variants in
polynomial time. The middle gap need only have positive even
length, so the proof also works without the specific middle mask.

## Replay

Run `python3 -B check_track_bridge.py` after building. The replay
forced 60 offers and matched 4,521 sites across 63 drawings,
checking 213 contacts. These included 13 short bridges of rule
93, 24 long bridges and 26 short staircases of rule 107.

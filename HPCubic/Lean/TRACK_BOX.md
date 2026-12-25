# Six contacts in a stretched cube

[TrackBoxTime](CubicHP/TrackBoxTime.lean) removes tag 123 from
the two-gap obligations. This is the “back” orientation of the
cube in [cyclic.py](../cyclic.py).

## Reading H times after deletion

[TrackOriginal](CubicHP/TrackOriginal.lean) measures the time of
original marker \(j\) by subtracting the starting timestamp of
the move from that of marker \(j\), both in the pricing direction.
For any complete fixed move these times strictly increase, are
even, and end at the actual board duration. They all carry H.
Deletion removes an obligation to visit a prescribed diagonal
site. It leaves the residue at that time in the word. The clock
of any surviving marker agrees with the corresponding original
clock. [TrackImmediate](CubicHP/TrackImmediate.lean) identifies
the H one step after a marker for labels 1, 4, 5, 8, 15 and 18,
including when the optimizer reads the word backwards.

## Physical instance

[TrackBoxClock](CubicHP/TrackBoxClock.lean) reads the actual masks
and deletion list. The first original gap has arbitrary even length
\(u\ge2\). Each of the next four gaps has label 1. Thus every
time from \(u\) to \(u+8\) carries H, as does time zero. Markers
one, two and three are deleted. The required pins now occur at
times \(0,u+6,u+8\).

## Drawing and contacts

Travel down from the origin to depth \(u/2\), cross into column
\((0,1)\), and ascend to depth one at time \(u\). Starting there,
the last nine positions in actual lattice coordinates are

~~~
(0,1,-1) (0,1,0) (0,2,0) (0,2,-1) (1,2,-1)
(1,1,-1) (1,1,0) (1,2,0) (2,2,0)
~~~

The entrance prior to the common point uses column \((0,0)\)
or depths at least two of column \((0,1)\). The cap avoids both.
[TrackBox](CubicHP/TrackBox.lean) proves the entrance by integer
arithmetic and the fixed cap by finite checks. The walk stays in
the strict slab through the penultimate point.

[TrackBoxScore](CubicHP/TrackBoxScore.lean) gives six distinct
nonconsecutive edges. The first is \((0,u+1)\). The other five,
written as offsets from \(u\), are
\((0,3),(0,5),(1,6),(2,7),(4,7)\).
Thus six contacts are available even at the minimum entrance
length. The evaluator reads \(u\) from the original clock, then
uses arithmetic or a fixed table lookup. Its time bound is proved
on the same bit-machine model as the other rules.

## Check

Run `python3 -B check_track_box.py` after building. The script
forced 504 physical offers. For 132 different entrances up to
4,096 steps it matched all 23,590 Lean positions with the Python
walk, checked pins, strict slab, injectivity and unit steps, and
enumerated the exact edge set on the guaranteed H times. The
792 contacts matched the formulas above. The audit checks that
`after_box_suffice` depends on the physical, score, geometry
and machine proofs.

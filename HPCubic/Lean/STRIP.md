# Four tracks and the odd link

[turns_and_circular](CubicHP/StripTime.lean) reduces the double part of
the 199/500 proof to two outer turns. The height condition in this use
of [TURN_CONTACTS](../TURN_CONTACTS.md) is \(h\ge4\). Let \(a=\lceil h/2\rceil\)
and \(b=\lfloor h/2\rfloor\). Use the times after [attachment](DOCK.md)
selection, primary \(u_0,\ldots,u_h\) and secondary \(v_0,\ldots,v_{h+2}\).
They are all H, strictly increasing within each list, with parities
even and odd respectively and \(u_h<v_0\).

## Geometry

For offset \(o\) and layer \(t\), both bits, the anchor of rank k is
\((k+o,k,t)\). In spatial order the lane first takes the step in y
for offset zero or x for offset one. Stretch the other step with
equal vertical segments on either side, going down on layer zero
and up on layer one. The excess length is even. This is the verified
return climb of a single under a signed permutation and translation.
[StripTrack](CubicHP/StripTrack.lean) transfers simplicity, adjacency
and anchor positions. [StripClock](CubicHP/StripClock.lean) subtracts
the first timestamp for an outgoing lane and subtracts timestamps
from the last for a returning one.

Use offsets 0,1,1,0 and layers 0,1,0,1 in traversal order, with
a,b,b,a anchors respectively. The two offsets have disjoint ranges
\([-1,0]\) and \([1,2]\) of \(x-y\), and the layers lie in disjoint
half-spaces \(z\le0\) and \(z\ge1\). All four lie over
\([0,b]\times[0,a-1]\). The first two lanes meet a turn from primary
rank \(a-1\) to \(a+1\), and the last two a turn from secondary rank
\(b-1\) to \(b+3\). Require simple unit-step turns with those endpoints,
mutually disjoint interiors outside the rectangle, nonnegative x,y,
and \(-1\le x-y\le2\). Thus each turn meets only its two prescribed
endpoints on the tracks. [StripSide](CubicHP/StripSide.lean) and
[StripBottom](CubicHP/StripBottom.lean) join the inclusive intervals.

Let \(v_0-u_h=2r+1\). If \(r=0\), link \((1,0,1)\) directly to
\((1,0,0)\). Otherwise step to \((1,-1,1)\), descend r steps, step
to \((1,0,1-r)\) and ascend \(r-1\) steps. The two interior columns
have either negative y or negative z at \((x,y)=(1,0)\). Neither
occurs on the other pieces. This proves simplicity, including the
shortest link, and the clearance required by the attachment proof.

## Contacts and time

[StripEdges](CubicHP/StripEdges.lean) numbers h columns from zero,
at \((\lceil i/2\rceil,\lfloor i/2\rfloor)\). Column \(2k\) carries
primary k and secondary \(h+2-k\), column \(2k+1\) primary \(h-k\)
and secondary k. Each has opposite layers, with the primary on the
upper layer precisely for odd columns. Every equal or consecutive
pair of column indices therefore supplies a primary-secondary
adjacency. Count both orders for distinct columns. The \(3h-2\)
ordered pairs give distinct times by injectivity of both rank maps
and both clocks. Only the pair in column 1 can be consecutive in
time. Delete that pair exactly when \(u_h+1=v_0\).

Require two distinct adjacent primary-secondary pairs between the
turns. In each pair at least one rank must be strictly inside its
turn. No such pair occurred among the track pairs. Also every
secondary turn rank is positive since \(b\ge2\), so neither pair
can be covalent. [StripPay](CubicHP/StripPay.lean) inserts the two
pairs into the finite set, giving \(3h\) less the possible unit loss.
The attachment proof replaces that loss at the exit corner.

[StripTime](CubicHP/StripTime.lean) compiles the shifted or reversed
clocks, the polynomial climb evaluators, bottom formula and all
interval choices, assuming polynomial evaluators for the two turns.
[check_strip.py](check_strip.py) passes just the two turns and clocks
to [Lean](CheckStrip.lean) and independently enumerates physical
contacts and tests simplicity, clearance and every output coordinate.
It matched 144 strips, 21,430 sites, 6,840 track pairs and 24 deletions.

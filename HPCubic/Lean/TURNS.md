# Outer turns and the complete mixed candidate

[TipMachine](CubicHP/TipMachine.lean) proves both `doubles_solved` and `mixed_solved`.
In particular there is one polynomial-time algorithm returning a legal
fold at every length, whose score m satisfies
\(\mathrm{LocalPlan.reward}(w)\le m+548\) above the cutoff. This is the
mixed part of [SHIFT_DOUBLE](../SHIFT_DOUBLE.md). The overall proof
still needs the separate circular comparison.

## Normalization

After [selection](DOCK.md) and [the four tracks](STRIP.md), let
\(a=\lceil h/2\rceil,\ b=\lfloor h/2\rfloor,\ m=a-1\). The two turn
lists are primary ranks \(m,\dots,m+2\) and secondary ranks
\(b-1,\dots,b+3\). Reverse each separately if h is odd. Measure elapsed
time from the first member of each normalized list, in its own
direction. Each clock begins at zero and has strictly positive even
differences. Denote these gaps by \(p,q\) and \(r,s,t,w\).

Draw paths from \((0,0,0)\) to \((1,0,1)\) and from \((1,0,0)\) to
\((0,0,1)\). Place a point \((x,y,z)\) at
\[
  (m+x,m+y,z)\quad\text{for even h},\qquad
  (m+y,m+x-1,1-z)\quad\text{for odd h}.
\]
In the latter case read each path backward. These isometries put the
four endpoints at the outer anchors. For an interior point require
\(x,y\ge0,\ -1\le x-y\le2\) and \(x\ge2\) or \(y\ge1\).
In even height \(b=m+1\), so either absolute x exceeds b or absolute
y exceeds m. In odd height \(b=m\) the two alternatives exchange roles.
The odd transformation sends the difference to \(1-(x-y)\), still
in the prescribed range. Thus the interiors clear all four tracks.
Time reversal is injective on each interval, preserves unit steps
and preserves strict interior ranks. Two distinct contacts involving
an internal mark therefore remain distinct fresh contacts.
See [TipFrame](CubicHP/TipFrame.lean), [TipTransfer](CubicHP/TipTransfer.lean)
and [TipTime](CubicHP/TipTime.lean).

## Seven rows

Use rows 1–6 of [TURN_CONTACTS](../TURN_CONTACTS.md), with the same
normalization and signed one-based edge numbers. A seventh row handles
the case that originally called a larger strip. Its words are
YXXZyx and XzYYZZxyxy. Its base gaps are (2,4) and (8,2).
Use edges (−2,+5) and (+7,+9). In the second clock retain ranks
0,3,4, so the gap lengths are \(r+s+t,w\). The two intervening
residues are still on the walk at their original times. The primary
at rank 1 is at \((1,1,0)\) and the secondaries at ranks 0 and 3 are
at \((1,0,0)\) and \((1,1,1)\). This gives the required two contacts.
The seventh row only needs to certify the common \(3h\) guarantee.

[TipChoice](CubicHP/TipChoice.lean) checks the following exhaustive
rule against the actual base lengths and extendible edges.

* If \(q=2\), take row 1 when \(w\ge4\). Otherwise use row 2 if
  \(s=2\) and row 3 if \(s\ge4\).
* If \(q\ge4\) and \(r+s+t\ge8\), take row 7.
* Otherwise \(q\ge4\) and \(r=s=t=2\). Use row 4 if \(w\ge4\).
  For \(w=2\) use row 5 if \(p=2\) and row 6 if \(p\ge4\).

In every gap of length g and base length n with one adjustable edge,
take \((g-n)/2\) steps vertically at its first endpoint in the signed
direction, cross the horizontal edge, then return to the second endpoint
by the opposite vertical steps. Every fixed gap has exactly its base
length. This preserves all retained marks at their required times.

## Why the finite checks cover arbitrary spacings

[TipArc](CubicHP/TipArc.lean) proves simplicity and unit steps of each
excursion since the two vertical columns differ. Assign each edge
its points before its final endpoint. A fixed edge owns only its start.
An adjustable edge is covered by the ray including its first root and
the ray starting one signed step away from its second root. Finally
give the path endpoint its own singleton. To separate any two such
sets compare their horizontal coordinates, or certify that one has
a finite upper z bound strictly below the other's finite lower bound.
This test permits consecutive edges to meet at their prescribed time.
[TipTrace](CubicHP/TipTrace.lean) proves by induction that a connected
list passing the comparisons gives a simple path covered by these sets.

[TipRoute](CubicHP/TipRoute.lean) uses the elastic clock scheduler to
prove the duration and each mark location. Each covering set either
satisfies the interior inequalities or is a singleton at the start
or finish, which simplicity excludes at interior times. [TipCheck](CubicHP/TipCheck.lean)
also separates the two paths and checks adjacency, distinctness and
freshness of both selected pairs. [TipRows](CubicHP/TipRows.lean)
checks all seven instances by kernel reduction. The coordinate
evaluator uses fixed lists, clock probes, comparisons and signed
arithmetic on polynomially bounded values. The compiler covers
every query, including times outside the interval of geometric use.
Composing with the strip, attachment, single branches and mixed
schedule proves the unconditional mixed walk result.

## Independent regression

[check_doubles.py](check_doubles.py) sends only clocks and placement
flags to [Lean](CheckDoubles.lean). It crosses the 64 patterns of gaps
2 or 4 with both height parities, reserve choices, directions and shifts,
then adds 144 examples with larger spacings and heights. It reconstructs
the sparse H set, checks the physical walk, clearance, score and both
fresh pairs directly. All 1,168 walks passed, including 536 covalent
lower links, 62,704 sites and 20,952 required contacts in total.
All 651 paths from rows 1–6 agreed pointwise with the original Python.
Of the 517 seventh-row paths, 355 agreed pointwise and 162 used
different coordinates. No equivalence of the two implementations
in this case is needed for the guarantee.

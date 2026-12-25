# Choosing a physical branch and attaching a single

[FamilyAssembly](CubicHP/FamilyAssembly.lean) proves that independent
solutions for the seven ascending single families and one double
construction suffice for the mixed arm drawings. [CLIMB](CLIMB.md)
covers the plain and coupled cases. [TIP](TIP.md) covers the
tipped case. Selection, orientation and the
common single return are checked below.

## Reconstructing a choice

The optimizer's action does not have to survive clipping. For a
surviving single, use its credit r and the measured physical interval.
Denote by \(P(h,b)\) the test that the interval supplies h internal
primaries followed by b secondaries, with the dummy allowance if
applicable. Write A for the number of secondaries in the first gap,
and T for the test that the last residue before its next primary is
the last secondary in that gap. Use the following menu in order.

| Single | Required credit | Additional conditions |
|---|---|---|
| Plain | \(2h-1\) | \(h\ge1,\ P(h,h+1)\) |
| Tip | \(2h\) | \(h\ge1,\ P(h,h+2)\) |
| Extra | \(2h+1\) | \(2\le h\le28,\ P(h,h+3)\) |
| Coupled | \(2h+1\) | \(1\le h\le3,\ A\ge3,\ P(h,h+2)\) |
| Boost | \(2h+2\) | \(1\le h\le3,\ A\ge4\) or \(A=3\) with T false, and \(P(h,h+3)\) |
| Unit | \(2h+2\) | \(1\le h\le3,\ A=3,\ T,\ P(h,h+3)\) |
| Eight | 8 | Exactly two internal primaries and the timed octet test |

For boost the height and pool conditions apply to both possibilities
for A. For the octet write the three counts as A, B, C. Accept if
they dominate \((7,0,7),(4,6,6)\) or \((6,6,4)\) componentwise.
Also accept \((3,B,C)\) with \(B,C\ge6\) and a non-unit first exit,
or \((A,B,3)\) with \(A,B\ge6\) and a non-unit third exit.

[SingleMenu](CubicHP/SingleMenu.lean) inverts the credit to get the
only possible height for each family. For instance, plain uses
\(\lfloor(r+1)/2\rfloor\), then checks both the price equality and
the conditions in the table. This second check matters at zero
and at the wrong parity. Eight uses h equal to two. Every alternative
in the [physical witness proof](TIMES.md) passes its own test. Every
accepted choice gives a valid alternative. The first success therefore
works even if multiple choices earn the same credit. A fixed default
makes the function total outside these hypotheses.

[SampleTime](CubicHP/SampleTime.lean) implements each measurement from
the polynomial [schedule queries](SCHEDULES.md). For the pool, check
that the primary rank after adding h is strictly before the next
marker. Subtract the secondary prefix counts at the two positions and
reserve the dummy allowance. This tests that the b final secondaries
lie after the hth primary. An exit test compares actual times at
successive retained positions. [MenuTime](CubicHP/MenuTime.lean)
compiles every test and the constant list of conditionals. Inactive
or out-of-range indices require a total polynomial-time evaluator
but impose no geometric conditions.

A double uses the adjusted height directly. For height h, the double
construction receives an even gap, the two orientation flags, and
the ordered early and late samples of sizes \(h+2\) and \(h+4\).
[FamilyAssembly](CubicHP/FamilyAssembly.lean) supplies both sample
queries and proves the time bound for the combined evaluator given
those for the family drawings.

## Reflection

A surviving single is never moved. The move condition requires a
spare double in the original list. The survival lemma says the
original tag agrees with the surviving single.

For descent, reflect only the exterior \(x+2\le y\) by
\[
                (x,y,z)\longmapsto(1-y,1-x,z).
\]
This preserves \(y-x\), so the exterior stays disjoint from the
fixed part. The two horizontal bounds follow from \(x\le0,\ y\ge1\).
The sum changes from \(s\in[0,3]\) to \(2-s\in[-1,2]\).
Any adjacent pair crossing the boundary of the exterior has its
other point above or below the corner \((0,1)\), or at that corner.
Indeed the two center projections have difference zero and a step
changes the difference by at most one. The corner line is fixed
by the reflection. Thus adjacency is preserved across the boundary
as well as within each part. [SingleMirror](CubicHP/SingleMirror.lean)
checks injectivity, the path steps and every contact in the witness
set. [SingleFamily](CubicHP/SingleFamily.lean) supplies this orientation
and its machine proof once for all seven ascending drawings.

## Ground return

Suppose a simple raised path starts at the origin and at time v
ends at \((0,2,-1)\). Every positive time so far has strictly
negative z. Let \(D-v=2h+3\), with \(h\ge0\). Step to the ground
at time \(v+1\). Put \(T(j)=(-\lfloor j/2\rfloor,\lceil j/2\rceil)\).
At zero height traverse the following projections.

1. Use \((0,2)+T(j)\) for \(0\le j<h\).
2. Take the pivot \((-\lceil h/2\rceil,2+\lfloor h/2\rfloor)\).
3. Use \((-1,1)+T(j)\) for \(j=h-1,\ldots,0\).
4. Visit \((0,1)\), then end at \((1,1)\).

When h is zero, the pivot is the first ground site. Both nonempty
arms are simple because the difference \(y-x=2+j\) increases
strictly with j. Their sums lie in disjoint sets, respectively
\(\{2,3\}\) and \(\{0,1\}\). The pivot has difference \(2+h\),
greater than on either arm. The last two sites have differences
one and zero. All ground sites have \(y\ge1\) so none meets the
initial origin. [GroundHook](CubicHP/GroundHook.lean) proves the
coordinates, steps, admissible regions and simplicity for every h.

[RaisedExit](CubicHP/RaisedExit.lean) joins the two parts with one
unit step. Every earlier contact remains. An H at \(D-1\) can add a
contact with the starting H. When \(h\ge1\), an H at \(D-3\) lies at
\((-1,2,0)\) and can add a contact with an earlier H at \((-1,2,-1)\).
The latter contact requires the earlier time to be at most v.
In each proof the later H occurs strictly after v, guaranteeing a
fresh pair. [HookTime](CubicHP/HookTime.lean) evaluates any site
using comparisons, halving and signed arithmetic.

## Independent comparison

Run `python3 -B check_menu.py` in the Lean project after building.
[CheckMenu](CheckMenu.lean) exports the actual Lean inverse formulas,
reflection and return coordinates. Python independently enumerates
admissible heights and drawings using the original routines. It
checks the sites, steps, region and actual HH contacts, compares the
reflected paths point for point and compares the return to the
original ground zigzag. The 525 requests include 13 ties and 72
cases where the first accepted drawing uses fewer primaries than
are available. All 538 reflected paths and 98 hooks agreed. The
Python tests are supplementary. The proof of the actual branch
tests on all schedules is the Lean argument above.

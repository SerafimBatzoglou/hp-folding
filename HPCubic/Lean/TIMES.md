# Physical marker times and witness selection

[TemplateAssembly](CubicHP/TemplateAssembly.lean) reduces the mixed
part of the 199/500 proof to the cost of the schedule queries and
to drawing the specialized intervals at the origin, including the
time to compute those drawings. This section describes what is
proved for the **actual selected schedules**. [SCHEDULES](SCHEDULES.md)
discharges the cost of the schedule queries. The geometry inside
each specialized interval remains open.

## Recovering primary ranks

Follow one of the two retained readings, forward or reflected.
Let N be the extent assigned to this arm at the chosen cut. Let p
be its primary predicate and t the physical times of its retained
H's. Write \(P(j)\) for the retained position of the jth primary
and \(P(K)=N\), with \(K\) the number of primaries in this arm.
Primary ranks start at zero. The complementary ranks count secondaries.

[MarkerFrame](CubicHP/MarkerFrame.lean) attaches a positive primary
width to each emitted marker. Its primary rank is the sum of the
preceding widths. An ordinary interval consumes one primary. In
a branch with q omitted sites each reserve consumes one primary and
the branch marker consumes \(q+1\). The inductive invariant records
both ends of the covered primary range. In particular the sum of all
widths is exactly K, and the prefix sum increases by at least one
per marker. For consecutive sums \(j,k\), the invariant also records

* the exact direct-contact test, when credited, including
  \(t(P(k)-1)+1=t(P(k))\) and \(t(P(k))>t(P(j))+2\),
* the signed input and legal optimizer choice for every single,
* for a double of height h, \(m=j+h+2<k\) and
  \(P(m)+(k-m)+(h+4)\le P(k)\).

The last inequality says there are at least \(h+4\) secondary H's
after the first \(h+2\) omitted primaries. Indeed \(k-m\) is the
number of primaries in the half-open retained range from \(P(m)\)
to \(P(k)\).

[SmallFrame](CubicHP/SmallFrame.lean) derives these statements for
each action and then each plan. The local rank of a borrowed marker
has an empty synthetic target. No direct credit can be claimed there.
The first actual site is represented exactly, as are all later sites
inside the piece. At the end of the piece the next primary in the
whole arm can only be later, so the available target counts can
only increase.

[ScanFrame](CubicHP/ScanFrame.lean) handles the long decision with
c kept markers. Give its last marker the entire remaining width.
The earlier long-offer proof places M, the last required early
primary, strictly before its separating cut and supplies all the
later H's after that cut. This gives the same double inequality.
At a loan, the previous last marker is an uncredited ordinary one.
Removing it reduces the primary sum by exactly one. The new fragment
starts at that earlier rank and restores it. Induction over the
surviving suffix decisions now proves the invariant for both arms.

## Clipping, turn and dummy

Write \(\ell\) for the selected number of groups and \(n=8\ell\)
for the number of markers per arm. Apply the increasing block map
of [ARMS](ARMS.md) to the original prefix sums. If the middle turn
already skips a block it has a primary gap of at least four.

Otherwise the middle block is protected. [Reindex](CubicHP/Reindex.lean)
advances the **primary ranks** of the first three markers on the
second track by three each. This choice preserves the order even if
the original first two gaps differ. The third is a double at height
at least 18, with at least 20 omitted primaries, so it can surrender
three of them. The two affected intervals before it are already
silent. All other unmuted intervals retain their original endpoints,
except for the possible terminal dummy. No nominal direct or single
credit is lost. A four-rank gap gives a turn of at least eight
backbone steps by common parity.

A dummy can occur only as the final marker, after a protected double.
Use the last time of primary parity no later than the last H assigned
to this arm. In the usual case of a final secondary this is one step
before its time. [MarkerTimes](CubicHP/MarkerTimes.lean) proves
clearance from the preceding marker, strict time order, common
parity and the turn length. Every nonterminal marker is a true H.

## Linking the original word

Use the padded even period \(L=|w|+2+|w|\bmod 2\). If the arm
start times are \(a,b\) and the final times \(A,B\), the reflected
time convention gives
\[
            L<a+b,\qquad A+B<2L.
\]
The first inequality follows from the strict one-period bound
between the first retained H's of opposite readings. The second
uses their order across the cut. The dummy cannot increase the
corresponding final H time. Thus the upper link has length
\(2L-A-B\) and the lower link has length \(a+b-L\). Both are
positive odd integers. Adding the arm spans \(A-a,B-b\) gives
exactly L. [LinkTimes](CubicHP/LinkTimes.lean) also proves that
the H's used for the two schedules read back as H's of the original
linear word, including when the cycle is cut inside an arm.

## Surviving credits and physical witnesses

[Surviving](CubicHP/Surviving.lean) follows each surviving credit
back through simultaneous repairs and clipping. The ordinary
interval drawing and its direct credit are proved. For a double,
deduct three from its height if its start moved at the protected
turn, and one if its next endpoint is the dummy. These changes
affect at most one position each, possibly the same position.

[DoubleTimes](CubicHP/DoubleTimes.lean) selects the first \(h'+2\)
omitted primaries and the final \(h'+4\) secondary H's for the
adjusted height \(h'\), leaving one further secondary unused in the
dummy case. Two successive secondary H times differ by at least
two, so the selected times are strictly before the dummy. The
two lists are increasing, have even and odd offsets respectively,
lie strictly inside the physical interval and are strictly separated
from each other. Every entry is an actual retained H.

[SingleTimes](CubicHP/SingleTimes.lean) transfers the local cumulative
counts to the untrimmed physical timestamps. The counts between
consecutive primary positions are exact for internal gaps and lower
bounds for final gaps. On an internal run with at least three
secondaries the signed direct bit is equivalent to the last secondary
being immediately before the next primary. This includes both
three-secondary exceptions in the timed octet test.

[BranchData](CubicHP/BranchData.lean) reduces the surviving singles
to seven alternatives using the actual physical measurements.
The plain, tipped and extra-contact cases require ordered samples.
Coupled, boosted and unit cases additionally use the count or the
exit test on the first run. The eight-contact case uses the three
measured runs and the appropriate exit test. These alternatives
are existence results. [FAMILIES](FAMILIES.md) proves a
polynomial-time choice. Each selected drawing still needs its proof.

[PhysicalCredit](CubicHP/PhysicalCredit.lean) proves that reducing
the height charges at most \(3\cdot3+3\cdot1=12\) contacts per arm.
This is within the allowance of 269 in [WEAVE](WEAVE.md). The
geometry and payment hypotheses now concern only active branches.

## Coordinates and cost

In [LocalRegion](CubicHP/LocalRegion.lean) a template travels from
\((0,0,0)\) to \((1,1,0)\). A half-open point lies either on a
private downward ray at the start or corner, or at \(x+2\le y\),
\(x\le0\), with \(y\ge1\) for singles and \(y\ge-1\) for doubles.
Singles also require \(z\le0\). The sum \(x+y\) ranges over four
integers starting at zero on ascent or minus one on descent,
subtracting two if displaced. The relaxed lower y bound is important.
For a shifted descending double a local point may have \(y=0\).
The start is at least two ranks into the track by its residue
modulo four, which guarantees global clearance. Lean proves this
conversion and preserves the entire contact set after placement.

The mixed time proof now needs the marker count, physical clock
and active predicate for each schedule, plus an evaluator for the
canonical drawings. The remaining compilation to move bits and
score is proved, including the choice of ordinary intervals and all
coordinate transformations.

## Independent regression

Run `python3 -B check_spans.py` from this directory after building.
[CheckSpans](CheckSpans.lean) exports only primary ordinals,
gross credit and fee from the Lean short optimizer. Python
independently reconstructs possible witnesses at minimal and
stretched spacings. It checks the original Python optimizer's
objective and marker count, then tests the resulting paths for
unit steps, self-avoidance, local region containment and the
promised score, counting spacers, virtual anchors and the far
endpoint as P. The test covers 169 rows with phases and 750 checks
including standalone plain intervals and 32 cases stressing both
shortenings. Some synthetic cases test a displaced terminal
drawing even though the simultaneous repair would leave it unmoved.
This is a regression on the local interface. It does not execute
the full noncomputable Lean schedule or certify the branch geometry.

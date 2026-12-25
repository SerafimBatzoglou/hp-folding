# Computing every letter from the positioned triples

[Program.Clock.write](TriAPX/SingleTime.lean) proves the last part of
the time bound for both the one-level word and the weighted word.
[Program.Drawing.clock](TriAPX/FixedGap.lean) supplies all four fields
from a formula tape and a computable inventory. Program.decisionDrawing
provides these inputs for the one-level NP reduction. [Program.BatchTime.drawing](TriAPX/BatchDrawing.lean) supplies them for
the [weighted construction](TRANSFER.md#the-weighted-word-machine).

## Searching without fixing the enumeration order

Use the [stack programs](https://github.com/SerafimBatzoglou/ai-math-papers/blob/42f60441904eb694d8ff1333297d51cdd4f435d7/HPAPX/Lean/STACKS.md)
and their simulation by the single-tape model. A Fast assertion gives
one program with a polynomial time bound for each fixed parameter.
In particular, a Count assertion produces a unary string, so it also
bounds the numerical magnitude by a polynomial for that parameter.

[TestTime](TriAPX/TestTime.lean) represents a Boolean test by a program
writing a single bit and a proof that the bit is true exactly when the
specified predicate holds. For a varying finite domain with an explicit
numbering, a program for its cardinality and a test at each numbered
element, count the passing elements and test for a positive count.
This proves existential search, including an empty domain.

[TripleTime](TriAPX/TripleTime.lean) asks for the span of a family and
search over its actual pairs of position and tag. Any test that is
polynomial given the working tape and these two unary numbers can be
used. An indexed enumeration with polynomial-time lookups suffices.
The enumeration need not give the occurrences in backbone order.

## Emitting the tape

For triple position $a$ and tag $b$, the three starts before padding
are $a,a+3,a+6+4b$ and their respective labels are $0,b,0$. A block
of label $j$ starting at padded position $c$ contributes H at $i$ iff
$$
c\le i\le c+4j,\qquad (i-c)\bmod 2=0.
$$
[LetterTime](TriAPX/LetterTime.lean) proves this disjunction is the
actual letter predicate and supplies all the arithmetic programs.
For core span $s$ the tail length is $(2s+1)^2+1$ on each side.
[SpellTime](TriAPX/SpellTime.lean) constructs every bit of the full
length by tabulation. The output equals the literal binary spelling,
including both tails and every internal P.

## Composition of the clocks

[InlayTime](TriAPX/InlayTime.lean) handles the outer text and a family
of nonintersecting insertions. Inside a reversed insertion of span $s$
and offset $d$, a local triple $(a,b)$ moves to
$d+s-(a+4b+6)$ with unchanged tag. Nested tests compute this quantity
before calling the given predicate. [OuterTime](TriAPX/OuterTime.lean)
uses a disjunction to interleave two families on a clock and a
translation to shift the text behind the two ordinary frames.

[HostTime](TriAPX/HostTime.lean) combines these proofs for the actual
layout and [SingleTime](TriAPX/SingleTime.lean) specializes them to
the shared physical catalog. Its disk addresses are ordinary integer
indices because all logical levels use a single physical level. The
conditional theorem Program.decision identifies how a proof of those
four time bounds will discharge the [fixed-gap corollary](NP.md).

## Dimensions and the six patch visits

[IntegerTime](TriAPX/IntegerTime.lean) represents an integer by unary
programs for its positive and negative parts. For a difference $p-q$
these are the two truncated subtractions. Products use the two positive
and two negative terms in $(p-q)(s-t)$. Halving rounds down including
for negative inputs. [SumTime](TriAPX/SumTime.lean) tabulates both
parts of every summand and joins each table separately. The lengths give
the sums and their difference gives the required clock. Polynomial bounds
follow from the tabulation and composition theorems for actual programs.

[ColumnTime](TriAPX/ColumnTime.lean) checks activity of a variable by
testing all three addresses in each row, then counts active variables.
For $n$ rows and $a$ active variables, the column count is $3(a+46n)$
and the disk count is that number plus $95n$. Unused addresses affect
neither count. [DimensionTime](TriAPX/DimensionTime.lean) and
[ScaleTime](TriAPX/ScaleTime.lean) compute the global dimensions from
the clause count, column count and maximum tag. This includes the two
local radii, the frame radius and the half-radius window. For the
one-level formula tape all three inputs are proved available in
Program.decisionSizes.

[RowTime](TriAPX/RowTime.lean) uses the prefix sum of the strip widths
and the ten-step gaps to obtain each position in a periodic guard row.
For its first $i$ strips, elapsed time is twice the horizontal extent
minus $10i$. [GapTime](TriAPX/GapTime.lean) computes the sweep time by
the proved identity $3r^2+3r-\mathrm{area}-\mathrm{waste}$, then the
six starts by adding the intervening lengths. [PatchTime](TriAPX/PatchTime.lean)
searches the three rows and both orientations. This proves the patch
part of the clock given the insert length and the two total anchor
delays. The following sections supply all three.

## Outer frames and local disks

[SlotTime](TriAPX/SlotTime.lean) computes the physical strip, side,
port and slot for each backbone visit. [MarginTime](TriAPX/MarginTime.lean)
uses the corresponding leg, including its corner, to compute both
margins. [CutTime](TriAPX/CutTime.lean) computes the connecting lengths.
The cuts at $6k$ and $7k$ have separate inner-sweep and outer-boundary
formulas. Every other cut uses the difference of its slot numbers.

[SpineTime](TriAPX/SpineTime.lean) proves that the clock at $i$ is the
sum over $j<i$ of the visit length at $j$ and the cut length at $j+1$.
Adding the entry margin gives the socket time. The last clock plus the
last visit gives the full core length, with no trailing cut.
[RackScan](TriAPX/RackScan.lean) uses the inverse pair of maps between
visits and physical strips with a side. Adding the incoming lead and one
step gives the literal triple position, with the same label on both visits.

[FrameTime](TriAPX/FrameTime.lean) recovers the four strip families
and their periodic tags, proving Program.decisionFrames directly from
the formula tape. [DiskScan](TriAPX/DiskScan.lean) uses the disk index
threshold $95n$ to distinguish radii, then computes local labels from
the period, palette and paint. The plain palette gives an unconditional
Program.decisionCatalog. This covers the number of disks and every local
text. The global start and reversal bit of each disk use the supply and row
programs below.

## Synchronized delays

The [label machine](SYNC.md#verification-of-the-label-machine) computes
the exact mark of each wall visit. [WallDelay](TriAPX/WallDelay.lean)
computes the number of marks from the dimensions, including the repeated
groups on both ends, and totals the widths $2b+4$ of the marks of tag
$b$ on every prefix. The patch clock now needs only the insert finish
time.

## The rail and its anchor copies

[WallTime](TriAPX/WallTime.lean) computes each supply coordinate and the
turn number from the side and index. On the repeated turns the number
stays fixed, while each new copy shifts by $1000E$. [GroupTime](TriAPX/GroupTime.lean)
adds this shift to the extra strip widths and accounts for the floor
crossing. [RailTime](TriAPX/RailTime.lean) computes the time of each
socket, the base time of each row and the final time by prefix sums.
The inputs to those sums are just gate and row lengths.

[RowProfile](TriAPX/RowProfile.lean) verifies a direct formula against
the original finite permutations. Gate $i$ uses index $95n+N-1-i$.
For zero-based row $t<47n$, put $a=\lfloor t/47\rfloor$ and
$r=t\bmod 47$. The base disk index is $95(n-1-a)$. If $r=0$ the row
has budget four and its 49 disks have offsets $46+j$ in final backbone
order. Otherwise its single disk has offset $46-r$ and the budget is
zero. A padding row has no disks and budget zero.

[LaneTime](TriAPX/LaneTime.lean) computes both ends, lift and nominal
row duration. [InventoryTime](TriAPX/InventoryTime.lean) adds the sum
of the local spans less twice the port length for each disk. This
requires no horizontal cell indices because the compensation identity
has eliminated their effect on total duration. [RailBuild](TriAPX/RailBuild.lean)
proves the complete rail program, with explicit default cases even
outside the range of physical rows or gates.

[AnchorScan](TriAPX/AnchorScan.lean) reads both visits of every anchor.
One is on a wall, the other is reflected inside the insert. Together
Program.decisionFrames, Program.decisionPatch and Program.decisionAnchors
now prove three of the four fields of Program.Clock from the decision tape.
For the remaining disk field Program.assembleClock uses the local catalog
and asks for the near-to-far start and orientation of the requested disk.

## Locating individual disks

Each active variable contributes one core. Each clause contributes
another 46, arranged in two groups of 23. In [KeyTime](TriAPX/KeyTime.lean)
the rank of a core is written as two sums of indicator functions.
For a key $k$, the first sum counts live variables $v$ with
$v(46n+1)<k$. The second ranges over all clauses and the fixed set of
46 advancing tests. It compares the key of each such core with $k$.
[CoreTime](TriAPX/CoreTime.lean) computes both sums and adds the
appropriate literal or advance offset to the middle of the three
columns of the requested core.

[RunTime](TriAPX/RunTime.lean) first forms the nominal cell start.
For each preceding disk it adds the excess of its width over the
portion of the row it replaces. In the reverse traversal the preceding
indices are larger. The program applies the same reflection as the
geometric construction, subtracting both the offset and local width
from total duration when required. [TestStarts](TriAPX/TestStarts.lean)
computes all 49 main-row starts and the single start of every short row.

[DiskSites](TriAPX/DiskSites.lean) proves that the search over gates,
main tests and short checks exhausts all disks with their correct starts
and orientations. At one physical level the second component of the
catalog address uniquely determines the disk. [PlaceScan](TriAPX/PlaceScan.lean)
therefore answers a predicate at any given disk by checking the address
and predicate together at each potential occurrence. [FixedGap](TriAPX/FixedGap.lean)
uses this procedure to test the direction bit and locate the unique
start in the finite interval from zero through the insert finish. The
interval bound follows from the actual disk installation. Reflecting
the placement gives the last field of Program.Clock. Program.Drawing.write
works for every formula and matching inventory with the stated input
programs, including every palette. The decision case needs only the
formula tape.

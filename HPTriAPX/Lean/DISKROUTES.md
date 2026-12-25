# Assignments and disjoint disk paths

This proves the disk part of the positive drawing for the [one-level word](RAIL.md). Coordinates are relative to the wall midpoint with the supply sockets at height $-1$. The disks are indexed by the actual catalog of that word. No new word is generated for an assignment.

## Phases and cells

[ChosenPhase](TriAPX/ChosenPhase.lean) selects the first true literal. Its phase is twice its zero-based position. A false clause uses phase zero and omits the test of the first literal. The short rows always have phase zero. Auxiliary and advancing gates are right-aligned. A variable gate is right-aligned exactly for a true variable.

One grid step is $M/100$. In grid units the nominal gate bottom starts at offset $B=0$ for right placement and $B=-100$ for left placement, and ends at $B+100$. Let $d$ be the test shift less $100$ times the chosen phase. [CellMargins](TriAPX/CellMargins.lean) proves
\[
  d+1\le B \quad\text{or}\quad B+101\le d
\]
for every retained test. Indeed a literal at its selected phase is true, so its sign places it 25 units beyond the interval. Other phases differ by at least 200 grid units. The advancing offsets are between 104 and 196 in their block, and the short check has offset $-1$ at a right-aligned gate. A released literal instead lies between $B+25$ and $B+75$.

The test shift after phase correction lies between $-900$ and $500$. Distinct columns are separated by at least 10000 cells. Hence the outside inequality holds against **every** gate, using the test cell and gate endpoints in global grid indices. [RaiseCells](TriAPX/RaiseCells.lean) raises exactly the union of cells containing a retained test. If a released test shared one of them, the outside and inside inequalities at its own gate would conflict. [ReleaseSet](TriAPX/ReleaseSet.lean) maps failed clauses injectively to their first-literal disk identifiers. The number of releases is exactly the number of failures. No supply disk is released.

## Actual lattice paths

[AssignedDisks](TriAPX/AssignedDisks.lean) chooses the translation, displacement and half-turn. A gate at column $c$ has terminal midpoint $(c+M,-T)$ and displacement $a=0$ for a true bit or $a=M-w-2$ otherwise. Here $w$ is the width of the local patch. An upward test is centered horizontally at the chosen cell, with port height $y_i+b_i$ in a raised cell and $y_i$ in a low one. [DiskRuns](TriAPX/DiskRuns.lean) instantiates the [thin replacement](RELEASE.md) in the latter case. Both terminals and the exact step count agree with the full test.

For a low point of a gate the short patch is too high to contribute. Relative to the port midpoint the containing ball has center $(-a,-3K_*-M)$ and radius $M$. With $D=6(q+1)m+3m$, consider heights at most $-2M+D$. The horizontal and diagonal inequalities of the ball give
\[
 c-a \le x\le c+M-a+D+T+3K_* .
\]
[GateBand](TriAPX/GateBand.lean) proves $D+T+3K_*+w+2$ smaller than a quarter grid step. This includes the left placement's displacement error. Thus even the whole raised cell of half-width one quarter step misses the gate below that height, given the one-step margin proved above. Low runs at height at most $-2M-2T$ lie below all gates. [SupplyClear](TriAPX/SupplyClear.lean) checks both exclusions and proves pairwise separation of the large disks.

[PoseBox](TriAPX/PoseBox.lean) and [TestBox](TriAPX/TestBox.lean) show that the test paths touch the baseline only at their ports and extend less than one twentieth step to either side. A full path rises at most $2m+3K_*\le3m$ above the baseline, including its short patch. A release rises at most $T/2$. Different cells are disjoint by horizontal projection. In a shared cell, all tests use the same raised or low rule. Raised baselines are separated by at least $6m+T$ and low ones by at least $T$. Two different tests in a row have different cells because their common phase cancels. [TestClear](TriAPX/TestClear.lean) therefore excludes every intersection of distinct tests.

[DiskFamily](TriAPX/DiskFamily.lean) reindexes the paths by the generated disk catalog in near-to-far reading. Single.disjoint applies to every pair of distinct identifiers. Single.runLength checks each word length. Single.runAt proves pointwise agreement with the prescribed placed disk for every retained identifier, accounting for the orientation on even and odd rows.

## Cell crossings and approach intervals

[PolarDetours](TriAPX/PolarDetours.lean) constructs a path from $(l,y)$ to $(r,y)$ with even excess $e\ge0$. Starting at $s>l$ with $s+e\le r$, spend four steps going up, across, down, across for each two horizontal units. In local time $t$ the abscissa is $s+\lfloor t/2\rfloor$ and the height is $y+1$ precisely for residues 1 and 2 modulo 4. This covers the zero-excess case as well. Every adjacent step and injectivity are checked over the integers.

[PhaseApproach](TriAPX/PhaseApproach.lean) puts these runs in the two long approach intervals. The amounts for phase $p$ and budget $B$ are
\[
 pM+200p b_i,\qquad (B-p)M+200(B-p)b_i .
\]
Both are even and less than $5M$ for $0\le p\le B\le4$. The two stretches start at $-25M$ and $Z+5M$ respectively. The row feet leave room for both, including the horizontal offset at the foot of the diagonal lead. The sum of the lengths is independent of $p$.

For a cell centered at $c$ let $h=d_0/4$ and $\ell_i=h-10i$ where $d_0=M/100$. [CellGeometry](TriAPX/CellGeometry.lean) shows $d_0/5<\ell_i<h$. [CellArms](TriAPX/CellArms.lean) constructs both approaches from the exterior inward. For a high cell walk to distance $\ell_i$, climb $b_i$, then continue to distance $e_*$ (the port). For a low cell use the detours above at distances between $d_0/8$ and $d_0/5$, adding $b_i$ steps. In both cases the length of each arm is $h-e_*+b_i$.

[CellPlug](TriAPX/CellPlug.lean) joins these arms to a central path of length $\lambda$. The latter may extend beyond the port abscissas only above its own baseline and must stay within one twentieth step of the cell center. An arm that close is on the baseline, so the only intersection is the designated port. Reverse the right arm after joining. The complete path takes
\[
   2h+2b_i+(\lambda-2e_*)
\]
steps, with the central path beginning after $h-e_*+b_i$. A straight central path of length $2e_*$ covers empty cells.

[CellZone](TriAPX/CellZone.lean) proves strict vertical separation for high cells even on the legs. For $i<k$ one has $\ell_i>\ell_k$. At distances at least $\ell_i$ the lower row is still on its baseline. At smaller distances the upper row is already at or above its raised level, strictly above the entire lower crossing. Low cells use the separation by $T$ directly.

[AssignedCells](TriAPX/AssignedCells.lean) and [CellRuns](TriAPX/CellRuns.lean) compute each crossing from the row and grid indices. Single.crossDisjoint and Single.crossSupply verify both kinds of separation for the full crossings. Single.crossAt gives the exact time of every site on the central disk, including the endpoints of a thin replacement.

## Boundary

[The ordinary rows](ROWWALKS.md) join the crossings and leads. The positive proof still needs the turns and supply connectors, mutual clearance of all pieces, the third-sector assembly and traces, and the resulting score on the full word. Disjointness of the crossings and disks alone does not imply a lower bound on the optimum.

# Finite PP windows and opposite turns

[Fold.row_windows](FccHP/WindowsSync.lean) supplies a two-row window around every arm of every surviving center in an unrestricted fold. This is the matching part of [SYNC](../SYNC.md) and the PP-level gap count used in [SEVEN](../SEVEN.md). The [order proof](EXCURSION_PROOF.md) treats sections of whole strands.

## What the window means

Let $X_i=x+iv$, $Y_j=y+jv$ for axial direction $v$, with $x,y$ adjacent, and let $t(z)=z\cdot v$. A [Cut](FccHP/Cut.lean) on indices $l,\ldots,u$ supplies actual P tips at both rows and a PP partner for each, with normals $d,-d$ respectively. The partner is allowed to be outside the window. Every [PPBond](FccHP/AtGate.lean) is an actual backbone edge of two P tips. A tip has one H neighbor in the word, hence at most one P neighbor. Self-avoidance gives uniqueness at a physical site.

For any half-window $n$ with $n+18M+6\le \lfloor R/4\rfloor$, use the [synchronization theorem](SYNC_PROOF.md) with radius $n+20M$. This costs at most
\[
 (|E|+|F|+|\mathrm{programSeeds}|)(2(n+20M)+1)^3
\]
indices, with $E,F$ the same two strip comparison sets as before. For each piece incident to a surviving center, put $X_0$ at its P tip. The window covers $-n$ to $n$ on both sides. It does not require the endpoints to be through bonds.

If the selected arm is compulsory, the opposite candidate at $Y_0$ is supplied by its actual partner. If the arm is designated, the preceding physical marker has odd type by orientation and the parity of the guard. Use its compulsory bond. The [offset translation](FccHP/TranslatedPair.lean) reaches the specified tip and supplies an adjacent P in the opposite row even when the current row has no crossings. The axial reindexing costs at most $16M$ in the opposite chart, in addition to the dock's original column of magnitude at most $2M$. The [gate line theorem](FccHP/GateLine.lean) gives one opposite neighbor at each P along both rows. For [Local.pp](FccHP/PPAccess.lean), a forced mark belongs to a maximal piece, the H end is attached to a center, and the program at that center supplies a real PP bond. This gives the [window construction](FccHP/TurnWindow.lean).

## Excluding a third row

Keep one lower site fixed. Write $(r,s,t)$ and $(a,b,c)$ for two possible upper black bases in its contact coordinates. These need only be adjacent candidates for the same P. Each has a crest in the common inverted frame by the three-row slope test. Suppose $a<r$. Relative to the first upper base the other has row $r-a$ equal to one or two and height $t-c$ equal to zero or minus one. On both rows the crest height is minus one. At height zero this would be a black base on a white site. At minus one the sole opposite neighbor of the second P would force a drop immediately after this row. But the crest stays flat through row three. This proves $r\le a$. Interchange the two candidates to get equality.

Now the normal heights agree and the two possible columns differ by at most one. [Contact.unique_row](FccHP/SingleRow.lean) and [AtGate.candidates](FccHP/Candidates.lean) prove this without assuming a bond to either candidate. By [Matched.options](FccHP/AcrossRow.lean) the actual partner at $X_i$ is either an axial neighbor or some $Y_j$ with
\[
           -1\le t(y)-t(x)+2(j-i)\le1.
\]
This applies even if $j$ lies outside the window. The same test runs from above. Here $t(y)-t(x)$ is zero or $\pm1$.

## Matching turns

Write a turn by the smaller of its two consecutive indices. At nonzero skew the upper site at the midpoint of a lower turn has just the two lower endpoints as possible crossing partners. They already bond to each other. The upper site must turn. Its turn's midpoint differs from the lower one by one axial coordinate unit. There cannot be two upper turns this close to that lower midpoint because they would share an endpoint. [Cut.skew](FccHP/TurnMatch.lean) gives a unique such upper turn. The relation is symmetric, so the same argument in reverse returns the original pair in the interior.

At zero skew, crossing is possible only at the identical axial index. A lower turn on $i,i+1$ forces the upper site at $i$ to turn. Choose the upper turn containing that site. Its smaller index is $i$ or $i-1$. Conversely, from an upper turn on $j,j+1$ use the lower turn containing $j+1$. These choices are inverse by endpoint uniqueness. [AlignedTurns](FccHP/AlignedTurns.lean) proves existence and uniqueness in both directions. This convention accommodates a phase shift in a run with no bounding throughs. A chosen partner can extend by one position past the end of the window. Both matchings preserve order.

## Counting between throughs

If $X_i,Y_r$ and $X_j,Y_s$ are through bonds with $i<j$, the displacement inequality gives $r\le s$. Equality would reuse a P site. Thus $r<s$. If there is no through strictly between on both sides, every intermediate site turns, because any other crossing from that interval would have its partner strictly inside by the same order argument.

The two bounding throughs prohibit turns into either endpoint. Starting just after the first through, the remaining sites must pair consecutively. [Fold.tile](FccHP/TurnRun.lean) proves by induction that the turn starts have odd offset from the first through and that the number of intervening sites is even. The axial displacement bound makes the two interval lengths differ by at most one. Both lengths are odd, hence equal. [Cut.count](FccHP/GapCount.lean) gives one integer $m$ with $j-i=s-r=2m+1$ and both exact tiling rules. Therefore exactly $m$ pairs are deleted on each side.

## Independent checks

Run `python3 -B turn_windows.py` in the Lean directory. It enumerates 2,338 matching windows of widths one through nine with all three offsets, including 1,912 windows using exterior partners. It checks forward and inverse matching under the two conventions, order and 4,999 gaps. In 148 windows there are turns on both sides and no internal through. The independent script `python3 -B ../sync.py` tests 2,955 closed matchings through width thirteen as well as the contact offsets and clock. These finite checks complement the general Lean proof.

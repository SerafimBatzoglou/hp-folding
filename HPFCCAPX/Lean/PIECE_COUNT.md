# From a word to the strip count

This continues [the strip clock proof](STRIP_CLOCK.md). It proves the count starting at the P ends in [STRIPS, Section 5](../STRIPS.md). All arguments apply to an arbitrary self-avoiding fold. The seeds measure violations of the word conditions.

## The actual pieces

[Piece](FccHP/Piece.lean) starts at a P index having exactly one HP bond. Follow that bond along the word, in whichever direction it points. The interval has length $2m$ including both ends, with $0<m$, $k\le m$ and $2m\le M$. Every intervening bond alternates and the final H index also has exactly one HP bond. The interval is closed under HP bonds. At the ends this follows by uniqueness, and in the interior it follows from the two distinct neighbors already used. If two such intervals share a letter, closure along the intervening bonds gives inclusion in both directions. The unique P tip then determines the start, and the cardinality determines $m$. Hence the two pieces are identical.

[Complete](FccHP/Complete.lean) asks that a marked letter belong to such an interval. The set pieceSeeds adds failures of this test to faceSeeds. The proof needs H tips attached to centers, already checked by faceSeeds. It does not need to check that a P tip has another P on its other side. In particular this formulation also allows an exposed P tip at a word end. Fold.center_bounded extends the earlier normalized patch to a patch in which each marked index has a complete piece.

## Both neighboring markers exist

Take the upper black boundary site at row $z$ and axial index zero with margin $M+4$. Its opposite white neighbor and zero local loss guarantee a marked edge. Follow the rest of its piece towards the H tip, possibly taking zero steps if already there. [Panel.to_finish](FccHP/Finish.lean) places this tip on the same face within $M-1$ rows. Its attached center is at most one row farther. Thus a marker lies within $M$ rows of $z$.

If the starting row is a marker and has margin $2M+5$, apply this result at distances $M+1$ on both sides. The nearest markers on those sides exist and each gap is at most $2M+1$. [Fold.bounded_patch](FccHP/Density.lean) applies this at the central row of every surviving center. It uses precisely the earlier exceptional set bound with pieceSeeds in place of faceSeeds.

## A window at two successive markers

In [Corridor](FccHP/Stray.lean) the rows $z<t$ are successive markers. Both have more than $M+5$ rows of margin. The axial interval $[L,U]$ is nonempty and has more than $M+3$ positions of margin on each side. Set $J=U-L+1$ and $D=2(t-z)$. On top the P tips start at $t$ and the desired H row is $z+1$. On the bottom the P tips start at $z$ and the desired H row is $t-1$.

Each starting P tip gives one complete piece. By confinement its H end lies on that face inside the row interval of the strip. The H end has axial index between $L-M$ and $U+M$. Its center has index between $L-M-1$ and $U+M+1$. The center lies on a marker at most one row from the H end. There are no markers strictly between $z$ and $t$, and isolation excludes markers just outside. Hence the center belongs to one of the two enlarged middle segments at $z,t$.

For either segment we already know the mandatory upper and lower H positions, with a residual set of size two. Inside the strip, the upper mandatory positions can only be on $z+1$ and the lower ones only on $t-1$. A black site of one face cannot equal a black site on the other face since the height difference is positive. Thus any miss must land in the union of the two residual sets. Different pieces have different final H sites. This bounds the number of misses by four. [Crossing](FccHP/Crossing.lean) checks both directions.

## Capacity and total excess

Write $r_0$ for the starting row. At any visited row $r$ and axial index $v$, [the travel estimate](FccHP/Travel.lean) gives
\[
   2L+r_0-M\le 2v+r\le 2U+r_0+M .
\]
An interval containing all such $v$ is
\[
  [L+\lfloor(r_0-r-M)/2\rfloor,\ U+\lfloor(r_0-r-M)/2\rfloor+M].
\]
It contains $J+M$ indices. There are two sites per index and $t-z$ rows. [Band](FccHP/Band.lean) and [Family](FccHP/Family.lean) therefore bound the sum of lengths by $D(J+M)$, since all pieces are disjoint and the fold is injective.

Let $A$ be the set of spanning pieces. Each has length at least $D$ by the clock. Subtracting $D|A|$ from the sum over $A$ gives
\[
  \sum_{b\in A} (|b|-D)\le D(J+M)-D|A|\le D(M+4).
\]
Every overlong piece contributes at least one. Thus at least $J-D(M+4)-4$ pieces cross at minimum length, and each uses one normal pair on every row by the equality theorem. The bound improves the manuscript's $D(M+6)$ by retaining the axial parity and avoiding endpoint rounding losses. If $J\ge 5$ then some piece spans, so $D\le M$. These are [Panel.Census](FccHP/Census.lean) and the [two window theorems](FccHP/Windows.lean).

This argument starts at the P tips. The [length proof](LENGTH_PROOF.md) converts it to a count at the incident H tips and averages that count over all centers.

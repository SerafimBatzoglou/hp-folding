# Length comparison and averaging over the whole fold

[Fold.length_theorem](FccHP/Length.lean) is the global existence and counting conclusion of [STRIPS](../STRIPS.md). It applies to every word and every fold in the model, using the seed test in [the piece count](PIECE_COUNT.md). It gives a local chart for each surviving center. The [common chart comparison](COMMON_CLOCK.md) transfers it to other charts sharing the same middle.

## Recovering the H ends

On a strip of width $D/2$ use the window of $J'$ consecutive starting P ends. At least $J'-D(M+4)-4$ pieces reach the opposite row at the minimum length $D$. Their H ends are distinct by maximality of the alternating intervals. If the starting axial indices lie in $[L,U]$, travel bounds put every arrival in $[L-M,U+M]$. At most $2M$ arrivals are lost at the edges. Therefore the original interval on the H side has at most
\[
                   D(M+4)+4+2M
\]
sites lacking such a piece. [Return](FccHP/Return.lean) proves this by finite set subtraction. [Traversal](FccHP/Traversal.lean) recovers each successful interval, the actual starting and final word indices, and the paired-site description at every step.

Take three successive markers $y<z<t$ and the segment $[L,U]$ on the middle row at $z$. Use the bottom window from $y$ and the top window from $t$. With at least five positions both $2(z-y)$ and $2(t-z)$ are at most $M$. The two missing sets and the two possible residual H sites from [the segment count](STRIP_CLOCK.md) therefore exclude at most
\[
    C(M) = 2\big(M(M+4)+4+2M\big)+2 = 2M^2+12M+10
\]
H ends. A middle with a failed arm uses at least one such end. Choosing one per failed middle is injective because two regular middles never share a tip. This checks [the tip count](FccHP/TipCount.lean) and [the center count](FccHP/CenterCount.lean).

## What the clock determines

Each of the two arms of a successful middle is either a lower traversal from marker $y$ of length $2(z-y)$ or an upper traversal from marker $t$ of length $2(t-z)$. The word indices are those of the actual two bonded neighbors. If two complete pieces have the same H tip, uniqueness identifies them. Thus every interpretation of either arm as a complete piece has the indicated length.

The word predicate Unequal tests that complete pieces at distinct incident H tips have distinct lengths. Under this test the two arms cannot both take the same alternative. [TwoArms](FccHP/TwoArms.lean) recovers an unordered pair of intervals, one on each face. There is no assertion about which arm occurs first in the word. Without this test the proof allows both traversals on one face.

## Averaging

Use a patch with half-width $N$ and an integer $J\ge1$ such that $3M+7\le N$ and $2J+M+4\le N$. The local count applies to the $4J+1$ positions from $-2J$ through $2J$ on the central marker, since the nearest markers on either side are within $2M+1$. [Clocked](FccHP/Clocked.lean) means that the center has the conclusion above in **some** such patch with the same central marker row, within $2J$ axial steps of the patch origin. This leaves the required margins when the center is away from the exact origin.

First discard the exception set $E$ of the local patch construction, with the enlarged seed set. Let $F$ be the remaining centers lacking any such clock witness. A sender in $F$ has a bounded patch centered at its own site $x$. For an available axial direction $v$, send to the pairs
\[
                  (x+jv,v),\qquad -J\le j\le J.
\]
The central marker consists of H sites, so these recipients are all in the set of $12h$ pairs of a black site and an FCC direction. The relation includes every eligible direction. Each sender has at least $2J+1$ distinct recipients.

At one recipient choose any one sender and its chart. Every other sender at that same recipient differs by at most $2J$ steps along the same axis, so is on the chosen chart's central segment. Any success there would give a clock witness for that sender, contrary to its membership in $F$. The local bound on failures gives at most $C(M)$ senders. This argument needs no assumption of equal charts and no global choice of coordinates. [Average](FccHP/Average.lean) double-counts this finite relation.

## Exact statement of the error bounds

For the manuscript scales $10^4\le 2k\le M$, $R\ge10^8 M$, $T\ge100R$, take $N=\lfloor R/4\rfloor$, $J=\lfloor R/1000\rfloor$. Write $\Delta$ for the incidence deficit and $S$ for pieceSeeds. The two sets satisfy
\[
\begin{aligned}
 |E|(T+1)&\le (\Delta+|S|)(2R+200T+211)^3(T+1)
                +288h(24R+13)(2R+1)^3,\\
 |F|(2J+1)&\le 12h C(M).
\end{aligned}
\]
Every center outside $E\cup F$ is Clocked. The additional error here is $O(M^2h/R)$, within the allowance in the manuscript. The more general Fold.strip_length allows other scales and any superset of the specified word seeds. The [word compiler](WORD_PROOF.md) bounds the size of these seeds.

# Four signed squares

This is the integer version of the first part of Section 4 of the [review](../REVIEW_APX.md). Throughout, a face is named by its lower left corner. This fixes the one-unit asymmetry when reversing an axis.

## Rounding and the common origin

Let $K=10^{40}(m+1)^{20}$, $D=118N$, and let $w=10000D(g+1)^2$ for $g$ mobile groups. The geometric hypotheses in Plan.Scaled are $Z\ge100K^2w$ and $Z\le 2r_j\le44Z$ on the mobile list. For any activation width $z$ (including $25Z$ and $75Z$ on the rails), or for the wall width $S$, use the integer margin $d=\lfloor z/(4K)\rfloor$. Then
\[
  4Kd\le z\le 5Kd,\qquad d\ge 20Kw,\qquad d^2\ge4wz .
\]
Indeed $d\ge4$ already absorbs the rounding loss in the upper bound on $z$. The other two follow by multiplication. The actual allowances $e$ satisfy $5e\le6w$. Consequently $e(2z+2d+e)+2<d^2$, using $2z+2d+e\le3z$. The [trim lemma](DENSITY.md) now gives both spans strictly between $z-d$ and $z+d$ and fills the box trimmed by $2d$. We also have $400d\le z$ and $D+3\le d$.

On the central row of group $j$, take the origin at the H immediately after movement slot $29+33j$. This is a literal word time, independent of which activation and which half is being read. Each activation is strictly between slots $29+33j$ and $43+33j$ in **column interval order**, even when read on the inner row and compared with movements on the central row. This uses the retained gap's strict slot comparison applied to the two actual movement holders. The central attachment, with both endpoints, therefore occurs between the first H after the first slot and the last H before the second. Every intervening central spacer has length 118 by the schedule. There are at most $N$ such steps between ranks. Every site of the attachment is reached in $0$ to $D$ unit steps from the origin. Its first endpoint is on the contact rail of its own boundary, so the corresponding box meets the closed square of radius $D$ about the origin. These claims are Trigger.attachment and Trigger.placed.

## Matching cells to signs

Index the four cells by the two slots $31+33j,33+33j$ and the two halves, using the holder of the inner spacer in each case. For equal lists, if two holders have the same ordinal then strict slot isolation forces equal slot numbers. Those numbers recover both the group and the choice of slot. Thus different labels have different ordinal or different half. The [disjointness theorem](SEPARATION.md) handles each case, as well as pairs in different lists. This needs no assumption on the groups between the two. Cluster.wall and Cluster.strip also give wall exclusion and mobile containment for the union.

Translate the origin to zero. On either axis the trimmed interval contains $4d$ or $-4d$. Indeed the untrimmed interval meets $[-d,d]$ and has length greater than $z-d$ with $z\ge400d$. Choose one such sign per coordinate and per cell. The four resulting pairs must differ, since a repeated pair gives a face in two regions. They form a permutation of the four possibilities. No cell's trim can contain any second test point.

Orient the coordinates of one cell by its signs. Its outer box extends no farther than $6d$ backwards in each coordinate. Otherwise the opposite test value on that axis is in the trim, giving a second test point. Its forward end then extends beyond $z-7d$. Each axis contains all signed distances $[4d,z-10d]$ in the trim. These inequalities allow the strict upper endpoint in the face convention even on reversed axes. Cluster.placement retains the permutation, outer boxes and clean-slice budgets. Cluster.four gives all four signed squares in the union, and Placement.clear gives their stronger four-face conclusion.

## Separation with unequal radii

Take two distinct retained groups. Write $z\ge w'$ for their two widths, $d,e$ for their respective margins. Then $z\le75w'$. Let $L=4d$, $R=z-10d$, $l=4e$, $r=w'-10e$. The width bounds give $L\le r$ and $L+2l\le R$. Translate and, if necessary, reflect an axis to give nonnegative displacement $t$ of the smaller group. Suppose $t\le R+r$.

* When $t+l\le R$, the integer $\max(L,t+l)$ belongs to both $[L,R]$ and $[t+l,t+r]$.
* Otherwise $t\ge L+l$, so $\max(L,t-r)$ belongs to both $[L,R]$ and $[t-r,t-l]$.

If both displacements were this small, independently combining the choices on the two axes would give a common face. Thus the maximum-norm distance is strictly greater than $z+w'-10(d+e)$. Since $4Kd\le z$ and $4Ke\le w'$, it is strictly greater than $(1-5/(2K))(z+w')$. Cluster.relative states the result with the denominator cleared. The bound is stronger than the $1-5/K$ factor used by the manuscript. The sanity checks exercise ratio 75 at the outer endpoint and one unit beyond it.

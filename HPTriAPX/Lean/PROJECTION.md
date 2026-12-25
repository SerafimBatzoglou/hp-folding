# A shorter sum for Section 3, equation (3.1)

**Verified for rational width and vertex endpoints.** Circuit.central_arcs proves both versions of (3.1) at once. Stops.sharp_projection improves the denominator to $(1-6\alpha)R$. The application in Section 5 uses $\alpha=1/100$. The argument below replaces the final three variation accounts in the manuscript. It makes no assumption on the location of a true maximum.

## Telescoping across the six sides

Take the six oriented side steps $e_i$ in traversal order, with indices cyclic. Let $h_i$ be the unique signed axial form taking value one on both $e_i$ and $e_{i+1}$. Consecutive sides of a regular lattice hexagon have exactly one such common form. Then
$$
 2 L_i=h_{i-1}+h_i,\qquad f_i=h_{i-1}-h_i ,
$$
where $L_i$ is the projection in (3.1) and $f_i$ is the outward signed support on side $i$. For example, on the top side directed to the right one has $h_{i-1}=x$, $h_i=x-y$ and $f_i=y$. Both orientations give the same outward support for a fixed side, since reversal exchanges the two incident forms and negates them. The six $f_i$ are the six distinct signed axial forms.

Suppose actual vertices $a_i,b_i$ bracket the selected part of each side, in cyclic order $a_i,b_i,a_{i+1}$. Let $A_i$ denote the length from $a_i$ to $b_i$ and $B_i$ the length from $b_i$ to $a_{i+1}$. For every collection of step-disjoint subarcs between $a_i,b_i$, the total projection loss is at most $A_i-L_i(b_i-a_i)$ by nonnegativity of each individual step loss. Every connector has $B_i\ge h_i(a_{i+1}-b_i)$ by the axial unit bound. Hence twice the total selected projection loss is bounded by
$$
 2P-\sum_i\left[(h_{i-1}+h_i)(b_i-a_i)+2h_i(a_{i+1}-b_i)\right]
 =2P-\sum_i[f_i(a_i)+f_i(b_i)].
$$
The equality is just the reindexing of the $a_{i+1}$ terms. If $Y_i$ is the maximum of $f_i$ on the disk, then $\sum_i Y_i=S$ because opposite signed maxima sum to the corresponding width. Writing $\delta$ for the two drops from each maximum gives the bound
$$
 2(P-S)+\sum_{\rm twelve\ ends}\delta .
$$
This recovers the exact projection estimate upon substitution of the missing-site bound on the drops.

## Integer form of the bands

Write $\alpha=A/Q$ with $0<A$, $100A\le Q$. Let $w=\lfloor AR/Q\rfloor$. The hypotheses give $10^6d\le w$ and $100w\le R$. The integer columns for the two ends are
$$
 [w,\lfloor R/2\rfloor-2w],\qquad
 [R-\lfloor R/2\rfloor+2w,R-w].
$$
Each contains $c=\lfloor R/2\rfloor-3w+1$ columns, so $c>4d$ and $2Qc\ge (Q-6A)R$. The rounding here is deliberate. Rounding the band margin down retains a large separation from the central interval and improves the column bound.

Write $v,v'$ for the unit corner rays at the initial and terminal corners of the side. In coordinates relative to the center, the site of column $x$ and height $y$ is
$$
 (y-x)v+xv'.
$$
The support coordinate is exactly $y$ and a second signed axial form gives $x$. Both identities follow by evaluating the forms on the two neighboring rays. Thus column and height specify distinct sites. Let $Y$ be the maximum support relative to the center, so $R-16d\le Y\le R+16d$. Use the layers $y=Y-k$ for $0\le k\le d$. In this range $0\le x\le y$. Every other signed axial form takes value at most one on each ray and at most zero on at least one ray. Hence its value is at most $\max(x,y-x)\le R-10000d$. The active form takes value at least $R-17d$. All these sites are in the tight box, and the active form uniquely identifies the side. The two column intervals on one side are disjoint. This proves disjointness of all twelve bands.

## Charging and locating endpoints

Each band has $c(d+1)>4d^2$ sites. At most $4d^2$ are missing from the whole box. Take a covered site of minimum drop $k$ in each band. It is on the rim. Otherwise its neighbor in direction $v$ would still be covered, in the same column with drop $k-1$. A negative drop would violate the support bound and a nonnegative one contradicts minimality. All $ck$ sites above that layer in the band are missing. Charging these distinct sites across the twelve bands gives
$$
 (Q-6A)R\sum k\le 2QM .
$$

Locate a chosen rim vertex on its actual part, with elapsed time $t$. By Stops.track the vertex is within $1441d$ of the ideal side at time $t$. In particular that side's support is at least $R-1441d$. The bounds on every other form force this to be the intended side. Its column then satisfies $|t-x|\le1441d$. Therefore $2t<R-3w$ in the earlier band and $2t>R+3w$ in the later band.

For an actual part of length $p$, the closed central interval under linear rescaling is exactly the condition $|2t-p|Q\le 2Ap$. This implies $R-3w\le2t\le R+3w$ by $R-240d\le p\le R+1201d$ and $w\ge10^6d$. Thus the bracket contains every requested interval. The witnesses are fixed before choosing the width or the family. The interval of steps of an arc with endpoints $a,b$ is the half-open integer interval $[a,b)$, so touching at a vertex is allowed.

Combining with the telescoping identity proves the stronger estimate. The projection onto a side is bounded above by the lattice norm, so the distance loss is at most the projection loss. To recover the manuscript denominator when the loss minus $P-S$ is negative, use nonnegativity of $M$ directly. When it is nonnegative, replace $Q-6A$ by the smaller positive $Q-8A$. Both arguments are in Lean.

## Fine registration for the central hundredth

Section 5 needs the error in displacement between two points of a central interval. The following stronger bound holds for every side of every cycle satisfying Section 3. It does not yet place the particular roof interval of the reduction on one of these sides.

Keep the correlation between width and omissions. For $6R-4E<S\le 6R+E$ the error term in the expanded area formula satisfies
$$
 (S-6R)^2+6S+12\le4ER .
$$
Indeed the left side is at most $16E^2+36R+6E+12$. Use $E\ge10$ and $R\ge1000E$. Substituting in the exact area identity, dropping the nonnegative imbalance corrections and subtracting the disk lower bound $3R^2-ER$ gives
$$
 3M\le (3(S-6R)+4E)R .
$$
This is Hex.Dense.joint. In particular, loss from a smaller width sum cannot be combined with the entire missing-site budget.

The scale implies $R\ge5\cdot 10^8 d$, so $1/100$ is an admissible width. If $L$ is the total ordinary projection loss, the improved denominator gives
$$
 0.94 L \le 0.94(P-S)+M/R
 \le (P-6R)+4E/3-0.06(P-S)
 \le 7E/3 < 0.94\cdot 2.5E.
$$
Thus the doubled loss is below $5E$, by Stops.central_price. For a unit step $z$ and intended step $e$, the six-direction table gives
$$
 [z\ne e]\le 2-2L_e(z),\qquad
 \|z-e\|\le 2-2L_e(z).
$$
Summing shows that fewer than $5E$ steps disagree with the ideal direction. By the triangle inequality, the displacement error between **any** two central lattice times on a single part is below $5E$, in either order. These are Stops.wrong_count and Stops.register. The corresponding bounds in the manuscript are $20E$ and $40E$.

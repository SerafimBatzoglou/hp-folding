# From a small score deficit to three pinned cycles

This is the soundness implication of Sections 4 and 5 through pinning the three large centers. Lean verifies it in GuardPair, Frame, ForcedDisk, Shortcut, Roof and Pin. All bounds on word intervals are stated independently of the positions a fold assigns them. It remains to construct the reduction word and prove the bounds for its actual intervals.

## What is given

The binary word has isolated H letters, polar ends, odd H block sizes and long tails as in [the page proof](PAGES.md). Let $k$ be a lower bound on each designated periodic bank's marker count. The deficit in Lean is the doubled deficit
$$
 D=4h-2S-r ,
$$
where $S$ is the contact score, $h$ counts H letters and $r$ counts alternating blocks. Assume $22D<k$. In the manuscript notation this is $44\Delta<k$.

Approx.guard_budget supplies this strict inequality for a fold of ratio $1+a/b$ from any witness fold with doubled deficit $D_0$ and
$$
 22(bD_0+4ah)<bk.
$$
It uses the upper bound and the inequality $bD\le bD_0+4ah$. There is no assumption that the witness attains the optimum. Other applications may instead work with the deficit directly.

A guard pair specifies one periodic bank, its mate's marker set, and two disjoint closed index intervals in the word, called front and rear. They must contain **all the H indices** of the respective marker blocks. The reservation property says that any marker with the same block size as one in the front bank lies in one of the two sets. This is a check on the word. For the reverse visit no second periodicity assumption is needed.

Bank.guard yields an actual contact from the deterministic scan, with one block root in each set. The roots determine the blocks containing the respective endpoints. The interval order forces the earlier endpoint into the front interval and the later into the rear one. Thus GuardPair.force places the two actual contact endpoints. This detail matters for perimeter and approach estimates.

## One large disk

Take pairs $A,B$. In the direct case their front and rear intervals alternate in the order $A,B,\bar A,\bar B$. In the nested case the order is $A,B,\bar B,\bar A$ and there are two more designated pairs $C,D$ with the three interleavings $C,A$, $C,D$, $D,B$. The word of Section 4 has these three interleavings. The direct case serves Section 5. In either case the [page argument](PAGES.md) gives contacts $a,b$ on opposite pages, selected in the actual fold.

Write $\ell(T),h(T)$ for the least and greatest indices of a designated interval. Set
$$
 x=\ell(A),\qquad y=h(B),\qquad
 u=\min(\ell(\bar A),\ell(\bar B)),\qquad v=\max(h(\bar A),h(\bar B)).
$$
Only these bounds are used to estimate the size of the circuit supplied by ContactPair.circuit. Its first piece has at most $y-x$ backbone steps. Its second piece has at most $v-u$ such steps. There are two contact steps. All word indices strictly between $y$ and $u$ lie strictly inside this circuit. Hence the circuit has perimeter at most $(y-x)+(v-u)+2$ and at least $u-y-1$ distinct open lattice sites. Frame.Captured.holds gives the actual inclusion of the interval's image, and Frame.Captured.large counts sites. The two long portions of the unit have different roles. The perimeter includes any long run in the second boundary piece, while the lower bound counts the middle of the word omitted from the boundary.

Frame.Sized requires the displayed perimeter cap to be at most $6R+E$, and the interior lower bound to be at least $3R^2-ER$, with $E\ge10$ and $R\ge10^{18}E$. Under these numerical assumptions Frame.forced_disk proves that the open sites contain the radius-$(R-10000d)$ ball, and the closed disk is inside the radius-$(R+16d)$ ball, for $d=\lceil\sqrt{ER}\rceil$. On each of the six parts it gives relative position error less than $5E$ between any two central lattice times at width $1/100$, by [the projection proof](PROJECTION.md).

## Reaching the three cycles

Let the three units be numbered $0,1,2$ in backbone order. Their two-piece boundary ranges $[x_i,v_i]$ are separated. The extra pair $T=P_*$ has its front between the second and third ranges and its rear between $\bar A_2$ and $\bar B_2$. Choose a starting index $j$ at or before $x_0$ and write $p$ for its position. Each contact jump lands on a vertex of the relevant boundary. In particular the rear $T$ endpoint lies between the two rear contacts of unit 2, so it belongs to the second piece even though the front $T$ endpoint is outside the entire third range.

The budget is the sum of the following three upper bounds on travel costs.
$$
 h(A_0)-j+1,\qquad
 h(A_1)-\ell(\bar A_0)+1,\qquad
 h(T)-\ell(\bar A_1)+1.
$$
Follow the backbone forward to the selected front $A_0$ contact and jump one step to its rear endpoint. Repeat with $A_1$ and then $T$. In each term the starting index is bounded below by the indicated earlier endpoint and the destination before jumping is bounded above by the front interval's last position. The two later terms are nonnegative, so the sum also bounds each earlier arrival. The proof gives an upper bound on lattice distance by repeated use of the triangle inequality. It never adds the long backbone run from $T$ to $A_2$.

Roof.Sized requires this sum to be at most $E$ and all three frame size conditions to hold. Roof.pin chooses three captured contact pairs and the extra patch link. The latter reaches a vertex of the third rim within distance $E$ of $p$. The closed disks are disjoint by the separated-interval result. Apply Attached.three with $b=E+10000d$, noting that $100b<R$ follows from the scale. The centers $o_i$ satisfy
$$
 \|o_i-p-Rv_i^*\|\le 8b
$$
for three different, pairwise nonadjacent lattice directions $v_i^*$. These are the alternate corners of the unit hexagon. This conclusion is for every fold meeting the score condition. No spatial constraints are imposed on the input.

## Verification boundary

The statement uses word data. It does not presume that a captured circuit exists, that the three rims have short access paths, or that the chosen directions alternate. Lean constructs and proves those conclusions. The premises still to be supplied by the explicit reduction include the bank intervals, the reservation and periodicity checks, all word lengths, the tails and the witness score.

## Locating the patch on the cycle

Let $q$ be the third circuit's time of the lower patch vertex $z$, and let $i$ be the corner stop whose direction is opposite the third pinned center direction. Its ideal position is within $8b+E$ of $z$. Use Stops.locate to place $q$ on a part $j$ at time $t$. The estimate Stops.track puts $z$ within $1441d$ of the point at parameter $t$ on the supporting line of ideal side $j$.

The outward axial coordinate of side $j$ is $R$ on the whole line, including parameters slightly past the endpoint. It is nonpositive at every nonincident corner. Thus a nonincident corner cannot be within $8b+E$ of $z$, since $8b+E+1441d<R$. This proves $i=j$ or $i=j+1$. The column coordinate of that corner is respectively $0$ or $R$. Each column coordinate changes by at most lattice distance. Therefore
$$
 |t|\le8b+E+1441d\quad\text{or}\quad
 |t-R|\le8b+E+1441d
$$
in the respective cases. Set $\tau=t$ in the first case and $\tau=t-p_j$ in the second, where $p_j$ is the actual length of the part. Since $R-240d\le p_j\le R+1201d$, we obtain $|\tau|\le85000d$. Stops.corner_shift proves that for every integer $x$, sampling the circuit at $q+x$ is the same as sampling it at $\mathrm{time}(i)+\tau+x$. Both the wrap at index zero and the end of the sixth part are included.

## Transferring the roof interval

The closed interval of elapsed times $|x-R/2|\le R/1000$ has the integer test $500|2x-R|\le R$. On the forward traversal, $\tau+x$ lies in $[0,p_i]$ and satisfies $100|2(\tau+x)-p_i|\le2p_i$. On the backward traversal the corresponding time is $p_{i-1}+\tau-x$ on the preceding part. The same inequalities hold with that part's length. These follow from the gap bounds, $|\tau|\le85000d$, and $R\ge 500000000d$. Both are exactly the needed central tests. Thus the relative position error on either window is below $5E$.

The word order itself fixes the direction of travel. For the interleaved contacts $a,b,a',b'$ the return piece goes from $b'$ down to $a'$. If the lower patch has word index $j$ then the circuit index is $q=b-a+1+b'-j$. At a word position $n$ between $a'$ and $j$, the forward elapsed time is $j-n$. Across the closing contact, at $a\le n\le b$, the time is $j-a'+1+n-a$. ContactPair.to_return and ContactPair.to_front prove these equalities on actual samples. Roof.phase and Roof.fine hold for every captured choice of links and the corresponding lower patch, without giving the decoder any corner or center as input.

## Decoding the coordinates from four samples

Circuit.roofMap uses only the circuit, the lower patch time and the numbers $R,E$. Let $m=\lfloor R/2\rfloor$. Sample the circuit in the forward direction at elapsed times $m,m+20E$ and take the difference. Repeat in the backward direction. The scale puts all four samples in the proved windows. Each difference is within $5E$ of $20E$ times the respective outgoing unit direction. Replace each coordinate by $1$ above $10E$, by $-1$ below $-10E$, and by zero otherwise. The norm controls both coordinate errors, so the rounded vectors are the exact directions $a,b$.

Let $v$ be the unit ray to the patch corner, and $v'$ the ray to the corner at the end of the forward side. The two neighbors of $v$ on the unit hexagon sum to $v$, so $v=-(a+b)$ and $v'=-b$. Stops.Shift.read_exact proves both identities for the recovered rays in all twelve orientations. In coordinates in which $v$ is $(0,1)$ and $v'$ is $(1,1)$ the forward step is $(1,0)$. The linear map is precisely the column and row functionals of the band proof. It preserves the lattice norm and is invertible over the integers, with inverse $(x,y)\mapsto(y-x)v+xv'$. Translate so the actual sample at elapsed time $m$ maps to $(m,0)$. For each integer $t$ in the window the registered point is then within $5E$ of $(t,0)$. No trial choices of reflection or estimated disk centers are needed.

## The height of the entire disk in the central strip

Write $X,Y$ for registered coordinates and $x,y$ for column and row relative to the original center. The midpoint sample has $y_m\ge R-1441d$ and $|x_m-(m+\tau)|\le1441d$. Consider a rim site with $5000|X-m|\le R$ and $Y\ge0$. Since $X-m=x-x_m$ and $Y=y-y_m$, the site satisfies
$$
 R/3\le x\le 2R/3,\qquad R-1441d\le y\le R+16d .
$$
The upper bound uses the outer ball. Every other signed support coordinate is at most $\max(x,y-x)<R-1441d$. But the support of the actual part containing this vertex is at least $R-1441d$ by tracking. Thus it belongs to the intended part. Its time $t$ on that part differs from $x$ by at most $1441d$. The elapsed time $t-\tau$ differs from $m$ by at most $R/5000+2882d$, inside the roof window even with the rounding of $m$. The registration estimate therefore puts its height strictly below $5E$.

In each occupied column, a site of greatest registered height must be on the rim. Otherwise moving by $v$ gives an enclosed site in the same column one unit higher. This proves the bound for all disk sites in the closed central strip, also when the highest site is below zero. Roof.registered proves this simultaneously with the isometry and the sampled position bound. The manuscript uses $50E$ for the disk. The result here concerns integer lattice sites. The anchor timing checks still need the actual word construction.

## Deterministic selection and wall positions

GuardPair.pool filters the actual scan using the front and rear interval bounds. It has at most $|w|^2$ elements. At small deficit it is nonempty by GuardPair.force. Select the contact minimizing the rank $i|w|+j$ for indices $i,j$ of the contact. This is lexicographic order, since $0\le j<|w|$, and the minimum has a unique preimage. The choice is implemented by a finite minimum and unique selection. Frame.pick uses the selected contacts for $A,B$. The page result applies to every such choice, including the case where two other pairs were used to force opposite pages.

Roof.recover returns none precisely when $k\le 22D$ with $D$ the doubled deficit. On success it returns the three contact pairs and the selected patch contact. Roof.recover_spec proves the geometric conclusions on these data. Roof.approximate gives success from the witness budget at the start of this note. The finite operations are executable. A running-time proof in the eventual machine model is still needed.

For the wall timing estimates let the target abscissa be $x$ with $10000|x-m|\le R$. Use the word differences of the preceding section to compute the elapsed time $t$ of a given H on the wall. Allow $|t-x|\le 5E$, including the position within its own strip. This places $t$ in the proved roof window. Hence its registered site is within $10E$ of $(x,0)$ in lattice norm. The other endpoint of any incident contact is within $10E+1$, since the readout is an isometry. If two target abscissas differ by at least $200E$ their marker sites cannot touch, by the triangle inequality. These are RoofData.wall_location, RoofData.mate_location and RoofData.cannot_touch.

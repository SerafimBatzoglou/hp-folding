# Comparing fronts by reversible steps

This is the argument checked in [Fronts.lean](FccHP/Fronts.lean) and its imports. It proves the alignment result of [FRONTS](../FRONTS.md) using Cartesian boxes throughout. It gives explicit constants and replaces one comparison of overlapping charts by an injection.

Let $h$ be the number of H letters, $D$ the number of sites with positive local loss, and $B_r(x)$ the Cartesian maximum-norm box. For $6(R+1)\le T$ there is a single exceptional set $E$ with
\[
 |E|(T+1)\ \le\
 D(200T+211)^3(T+1)+288h(12R+13).
\]
At every black site $x\notin E$ with one or five opposite neighbors, every mixed component meeting $B_R(x)$ admits a uniform pairing by the same direction up to sign. Each nearby black boundary point has a chart of depth $T$ with the same axial direction. The pairing is uniform along arbitrary mixed paths in $B_{4T+4}(x)$. In the manuscript's four coordinates, taking twice the desired radius for $R$ covers the desired inner box.

## A step and its inverse

Black means occupied by H. All other sites, including unoccupied sites, are white. First throw out every site within $25(4T+4)+5$ of a defect, which gives the first term above. For a surviving bend let $d$ point from its black end $x$ to its white end $x+d$. Exactly one of these ends has a single opposite neighbor. The uniform pairing given by the [interface theorem](FccHP/Interface.lean) must use $d$ because it has no choice at that end.

Fix any $p$ with both $p$ and $p-d$ FCC steps. From a black point $z$ on this component move to
\[
 H_p(z)=\begin{cases}
 z+p&\text{if }z+p\text{ is black},\\
 z+p-d&\text{if }z+p\text{ is white}.
 \end{cases}
\]
In the first case the mixed path goes via $z+d$. In the second it goes via $z+p$, whose black partner is $z+p-d$. For the reverse step use $d-p$. Its test point is $z+d$ in the first case and $z$ in the second. Thus $H_{d-p}(H_p(z))=z$. This part only requires the original pair to be black and white.

Write a bit for each step, true in the first case and false in the second. If the arrival is a bend with normal $d$, the next bit flips. Indeed, the test points for the reverse and forward steps at that bend are common neighbors of its two endpoints. They must have the same color since one endpoint has a single opposite neighbor. The reverse test has the opposite color from the previous forward test. See [Trace.lean](FccHP/Trace.lean).

## The injection

Set $K=6(R+1)$. Call a bend rich if every allowed $p$ has at least $K$ occurrences of each bit in its first $T$ steps. Fix $d,p$ and a bit occurring fewer than $K$ times. From every such sender charge all prefixes of lengths $0$ through $T$. For a prefix of length $j$, record its black endpoint together with the number of bends with normal $d$ among its $j+1$ visited points, counting the start.

For each interior bend at least one of the two incident bits is the scarce bit. Counting both endpoints separately gives rank at most $2(K-1)+2=2K$. The record recovers the sender and the length. If both lengths are positive, reverse one step and subtract the same last-site contribution from both ranks. If one length is zero and the other positive, the shared endpoint is a bend, so the latter rank counts at least the initial and final visits and cannot equal one.

Thus at most $h(2K+1)$ records are used per choice of $d,p$ and bit. Even allowing all $12^2\cdot2$ choices gives the second term above. The injection works without excluding repeated points or assuming two charts were chosen compatibly. See [Rank.lean](FccHP/Rank.lean) and [Scarcity.lean](FccHP/Scarcity.lean).

## Intersection with a competing axial line

Let $v$ be the bend's axial direction. For a nearby black boundary point $y$ let $u$ be the axial direction of its component's uniform pairing. Allow $y$ to be within $R+1$ to include an edge entering the inner box at a white site. If $u=\pm v$ then the two normals are equal up to sign by the FCC direction table.

Otherwise either $u=\pm d$ or one sign of $u$ is an allowed $p$. For every allowed $p$ write
\[
 y-x=a d+b v+c p,\qquad |a|,|b|,|c|\le K .
\]
Indeed the three steps $(1,1,0),(1,0,1),(0,1,1)$ generate the even-sum lattice with coefficients bounded by $2(R+1)$ here. A finite check in [Basis.lean](FccHP/Basis.lean) represents each of them in $(d,v,p)$ with coefficients in $\{-1,0,1\}$.

* If $u=\pm d$, choose any allowed $p$. Take $c$ forward steps for $c\ge0$ or $-c$ reverse steps otherwise. The coefficient of $p$ is now correct, and adding $bv$ puts the result on $y+\mathbb Z d$.
* Otherwise take $p=\pm u$ with the allowed sign. For $a\le0$, take forward steps until exactly $-a$ false bits have occurred. Each false bit subtracts $d$ from the displacement along $p$. For $a>0$, take reverse steps until exactly $a$ true bits have occurred. Richness ensures success within $T$ steps. Adding $bv$ now puts the result on $y+\mathbb Z u$.

In both cases the axial displacement from $y$ is at most $T+K$. The trace, both axial walks and the short mixed paths implementing them stay in $B_{4T+4}(x)$. The second component therefore reaches the original bend, where the singleton end forces exactly $d$. The checked path argument is in [Cross.lean](FccHP/Cross.lean) and [Alignment.lean](FccHP/Alignment.lean). Finally [Fronts.lean](FccHP/Fronts.lean) constructs actual charts with the common axial direction for all the nearby black boundary points.

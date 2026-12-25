# Near-square estimates on the lattice

This note gives the checked parts of the area and perimeter argument of Sections 4 and 5 of [the review](../REVIEW_APX.md). Work with the nonzero face set of a [cell](SEPARATION.md). Take an intermediate row and write $X$ for its open sites between the two columns. By [enclosure](ENCLOSURE.md), each of these sites is strictly inside the bounding box. Each also labels a distinct nonzero unit face by using its northeast face.

## A common estimate

Let $z\ge 2$ be the target side and $e\ge0$ a perimeter allowance. Suppose $|X|\ge z^2-1$ and the closed walk has perimeter $P\le4z+2e$. Write $a,b$ for the spans of the enclosing lattice box. Then
\[
  z^2-1\le |X|\le (a-1)(b-1),\qquad 2(a+b)\le P .
\]
Both spans are at least two, so $ab\ge z^2$. The arithmetic-geometric mean bound gives $2z\le a+b\le2z+e$, and the excess $P-2(a+b)$ is at most $2e$. In particular
\[
 (a-z)^2\le ea,\qquad (b-z)^2\le eb .
\]
For example, multiply $a+b\le2z+e$ by $a$ and use $ab\ge z^2$. Both spans differ from $z$ by less than $d$ whenever $d>0$ and $e(2z+e)<d^2$.

All nonzero faces lie in the box. The number $M$ of zero faces in the box satisfies
\[
 4 M\le 4ab-4|X|\le (2z+e)^2-4(z^2-1)=e(4z+e)+4 .
\]
Box.Dense and Cell.Room verify these bounds directly by counting integer sites and unit faces.

## Two applications

* For a [retained activation](MARKS.md) of scaled radius $z\ge2$, the inner row has $z^2+118+2h+2$ steps at that spacer alone. The perimeter bound supplies $e=h+D+4$ with $h=w+4$ and $D=118N$. Plan.Trigger.near applies to either half of the five-row list.
* For the wall, the global brackets are on opposite guard runs on each of rows 0, 1 and 2. The intervening spacer indices on each row contain exactly one bridge. Every other step spacing is 118. The three lengths are therefore between $3S,S^2,S$ respectively and those values plus $D$. Plan.wall_room gives the same conclusion for $z=S$ and $e=D+2$.

## Counting contour edges

Record each undirected edge by its direction and its bottom or left endpoint. Count the two backbone intervals by half-open time sets and the two contact columns by half-open row sets. Their union uses at most $P$ distinct edges. The prefix-flow cancellation of the enclosure proof applies edge by edge. Every jump lies in this union. Any predicate unchanged across each recorded edge has one constant truth value on the whole boundary walk, by propagation along the four subwalks. These are Cell.edge_budget, edge_support and connected. This connectivity statement concerns the boundary. The following argument uses just this boundary connectivity.

## Filled interior after trimming

Here is a discrete alternative to the exterior path and integration argument. For an integer $d>0$ suppose
\[
  4d\le z,\qquad e(2z+2d+e)+2<d^2 .
\]
If the box is $[x_0,x_1]\times[y_0,y_1]$, then every lattice site with
\[
  x_0+2d\le x<x_1-2d,\qquad y_0+2d\le y<y_1-2d
\]
is off the boundary walk. All four incident faces have equal nonzero value. This is Cell.Room.trim.

First, both spans are at least $3d$ by the side estimates. Scan the column of unit faces with lower left coordinate $x=i$. Count each horizontal contour edge crossing this column with weight $d$ and each vacant face in it with weight one. Use vertical edges for rows. A nonempty occupied slice has a jump just before its first occupied face and just after its last. An empty slice costs at least $3d$ in vacancies alone. Hence every line costs at least $2d$.

Call a line clean if the only two contour edges are its first and last jumps and both are strictly less than $d$ from their respective box ends. Cost below $3d$ forces this condition. There are only two edges, and the initial and final vacant runs each have length less than $d$. With no other jump, the occupied part is a single interval. The argument allows the contour to include unused edges or to traverse an edge more than once.

Sum the cost in excess of $2d$ over all columns and rows. Each vacant face is counted twice, each distinct edge at most once. The total excess is at most
\[
 d(P-2(a+b))+2M \le 2de + \tfrac12 e(4z+e)+2 < d^2.
\]
As each unclean line costs at least $d$ extra, any run of $d$ lines contains a clean line. Scan.Line.bound and Scan.Budget.find prove the local and summed estimates.

Fix a site $(x,y)$ satisfying the trim inequalities. Choose clean columns $L\in[x-d,x)$ and $R\in(x,x+d]$ and similarly clean rows $A,B$ bracketing $y$. Consider the rectangle of **sites** $L<i\le R$, $A<j\le B$. A boundary edge crossing into or out of it would cross one of the four clean lines in its middle portion. This is impossible by the location of the two contour edges on that line. Membership in the rectangle is consequently constant along the whole boundary walk. The first jump of column $R$ lies below the rectangle and has a boundary endpoint, so the entire rectangle is off the walk. The field is constant from $(x,y)$ to $(R,y)$ because every site along that segment is clear of jumps. The latter face lies in the filled part of the clean column. This proves the claim, including the one-step offsets between faces and sites.

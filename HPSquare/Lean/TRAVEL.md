# Travel between origins

## Exact central lengths

Use the zero-based convention of [MARKS](MARKS.md). A movement slot denotes the entire spacer starting at the H of that rank. Times here count unit lattice steps. We work on the central row of any of the three lists and write $g$ for its pitch, $t$ for its number of groups. The origin rank $b_j$ lies just after slot $29+33j$. We use $b_t$ as an auxiliary endpoint after the last movement. No actual group at $t$ is required.

For $j=0$ take $a=0$, and for $1\le j\le t$ take $a=33j-4$. Begin just after slot $a$ and end just after slot $29+33j$. There are six distinguished spacers on this whole interval. Their slot numbers are
\[
   10+33j,\quad 18+33j,\quad 19+33j,\quad20+33j,\quad21+33j,\quad29+33j.
\]
The first and last have the two programmed movement lengths. Each middle one contributes a quarter of $w$ plus a signed perturbation proportional to one of $j+1,-(j+1),(j+1)^2,-(j+1)^2$. All widths are positive integers and $4$ divides $w$. The four lengths therefore sum to $w$ exactly. Every other spacer costs 118 by the slot decoder, including activations on this row. Plan.block_sum removes the six distinct ranks and sums the ordinary spacers on their complement.

Successive origins $j,j+1$ have rank difference $33g$. Thus Plan.origin_next gives exact elapsed time
\[
  T_{j+1}-T_j=M_{j+1,0}+M_{j+1,1}+w+118(33g-6).
\]
The formula does not assume either group survives or belongs to the same piece. In every fold the Manhattan displacement between these sites is at most the displayed length.

The first interval contains $29g$ spacers. The final stretch from $b_t$ up to the H before the guard link contains $10g-1$ ordinary spacers. Each rail has $t=4$, with $A=171g$ ranks. The five intervals and the final stretch account for all $A-1$ spacers. Of these 30 are distinguished. The movement totals without their $2w$ allowances add to $FZ+3600Z$, and the ten movement allowances plus the five groups of marks add to $25w$. Adding the wall offset proves
\[
     S=FZ+4000Z+25w+118(A-31).
\]
This is Plan.S_eq. Plan.same_core verifies that the two different rail programs give this same value before including the links.

## Bearings and first hits

For an internal movement on the mobile list the two movement lengths sum to $z+z'+4w$. This is the precise local premise Plan.internal. At pitch 3 the actual elapsed time is $T=z+z'+5w+118\cdot93$. The scale gives $K(T-z-z')<Z$. Let $p,q$ be the two origins of a retained pair and put $D_\infty=\|q-p\|_\infty$. The [separation bound](SQUARES.md) gives
\[
  K(T-D_\infty)< Z+\tfrac52(z+z')\le221Z .
\]
Here $z,z'\le44Z$. Set $\delta=\lfloor221Z/K\rfloor$. Choose any signed axis $v$ attaining the maximum displacement. For every intermediate point $x$ of the walk,
\[
   \|x-p\|_1-v\cdot(x-p)
    \le T-v\cdot(q-p)\le\delta .
\]
The first inequality follows by bounding the projection of the remaining displacement by the remaining time. The very same bound holds in reverse with $-v$.

The reading radius at $p$ is $r=\lfloor2z/5\rfloor$. It exceeds $\delta$, the attachment length allowance $118N$ and one hundred trim margins. The other origin lies strictly outside this square. At a site of maximum-norm distance $r$, reaching a transverse side, a corner, or the backward side would cost at least $r$ in the preceding inequality. Thus every hit is on the forward open side. Taking the first time of distance at least $r$ gives a hit at distance exactly $r$ by the unit-step rule. In the backward direction take the last such time before the origin.

Leg.read_arc combines these hits at an interior group. If the two successive bearings are $v,w$, the arc enters on side $-v$ and leaves on side $w$. All intermediate sites are strictly inside. The outgoing hit takes at least $r$ steps, so all four central attachments, endpoints included, lie strictly between the two hits by ReadingArc.attachment. Proving that these sides must be opposite requires the corner argument. No bearing is asserted across a flexible movement.

## Straight pieces and a direction read directly from the fold

The [corner count](CORNERS.md) shows that consecutive bearings in a retained interval have the same signed axis. By induction there is one common direction $v$. A singleton can use any direction. For the step from $i$ to $i+1$, write $n=z_i+z_{i+1}$. The elapsed time $T$ is between $n$ and $n+\delta$, and the forward displacement is between $T-\delta$ and $T$. The absolute transverse displacement is at most $\delta$ by the length bound. Thus the error from $nv$ is at most $\delta$ in maximum norm. On every subinterval $[j,k]$ the accumulated error from the starting origin plus
\[
       v\sum_{i=j}^{k-1} (z_i+z_{i+1})
\]
is at most $(k-j)\delta$ by the triangle inequality.

Plan.straight_pieces applies to every fold under Plan.Scaled and the low-loss inequality. It gives **one** exceptional set of at most $400s/3$ mobile groups for deficit $s$. The conclusion applies to every interval avoiding this set whose intervening movement pairs have the internal sums. No assumption constrains the lengths between pieces. Plan.read_piece uses the first two origins of any nonsingleton such interval to select the common direction. The intended displacement exceeds twice the allowed error, so the coordinate of greater absolute displacement and its sign give that direction uniquely. The comparison is executable. The full algorithm for identifying which pieces to keep and proving its running time remains separate.

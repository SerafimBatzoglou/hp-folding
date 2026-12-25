# Placing the floor on the full word

Sections 8 and 9 use the last two turns to enclose all previous disk words. The following proof uses the [two registered walls](ANCHORS.md). The data still needed from the formula construction are socket positions and times, the catalog and disk times, and the scales. There are **no assumptions about which contacts survive**.

## Clock and groups

Let $s$ be the insert length in steps, $o$ the position of its first letter in the reversed reading and $z=o+s$. A letter at absolute index $j$ has near-to-far time $z-j$. If a copy triple has first H at time $p$ and label $a$, [FloorRead](TriAPX/FloorRead.lean) shows that every H in its middle block has time in $[p+3,p+4a+3]$. This uses the actual insert reflection and the padded word.

For $n$ clauses take the last $g=100n$ anchors on each side. Write $x_L,x_R$ for the first sockets of the two groups. Successive first sockets are $1000E$ steps apart, moving outwards. For each group let $d_i$ denote the distance to socket $i$ from the first, and $e_i$ the sum of all preceding window widths in the group. A window of label $a$ has width $w_i=2a+4$ and duration $2w_i$. Thus its sockets are at relative times $d_i+e_i$ and $d_i+e_i+2w_i$.

The group span $s_f$ is the last socket distance plus the last width, and its duration $u_f$ is the span plus the sum of all widths. By the frame allowance every group's total extra time is at most $B_0$. The earlier windows end before the last window ends, since the first sockets are far apart compared with $B_0$. [TurnGroup](TriAPX/TurnGroup.lean) proves that every window lies within the group in both position and time, and that
$$
0\le s_f\le u_f\le T/100
$$
under the weaker spacing assumption $10^6(g+1)E\le T$, where $T=T_0$.

## Crossing the last row

The left outer foot is at $x_L-s_L-10$ and the right inner foot at $x_R-10$. The duration between the first sockets of the two groups is therefore
$$
C = u_L+10+\big((x_R-10)-(x_L-s_L-10)+2M+(21+q)T-1\big)+10.
$$
This is the unmodified floor row at index $q+1$. [FloorRun](TriAPX/FloorRun.lean) specifies the first H time of each copy using the relative socket clocks above, with origin $c$ on the left and $c+C$ on the right. Here $c$ is the time of the first left socket in the near-to-far insert. The leading P socket costs one step to the first H.

Pick any marker H in each group. [FloorHost](TriAPX/FloorHost.lean) proves that both absolute indices are strictly less than $z-c$. The right one precedes the left one in backbone order. Their distance is bounded by
$$
 C+u_R \le x_R-x_L+2M+(22+q)T
 \le x_i-x_j+2M+(22+q)T
$$
for the chosen right and left anchors $i,j$. Indeed $u_L+s_L+u_R+19\le T$ and both groups extend away from each other. This discharges the larger allowance of Floor.cost. Neither the first nor the last surviving contact needs to be identified.

## Protected disks

[FloorDisks](TriAPX/FloorDisks.lean) computes the slit at $z+K$ and the absolute interval of a disk starting at time $a$ with length $d$ as $[z-a-d,z-a]$. Thus $a+d\le c$ puts it entirely in the half-open protected interval $[z-c,z+K)$. Equality is included. This is checked separately in [Sanity](Sanity.lean).

[FloorPlan](TriAPX/FloorPlan.lean) constructs the decoder's Plan, including word isolation, terminal tails, guard and wall locations and floor protection, from these data and the scale conditions. [FloorRecovery](TriAPX/FloorRecovery.lean) proves that every unrestricted fold with score loss $\Delta<n$ gives a single recovered chart for all levels. At most $30\Delta$ anchors are lost. At level $h$ with at most $242n_h$ disks and period $p$, the number missed times $p$ is at most $22\Delta p+968n_h$. The decoded disk for every other occurrence has the perimeter, area and ball bounds of Section 6 and lies throughout the vertical band of Section 9.

[CatalogApart](TriAPX/CatalogApart.lean) also proves disjointness across different levels, including when two disk words share a terminal. Each selected marker H is at least three time steps inside its subword. Consequently the two captured circuits satisfy strict endpoint order even if the subword intervals meet. The earlier separation lemma applies to the entire disks.

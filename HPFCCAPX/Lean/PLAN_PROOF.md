# One free-ended walk in compiler order

[Stack.Plan.loss](FccHP/PlanLoss.lean) takes a nonempty list of at most $10g$ strands of at most $\lfloor 3N/2\rfloor$ tags each. Here $N=216bp$ with $b>0$ bits and $p>0$ packets, $M$ is the maximum label, and $B=g+NM+100$. A [plan](FccHP/RealizePlan.lean) assigns disjoint key sets to the strand indices. Each is a traced slice from the first to last visit of a fixed marker parity, or an empty set for a spare strand with at least two letters. All keys have marker in $[0,N)$, row in $[0,B]$ and lane in $[0,7B]$.

## Straight exits suffice

Use [grid coordinates](STACK_GRID.md). Write $y_i(u)=5(u+\lfloor i/2\rfloor)-i-1$. A slice of parity $d=0,1$ starts at $(a_{d-1},y_d(u)-1,v)$ and ends at $(a_{N+d-1},y_{N+d-2}(u)+1,v)$. On its initial line no visit of index $i\ge d$ extends farther left. If $i<d$, then $i=0,d=1$. To the left of $a_0$ visit zero has heights congruent to $-2,-1$ modulo five. The start height is congruent to $-3$.

At the other end, only $d=0$ and $i=N-1$ could obstruct the ray past $a_{N-1}$. The last odd height is one below the last even height in the same row. To the right the odd visit uses that height and one above it. Neither equals the outgoing height of the even end, even allowing row changes by multiples of five. [StraightExits](FccHP/StraightExits.lean) checks these comparisons. This shortens the end construction in [FINITE](../FINITE.md) without changing any letter or spacer length.

By [BoardBounds](FccHP/BoardBounds.lean) every grid site has $|X|\le B$ and $-30B\le Y<12B$. A [spare strand](FccHP/SpareLine.lean) of index $i$ uses increasing $X$ from zero at $Y=15B+i,Z=0$. Its length is bounded by $2N(2M+1)\le 10B$. These lines are mutually disjoint and clear of the entire grid.

## Splicing

Every start has $X\le0$ and every finish has $X>0$. Same-side ends on the same line must coincide by extremality, impossible for distinct strands. Thus the straight leads to the two $X=\pm30B$ planes are separate, and touch the strands only at the required endpoints. Opposite leads are disjoint by sign. [AxialLead](FccHP/AxialLead.lean) and [GapSystem](FccHP/GapSystem.lean) supply the hypotheses of the [routing theorem](ROUTING_PROOF.md) and obtain bridges of $L=100000B$ edges.

[BridgeInterior](FccHP/BridgeInterior.lean) removes the two endpoints of each bridge, leaving precisely $L-1$ new P sites with the correct two bonds. [Stitch](FccHP/Stitch.lean) and [OneChain](FccHP/OneChain.lean) induct on the nonempty list, prepending each strand and its following gap. The induction preserves all subwalks, accounts for every H and introduces no extra sites at the two free ends. The case of a single strand requires no bridges.

## Loss

Let $J$ be the union of scheduled key sets, $s$ the number of empty sets and $I$ any set of keys whose nine [required keys](STACK_GRID.md) are in $J$. Every scheduled visit retains its marked pairs in the assembled word. Each key of $J\setminus I$ has at most $M+1$ H sites. H sites off the grid belong to the $s$ spare strands, each with at most $\lfloor3N/2\rfloor(M+1)$ H letters. Applying Grid.cost gives
$$
4(U-S)\le 24\left(|J\setminus I|+s\lfloor3N/2\rfloor\right)(M+1).
$$
No contact between different strands has to be forbidden by the construction. The proof is existential and does not supply a polynomial-time machine.

Run `python3 -B straight_check.py` to test the extreme-line argument. The checker enumerates both P arms and all H sites in 157 finite stacks, including the two-marker case, nonuniform widths and multiple rows. It checks 15,700 ends against 1,371,230 sites. A one-unit shift of an odd starting line is detected by a collision with the even visit.

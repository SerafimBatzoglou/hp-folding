# The three paired patches

This note covers the horizontal rows and the guard implications of their order in Section 5. The legs, wall paths and full third-sector placement still have to be joined.

## A row of strips

For index $i$ fix a positive label $j_i$ and a positive horizontal spacing $g_i$. Start with $x_0=t_0=0$. The left socket of strip $i$ is at position $x_i+g_i$ and time $\tau_i=t_i+g_i$. The right socket has position and time
$$
 x_{i+1}=x_i+g_i+2j_i+4,\qquad
 t_{i+1}=t_i+g_i+4j_i+8 .
$$

[StripLine](TriAPX/StripLine.lean) uses height zero on the bottom row and one on the top. The two traversals go from left to right in this auxiliary order. Use the lower strip in its original direction and reverse the half-turned strip on top. Both use the same translation $(x_i+g_i+1,0)$. The lower row lies at heights $-1,0$, the upper at $1,2$. At the last column the lower visit stays at height zero. This follows from the exact lower-strip formula and gives clearance for the leg descending from that socket.

[LineBuild](TriAPX/LineBuild.lean) extends a row by a straight segment and then a strip. In each join, the only common point can be at the joining column and on the height of the straight segment. The strict spacing separates the new strip from the preceding strips. Induction gives disjoint paths, each simple, and gives the complete trace of each traversal. Reversals are independent. [LineText](TriAPX/LineText.lean) places the first H at $\tau_i+1$. In the reversed reading, it is at the reflection of the old last H. In particular the strip positions agree with the literal spelling in both readings.

## Patch parameters

[PatchRows](TriAPX/PatchRows.lean) takes $d=0,1,2$ for $A,B,P_*$ and uses
$$
  j_i=64+8d+(i\bmod 8)+1,\qquad g_i=10.
$$
The last socket is at $c_d=x_k$. Then $14k\le c_d\le190k$ and $t_k=2c_d-10k$. Both $w_d=c_d+10$ and the traversal time are less than $J$. Translate the rows up by $K-1$ and reverse the lower one. The resulting paths run from $(0,K)$ to $(c_d,K)$ and from $(c_d,K-1)$ to $(0,K-1)$. A half-turn and time reversal will be needed at the far patch.

## Word and metric obligations

[PatchBank](TriAPX/PatchBank.lean) takes the two occurrences of each patch text, first forwards, then backwards, with its eight labels reserved. It constructs the guard pair and verifies coverage of every marker H. The intervals here include the polar endpoints, so their endpoint differences are exactly the row times. [PatchOrder](TriAPX/PatchOrder.lean) uses the order
$$
  P_*,A,[X],B,[G],\bar A,[Y_1],\bar P_*,[Y_2],\bar B.
$$
Each bracketed number is the difference between the next row's start and the preceding row's end. With $\tau_A,\tau_B,\tau_P$ denoting the three row durations, the frame has
$$
 \mathrm{volume}=G-1,\qquad
 \mathrm{perimeter}=X+Y_1+Y_2+2\tau_A+2\tau_B+\tau_P+2.
$$
The upper $P_*$ lies before the first A interval. Only its lower visit enters this perimeter. The order interleaves A and B, placing the lower $P_*$ between their return visits.

[PatchSize](TriAPX/PatchSize.lean) combines the above with the [ordinary frame budgets](ASSEMBLY.md) and [rectangle sweep](POCKET.md). It suffices to verify the ordering and exclusivity just described together with the following three bounds.

* From the second ordinary exit to the start of $P_*$ take a positive number of steps at most $4K$.
* Require $2(X+Y_1+Y_2-6R)\le E$.
* Require $G$ at least two steps longer than the sweep excluding the insert.

The first inequality puts the end of the upper patch within the shortcut budget. The second leaves enough room for all five row traversals and the closing contacts. The third supplies the volume bound independently of the contents of the insert. These are sufficient conditions on the word. They still require the corresponding construction lemmas.

## Inserting the six rows into the full word

[PatchSchedule](TriAPX/PatchSchedule.lean) uses the starting times $p,a,b,a',p',b'$ in that order and the final time $s$. The times are measured on the third sector before adding the ordinary frames. Each row is a closed interval of duration equal to its complete row text. Every interval ends strictly before the next begins. The identifier of a triple consists of the patch, its index within the patch, and the physical row. The first visit uses the upper row at A and P-star and the lower row at B. The second visit uses the other row and the reversed spelling.

[PatchText](TriAPX/PatchText.lean) uses the first and last H positions of each triple. Both lie strictly inside the row interval. For consecutive rows there is at least one step between their endpoints, hence at least three steps between the two bounding H letters. This is enough to form a single list of separated triples. [PatchPlaced](TriAPX/PatchPlaced.lean) constructs all three guard pairs in a host with a forward copy of this list and no other tags in 65–88. A label in that range determines its patch, and the physical row determines which of the two visits supplied it. [PatchClock](TriAPX/PatchClock.lean) computes the four differences $X,G,Y_1,Y_2$ in the host. The offset of the copy cancels in each difference.

[Overlay](TriAPX/Overlay.lean) combines two lists on a common clock and also combines their trace proofs on a common path. For [PatchLayout](TriAPX/PatchLayout.lean), the other list consists of the wall and insert anchor pairs with labels above 88. Each anchor triple must lie at least two steps outside every row interval, and the interior of each disk interval must avoid every row. These conditions imply the H separation and disk clearance needed by the host constructor. The local disk palette starts above $88+2b_s$. The ordinary frames contribute only labels through 64. Consequently [PatchHost](TriAPX/PatchHost.lean) supplies the reservation property in the padded word, and the first row begins exactly $2(K-e)+p$ steps after the second ordinary exit. The guard contribution to the triple count is now $16k+2(3k)=22k$.

For completeness [PatchScene](TriAPX/PatchScene.lean) uses the six complete row restrictions on the common route. In each restriction the row theorem evaluates the walk at the translated first-H time minus one, plus the internal strip time. This proves every strip trace, with one common placement for each pair. Combining with the traces for the other list retains the same release bound. It remains to build the common route and the corresponding non-guard layout.

## The numerical schedule and recovery

[PatchGaps](TriAPX/PatchGaps.lean) and [PatchTiming](TriAPX/PatchTiming.lean) generate the row starts. Use $\delta_R,\delta_L\ge0$ for the extra wall steps at right and left anchors. Allow $\delta_R+\delta_L\le2B_0$. Write $I$ for the number of steps of the prescribed insert and $s_f$ for the step count of the [sweep](POCKET.md). Each exterior lead takes $K+e$ steps, where $e=K/4$. The step count between the two near upper rows is $m-c_P$. The other four gaps are

$$
\begin{aligned}
 X &= 10+K+(R-m-w_A+\delta_R)+2R+(K-1),\\
 G &= K+(s_f+1+I)+K,\\
 Y_1 &= (K-1)+(m-w_P+\delta_L)+(K-1)+10,\\
 Y_2 &= (K-1)+2R+(R-w_B)+K+10 .
\end{aligned}
$$

The $K-1$ terms reach the lower rows from the hexagon boundary. The inner connections reach the inner hexagon one level farther away, hence each costs $K$. The unit step between the sweep and insert is included once. The sum of the three outer gaps is
$$
  6R-(c_A+c_B+c_P)+6K-4+\delta_R+\delta_L .
$$
The reserve in $E$ therefore gives the three required bounds. These are exact formulas on the word clock. Realizing them by a simple path is a separate geometric obligation.

[PatchIntervals](TriAPX/PatchIntervals.lean) starts the reversed insert $K+s_f+1$ steps after the end of B. Its last time is $K$ steps before the start of the return A row. All disk intervals in the insert are therefore separated from all guards. Each anchor triple is required to have a two-step margin inside X, G or the first return gap. [PatchRecover](TriAPX/PatchRecover.lean) then obtains the output of the deterministic guard scan with the registration guarantee in every fold of loss less than $k/44$. No drawing is involved in this direction.

[PatchExample](TriAPX/PatchExample.lean) constructs the guard-only word for every allowed even radius. Take $l=m-3K$, $b=m+3K$, $H=2$ and a straight insert. There are no anchor or local disk conditions left for this word. The recovery implication holds. An attaining fold for this example still requires the joined geometry.

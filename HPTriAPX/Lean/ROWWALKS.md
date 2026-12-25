# Realizing the ordinary rows

[The crossing construction](DISKROUTES.md) gives one self-avoiding path for each cell of each ordinary row. This note joins them and checks that they realize [the exact clock](RAIL.md) of the binary word. Here $s=M/100$, $h=s/4$, $b=b_i$ is the row's lift and $Y=y_i$ its base height. Coordinates are local to the notch.

## Concatenation on the grid

[Across](TriAPX/Across.lean) records paths between two baseline sites for which all abscissas lie between the endpoints and only the endpoint itself meets each extreme line. Abutting pieces then have a single common site. This allows simple paths to be concatenated without searching their sites.

[GridRun](TriAPX/GridRun.lean) starts with a straight run from 0 to $h$. For each $j=1,\ldots,J_0$ it adds the horizontal gap of length $s-2h$, then the complete crossing from $js-h$ to $js+h$. The last run takes the path to $Z=(J_0+1)s$. If the crossing at $j$ has length $2h+c_j$, the prefix ending at $ns+h$ has length
\[
 ns+h+\sum_{j=1}^n c_j .
\]
The proof returns both the exact time and the site for each step of each crossing. [GridSites](TriAPX/GridSites.lean) checks that gaps only use baseline sites at distance at least $h$ from every center.

[CellStrip](TriAPX/CellStrip.lean) applies this to $c_j=2b+f_j$, where $f_j$ is zero at blank centers and the disk length less $2e_*$ otherwise. The total length is $Z+2J_0 b+\sum_j f_j$. [StripClear](TriAPX/StripClear.lean) proves strict vertical order at a common abscissa on any two strips, including vertical legs and boundaries between gaps and cells. It also proves that the entire strip avoids all supply disks. From the start at zero the first terminal of a test at $j$ occurs at
\[
 js-e_*+(2j-1)b+\sum_{k<j} f_k.
\]

## Exact times despite moving tests

[RowAssignment](TriAPX/RowAssignment.lean) computes the phase and the correspondence between the physical requests and each row program. It proves that the main row has exactly the specified tests in its orientation, each brief row has its single check, and a dummy row has none. For a program test $i$ with nominal cell $j_i$, the actual cell is $j_i-100p$. The shift is common to the whole row. [GridFees](TriAPX/GridFees.lean) uses this strict order and the zero contribution on the complement to identify the fee sum over any prefix with the extra time of the corresponding tests alone. This includes the full prefix and the prefix just before $i$.

[RowBody](TriAPX/RowBody.lean) adjoins the two phase approaches. The delay $pM+200pb$ cancels the effect of replacing $j_i$ by $j_i-100p$ in $j_i s+(2j_i-1)b$. After accounting for the descent of length $-1-Y$ the entire disk, at every time from zero through its last terminal, starts at the program's prescribed offset. The approach lengths together include exactly the budget compensation, so the total length is fixed as well.

## Leads, orientation and clearance

[RowWalk](TriAPX/RowWalk.lean) descends at $x_L$ from height $-1$ to $Y$. It returns from $(x_R+Y+1,Y)$ by diagonal steps $(1,1)$ to $(x_R,-1)$. The body lies between the two bottom abscissas, where it meets each extreme line just once. Both joins are simple. [WalkTiming](TriAPX/WalkTiming.lean) proves the full duration and reverses the clock on odd rows. For a disk of length $\lambda$ with left-to-right offset $d$ the reversed start is $L-d-\lambda$.

[FootOrder](TriAPX/FootOrder.lean) proves that the left feet move strictly left and the right feet strictly right. When two rows share a turn their feet are on opposite sides of the same anchor. For separate turns the socket spacing suffices. Every site of an earlier row obeys $x\ge x_L$ and $x-y\le x_R+1$, ruling out either lead of a later row. Outside $[0,Z]$ the later body is at most one step above its baseline, still below the entire earlier row. Inside that interval only the two strips can meet, and their vertical order rules this out. [BodyClear](TriAPX/BodyClear.lean) and [RowFamily](TriAPX/RowFamily.lean) also check avoidance of every supply disk.

[RowReading](TriAPX/RowReading.lean) gives a direct statement on the catalog. For each test $u$ and each time $t$ in its disk the row at time
\[
  \mathrm{first}(u)-\mathrm{rowBase}(\mathrm{rowOf}(u))+t
\]
visits the site of its assigned disk path at $t$. This includes releases. Single.readRetained gives the prescribed placed disk trace on the complement of the release set. [RowFeet](TriAPX/RowFeet.lean) matches every start and finish to the adjacent turns. The rows are strictly inside the side walls and above the notch bottom. Only their feet meet height $-1$.

## The floor and the common clock

Write $a_t=(30+10t)M$ and $W$ for the left repeated group's span, including gaps. [FloorWalk](TriAPX/FloorWalk.lean) takes the same two leads with
\[
  L=-a_q-W-10,\qquad B=Z+a_{q+1}-10,\qquad Y=-2M-(21+q)T .
\]
Its body is a single straight segment at height $Y$. The three lengths add up to
\[
 (-1-Y)+(B+Y+1-L)+(-1-Y)=B-L+2M+(21+q)T-1,
\]
which is exactly the duration used in the floor chord estimate. Both feet are strictly inside the notch.

[FloorClear](TriAPX/FloorClear.lean) uses parity on each side. Each ordinary right turn precedes $q+1$ by at least two. Each left turn precedes $q$ by at least two or is the very first socket of group $q$. In the latter case the ordinary foot is $-a_q+10$, strictly to the right of $L$. In the former cases the $20M$ separation dominates the displacement of a foot. Thus the bounds on $x$ and $x-y$ exclude both leads, and all ordinary rows lie strictly above $Y$. The supply disks are too central to reach either lead and too high to reach the body.

[LegClock](TriAPX/LegClock.lean) and [LegFamily](TriAPX/LegFamily.lean) index the resulting family from $0$ to $q$, with the floor at $q$. Let $u_t$ be the time at the first socket of turn $t$, $d_t$ the duration of all sockets and intervening gaps at that turn, and $L_t$ the length of the following row. Then
\[
   b_t=u_t+d_t+10,\qquad u_{t+1}=b_t+L_t+10 .
\]
The final exit time is $b_{q+1}$ plus the distance from the outer foot to the east wall. The equations include both multi-anchor turns. The family has disjoint simple paths from outer foot to next inner foot, avoids all gates, and preserves the test traces on the generated clock.

The intervening turns, upper supply path and third frame still require a joint path with the prescribed traces.

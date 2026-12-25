# Joining the two ordinary frames to the roof

## The rotation and the initial ray

Write $e=K/4$ and $d=K-e$. It suffices that $e>0$ and $d>1$. In the unrotated chart an ordinary frame starts at $(-e,-K)$ and ends at $(e,-d)$. Its sites satisfy $-y,x-y\ge d$, and the only ones in the closed radius-$K$ ball are the ports. These facts were proved directly for the [unit drawing](HEXAGON.md).

Let $\rho(x,y)=(-y,x-y)$. Its square is $(y-x,-x)$ and its cube the identity. It preserves adjacency and the axial gauge. [FrameTurn](TriAPX/FrameTurn.lean) gives the following coordinates.

| Unit | Entry | Exit | Two inequalities |
|---|---|---|---|
| First, rotated once | $(K,d)$ | $(d,K)$ | $x,y\ge d$ |
| Second, rotated twice | $(-d,e)$ | $(-K,-e)$ | $x\le-d,\ y-x\ge d$ |
| Third, unrotated | $(-e,-K)$ | On $x=e$ | $y\le-K,\ x-y\ge d$ |

The unrotated start of the initial ray is $(-K+1,-K)$, stepped out along $(-1,-1)$. The image after $t$ steps is $(K+t,1)$. This corrects the sign in the previous version of Section 5. The proof uses height $+1$ throughout.

## Small hexagon connections

[HubBridges](TriAPX/HubBridges.lean) reads the first lead from $(K,1)$ to $(K,d)$, in $d-1$ steps. Between the first and second units go from $(d,K)$ to $(0,K)$ and then diagonally to $(-d,e)$. Between the second and third go from $(-K,-e)$ to $(-K,-K)$ then horizontally to $(-e,-K)$. Each bridge takes $2d$ steps. Both have constant gauge $K$.

The lead can meet the first sector only at its final point. The first bridge has $x\in[-d,d]$ and $y\ge e$. It misses the lead and the second bridge. At either incident frame only the appropriate port is possible by the gauge test and the signs or bounds on the coordinates. The second bridge has $x,y\le-e$, away from the lead and the first sector. The first two sectors are disjoint by their bounds on $x$. [HubPrefix](TriAPX/HubPrefix.lean) uses these checks to concatenate the five paths. The resulting length is the sum of the two frame lengths plus $5d-1$.

[HubEntry](TriAPX/HubEntry.lean) admits a third route whose sites satisfy the last row of the table, meeting $y=-K$ only at entry, with the exit lowest on its column. The prefix can meet this route only on its final bridge at $y=-K$, hence only at the shared endpoint. Indeed, sites on the second frame have $y-x\ge d$. The full path avoids $x>K$ at height one. Prefix sites at or below $-K$ all have negative abscissa, so the final ray straight down at $x=e$ is free as well.

[HubTails](TriAPX/HubTails.lean) extends the core to all integer times with these rays and restricts it to the explicit list with its two padding runs. The first lead is included in the core. [HubRacks](TriAPX/HubRacks.lean) instantiates the first two sectors at the slot scales, preserving strip traces. An open drawing now supplies the actual agreeing fold for the score bound. The third unit still needs construction, including its clearance proof.

## The guards on the two ordinary frames

Write $b=0$ or $32$ for the label offset. Number the families $A,B,C,D$ by $d=0,1,2,3$, and the strips within each by $0\le i<k$. In [Family](TriAPX/Family.lean) and [Ordinary](TriAPX/Ordinary.lean) the label is $b+8d+(i\bmod 8)+1$. The visit and strip indices are zero-based.

| Family | Physical strip | First visit | Second visit |
| --- | --- | --- | --- |
| A | $2k+i$ | $k+i$ | $8k-1-i$ |
| B | $1+i$ | $4k+i$ | $7k-1-i$ |
| C | $0$ if $i=0$, otherwise $k+i$ | $i$ | $4k-1-i$ |
| D | $3k+i$ | $2k+i$ | $6k-1-i$ |

Substitution into the slot permutation gives both visits of each physical strip. The inverse on strip numbers recovers $d,i$, so these $4k$ strips exhaust the rack. This argument covers $k=1$. In the host, assume the rack is inserted forwards and all occurrences of its 32 labels are inside the rack. Equal labels have the same $d$. The matching theorem for the spelling therefore leaves only that bank and its mate as possible matching markers.

[GuardText](TriAPX/GuardText.lean) and [GuardRun](TriAPX/GuardRun.lean) compute the rank of a marker site by summing the indices of the first visits with that site. Strict order gives exactly one summand on the bank. Equal marker sizes force equal residues modulo eight. The host intervals include the complete marker blocks since they cover the triples from first to last H.

[OrdinaryClock](TriAPX/OrdinaryClock.lean) translates both H endpoints from the sliding clock by the absolute start of the insertion minus $K$. [OrdinarySpan](TriAPX/OrdinarySpan.lean) takes each row from the first H of visit $jk$ to the last H of visit $(j+1)k-1$. The eight rows are strictly ordered. Thus $C$ crosses $A$ and $D$, and $D$ crosses $B$. Even though $B$ nests inside $A$, the three crossings force opposite pages. [OrdinaryFrame](TriAPX/OrdinaryFrame.lean) obtains a captured contact pair for **every** fold of the spelled word with $22\,\mathrm{deficit}<k$.

## Enclosed sites, perimeter and the shortcut

Let $s_j,t_j$ be the starting and ending times of row $j$ in the padded word. Let $l,h$ be the limits of the whole insertion. The exact gaps in [OrdinaryBudget](TriAPX/OrdinaryBudget.lean) are $G=s_6-t_5$ and $L=s_7-t_6$. The earlier path-length estimates give
$$
 G-1\ge 3R^2-4R,\qquad L\le 6R+4K,\qquad h-l-G-L<8kJ+5K .
$$
The slit starts at $s_6$ and the final row ends at $t_7$. The volume $s_6-t_4-1$ is at least $G-1$. The perimeter is at most $h-l-G+2$, hence at most $6R+Q$, with $Q=8kJ+9K+2$. A shortcut through the A contact costs at most $t_1-l+1+h-s_7$. This is at most $8kJ+5K$ since it skips both gaps.

[GuardScale](TriAPX/GuardScale.lean) proves $K\le Q$ and $1000(Q+B_0)\le E$ for the manuscript parameters. [OrdinaryDisk](TriAPX/OrdinaryDisk.lean) obtains both disk inclusions and the fine central-side estimate for the actual captured circuit in each low-deficit fold. [OrdinaryRoof](TriAPX/OrdinaryRoof.lean) adds the two shortcut costs, an initial lead of at most $K$ and a bridge of at most $2K$. Their sum is at most $5Q$. For the full roof it remains to supply the third frame with the stated order and size, and show that reaching the far endpoint of the $P_*$ contact from the second exit costs at most $E-5Q$.

## Joining the spellings and realizing the same clock

Let $s_0,s_1$ be the last times of the two ordinary units, counting each locally from zero. [FrontClock](TriAPX/FrontClock.lean) fixes their offsets and the offset $p$ of the third sector by
$$
 a_0=d-1,\qquad a_1=a_0+s_0+2d,\qquad p=a_1+s_1+2d.
$$
Here $d=K-e$ is the distance parameter of the central hub. Delay every third-sector triple by $p$. Insert both ordinary texts in the empty prefix. Each has two unused sites at its ends, as follows from the strict socket bounds, and each connector is positive. Thus the separation conditions for the spelling hold.

[FrontInsert](TriAPX/FrontInsert.lean) and [FrontLayout](TriAPX/FrontLayout.lean) keep the old disk list, with $p$ added to every start time. All signs and lengths stay fixed. Disk tags exceed 88. If the third-sector outer tags exceed 64, every tag from 1 to 64 in the full word therefore lies on the correct ordinary unit. [FrontSuffix](TriAPX/FrontSuffix.lean) identifies the entire original core, local disks included, as a forward insertion starting at $p$. All tags above 64 occur there. Both sectors use the same single pair of padding runs as the whole word.

For the distance budget we take the initial core **site** at padded index equal to the padding length. It is the P at $(K,1)$ in a positive drawing. This uses the full incoming lead of $d-1$ steps in the shortcut bound. The roof argument only requires a common site. This choice avoids having to locate the first H and leaves the bound $5Q$ unchanged.

[FrontRead](TriAPX/FrontRead.lean) and [FrontRoute](TriAPX/FrontRoute.lean) restrict the full path to each of the three time intervals, including the common endpoints. These restrictions return exactly the two rotated paths and the specified third path. [FrontScene](TriAPX/FrontScene.lean) shifts each trace time of the third text by $p$ and recovers every ordinary trace with the two earlier offsets. [FrontDrawing](TriAPX/FrontDrawing.lean) lifts a drawing of the third sector satisfying the entrance and clearance conditions. All retained disk paths read as before. It follows that the full fold has the same release allowance, and the optimum equals the ceiling when nothing was released.

In the other direction, [FrontDisks](TriAPX/FrontDisks.lean) starts with any fold of that same word. The triple count is even. When $44(U-S)<k$, the doubled deficit satisfies the two guard tests. Since the first frame ends before the second starts, the two captured disks are disjoint. Both contain the predicted inner balls. The count of triples in the assembled word is $16k+2|\alpha|+8\sum_h n_h$, where $\alpha$ indexes the pairs of outer triples in the third sector and $n_h$ counts the local disks at level $h$. The manuscript inventory follows once $|\alpha|=3k+N+q+200n$, $\sum_h n_h=N+95n$ and $k=200n$ are supplied.

## Checking both directions together

[FrontExample](TriAPX/FrontExample.lean) uses a purely polar third sector with no local disks. From $(-e,-K)$ descend one step and then travel right to $(e,-K-1)$. This simple path meets all the sector conditions. Every pair in the resulting word is an ordinary frame pair. The constructed fold attains the ceiling, so its deficit is zero and both disks are forced. This proves existence of an optimal fold with two disjoint disks for **every** allowed scale. The example tests the word, fold, score and capture statements together. It has no encoding of a formula.

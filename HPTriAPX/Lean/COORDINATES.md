# From counts to the walls and supply columns

The input is the [dimension data](DIMENSIONS.md). Here $n$ is the number of clauses, $N$ the column count, $q$ the odd row count before the floor, and $g=100n$. Use zero-based indices within each side's list. Coordinates below are relative to the frame midpoint except when explicitly shifted by $R/2$.

## All anchors

There are $N$ supply anchors on the right, then $(q+1)/2$ singleton turns on the right and $(q-1)/2$ on the left. Each side ends in a group of $g$. Thus there are exactly $N+q+2g$ anchors. Each uses at most $4b+6$ H letters over its two visits. [WallCount](TriAPX/WallCount.lean) bounds the sum by the reserve and each strip width by $E$.

For side $f$, write $a_f$ for its supply count, $c_f$ for its number of singleton turns and $h_f=a_f+c_f$. A nonsupply index $i$ represents turn
$$
 t=2\min(i-a_f,c_f)+[f=\text{left}]
$$
and copy number $j=\max(0,i-h_f)$. Conversely choose the right side at even $t$ and left at odd $t$, then set $i=a_f+\lfloor t/2\rfloor+j$. The allowed $j$ are zero for $t<q$ and $0,\ldots,g-1$ for the last two turns. [TurnIndex](TriAPX/TurnIndex.lean) proves both directions, including the bounds on indices.

The first socket of that copy is at distance $(30+10t)M+1000Ej$ outward from $Z$ on the right or zero on the left. In a repeated group the last offset is at most $T/1000$. Different turns on the same side advance by at least $20M$ before offsets. [TurnSpace](TriAPX/TurnSpace.lean) proves room at each end and spacing at least $1000E$.

For column $i$ starting at zero use abscissa $s_i=100(i+1)M$. Its gate midpoint is $s_i+M$. Place the right socket at $s_i+M-e_*-20$ and subtract the strip width to get the left socket. [SupplySpace](TriAPX/SupplySpace.lean) proves the window and spacing conditions within the supply sequence and across its transition to turn zero. [ChooseWalls](TriAPX/ChooseWalls.lean) translates by $R/2$, constructs both anchor lists, and gives precisely the two terminal groups used by the [floor proof](FLOOR.md).

[WallBook](TriAPX/WallBook.lean) reduces the inventory check on the assembled word to the total disk count $N+95n$. To construct its Plan, it remains to supply the ordered insert, the scheduled disks, the first H times of the two final groups and the fact that all disk intervals end before or at the first left socket.

## From the supply clock to a station

Suppose a supply copy triple has first H at insert time $p$ and strip width $w$. The gate's near-to-far entry is at
$$
 \ell = p-1+2w+10+(T-1)+10.
$$
This counts the crossing, horizontal approach, descent and final approach. The high word index of the gate has this insert time because the insert is reversed. Every H in the middle marker has time between $p+3$ and $p+2w-5$. The nominal gate midpoint differs from the anchor target by $w+e_*+20$.

Consequently the sum of the $10E$ registration allowance, target displacement, index distance and $E_*$ local error is at most $4T$. [GateApproach](TriAPX/GateApproach.lean) proves this for every such H and builds a Column using the disk's radius, timing and floor protection. Both nominal coordinates receive the same frame shift.

[SupplyList](TriAPX/SupplyList.lean) assumes the scheduled gates finish by the first turn triple on each side. Within-side order implies that every turn contact on the reversed insert precedes each supply disk in word order. This proves Column.Before for every ordinary stripe using turn anchors. Three increasing column indices give the separation and order required by Station. The station still needs a particular stripe and a due-time proof for its test.

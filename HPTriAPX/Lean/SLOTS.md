# The 16k slots and the lower connections

The construction here works for **every positive** bank length $k$. It includes the local units with $k=1$. Coordinates are relative to the slot line. Translation to height $-2K$ does not change adjacency or intersection.

## Two orders

Each strip has four sockets. The first visit enters at $a$ and leaves at $b$, and the second enters at $c$ and leaves at $d$. Visit indices and strip indices start at zero. With $0\le i<k$ the [backbone order](TriAPX/SlotOrder.lean) and the [four slots](TriAPX/BankSlots.lean) are as follows.

| Family | First visit | Second visit | Slots in order $a,b,c,d$ |
|---|---:|---:|---|
| $C_0$ | $0$ | $4k-1$ | $0,4k+3,4k+2,1$ |
| $C_i,\ i>0$ | $i$ | $4k-1-i$ | $4k+4i,4k+4i+3,4k+4i+2,4k+4i+1$ |
| $A_i$ | $k+i$ | $8k-1-i$ | $8k+2i,8k+2i+1,16k-2i-2,16k-2i-1$ |
| $D_i$ | $2k+i$ | $6k-1-i$ | $10k+2i,10k+2i+1,14k-2i-2,14k-2i-1$ |
| $B_i$ | $4k+i$ | $7k-1-i$ | $4i+2,4i+5,4i+4,4i+3$ |

Number strips in order of leftmost slot. This gives $C_0$, the $B$ strips, the remaining $C$ strips, the $A$ strips and finally the $D$ strips. For two strips in this order the earlier one's four slots either all precede the later one, or its middle two slots strictly bracket all four later slots. This follows by substitution in [the position formulas](TriAPX/Slots.lean). In particular the four slots of each strip are distinct from those of every other strip. In decreasing order of the rank $4k-r$ for strip index $r$, containing strips always come before contained ones. Assigning height proportional to this rank puts them higher.

The inverse formulas for visits recover both the strip index and the first or second visit. The incoming and outgoing sites of the visits exhaust the four ports. Hence the $16k$ visit ends have distinct slot numbers in $[0,16k)$ and the correspondence is bijective.

## Classifying the connections

A cut numbered $i$ connects the outgoing endpoint of visit $i-1$ to the incoming endpoint of visit $i$. The two stubs are at $0,16k-1$. The $G$ cut at $6k$ runs from $14k-1$ to $4k$ and the $L$ cut at $7k$ from $3$ to $14k$. Translate slot $3$ to the origin and take spacing $10T$. The long slots in increasing order are at $0,10T(4k-3),10T(14k-4),10T(14k-3)$.

For every other cut the sorted endpoint pair $[a,b]$ has one of the following forms, by [substitution of consecutive visits](TriAPX/ShortJoins.lean).

* Adjacent endpoints with $b=a+1$.
* A return join of width three. For $B$ the left endpoint is a multiple of four and $4\le a<b<4k$. For $C$ it is two modulo four and $4k+2\le a<b<8k-2$.
* The transition at $3k$, with interval $[8k-2,12k-1]$.
* The transition at $5k$, with interval $[4k+1,12k]$.

Different cuts have no common endpoint by the slot bijection. An adjacent pair therefore cannot cross any other interval. Width-three joins in each group are disjoint by the residue test. The $B$ group lies outside both wide transitions and the $C$ group is inside the larger transition but left of the smaller. The wide transitions themselves are strictly nested. The four long slots and the stubs are outside the closed intervals of all these short connections. [JoinOrder](TriAPX/JoinOrder.lean) checks both conclusions, including the absence of endpoints at the reserved slots.

## Drawing the short joins

[BelowSlots](TriAPX/BelowSlots.lean) draws a path down by $b-a$ steps, across to the other abscissa and up to its slot. The three pieces meet only at the indicated corners and form an injective unit walk. Disjoint intervals have disjoint horizontal ranges. For a nested pair, the outer vertical legs are outside the inner range and the outer horizontal piece lies strictly lower than the entire inner path. No path visits even the abscissa of a reserved slot. [SlotBudget](TriAPX/SlotBudget.lean) reverses a route if necessary for the backbone order. Its length is $(b-a)(10T+2)$, strictly below $J/2$ for $J=1000T(8k+1)$ and $T\ge1$. Both coordinate magnitudes are less than $J$.

[Route](TriAPX/Route.lean) supplies integer-time reversal, concatenation at a unique common endpoint and conversion of a path of the right length into a fold. The upper connections from strip sockets to slots and the long paths still have to be constructed.

## A shorter route out of each strip

For Lean we replace the fresh-square rearrangement of Section 4 with explicit rectangular paths. Only two boundary orders have to be realized. This changes local P lengths, so all metric checks must use these paths when generating the word. The manuscript is unchanged.

Let $m=2j+2$ be the last column of a label-$j$ strip. The bottom sockets are $(-1,0)$ and $(m+1,0)$, and the top ones have the same first coordinates at height one. In each line below join consecutive sites by a straight segment. Each path begins at its own socket.

| Socket | Subsequent corners and final exit |
|---|---|
| Bottom right | $(m+2,0),(m+2,-2)$ |
| Top right | $(m+3,1),(m+3,-2)$ |
| Top left | $(-2,1),(-2,3),(m+4,3),(m+4,-2)$ |
| Bottom left in $A,D$ | $(-2,0),(-2,-2)$ |
| Bottom left in $B,C$ | $(-3,0),(-3,4),(m+5,4),(m+5,-2)$ |

The [elementary paths](TriAPX/Elbow.lean) are simple unit walks. The two right routes descend on successive columns, and the higher one crosses above the lower one. The longer left routes use successive columns on the left, successive heights above the strip and successive columns beyond both right routes. In $A,D$ the direct bottom-left path stays below the top-left path. [Escape](TriAPX/Escape.lean) checks disjointness by the coordinate inequalities on all segments. Each path intersects the strip rectangle $[-1,m+1]\times[-1,2]$ only at its own socket.

The exits in increasing abscissa order correspond to $a,b,c,d$ in $A,D$ and $a,d,c,b$ in $B,C$. [SocketOrder](TriAPX/SocketOrder.lean) identifies these with the actual endpoints of the two visits, including their direction in the backbone. [EscapedVisit](TriAPX/EscapedVisit.lean) joins the reversed incoming leg, the strip visit and the outgoing leg. The resulting visits are disjoint. They stay within $[-3,m+5]\times[-2,4]$ and touch the bottom line only at their respective exits. Their individual lengths are at most $8j+52$ steps. The visit trace is unchanged with an exact time shift by the incoming leg length.

## Connecting the exits to the slots

[Mount](TriAPX/Mount.lean) assumes $2j+10\le T$ and places strip $r$ at height $H_r=20T(4k-r)$ relative to the slot line. Translate the first exit directly above the first slot. The remaining exits are ordered with total span at most $m+7<10T$, so their slots are farther right. For exit $t=0,1,2,3$, descend from height $H_r-2$ to height $H_r-6+t$, turn right to the slot abscissa and descend to height zero. The first path travels straight down.

[Fan](TriAPX/Fan.lean) verifies each route and the separation rule. For two legs with increasing initial and final abscissas, their bend heights also increase. A hypothetical intersection above the lower bend would lie on the first initial vertical, too far left. Below the higher bend it would lie on the second final vertical, too far right. These cases cover every height. The only common sites of these legs with the upper drawing are the corresponding exits. [MountedVisit](TriAPX/MountedVisit.lean) composes them and proves the two visits of a strip are disjoint.

For $r<s$, all of strip $s$ lies at or below $H_s+4<H_r-6$. This includes its fan. Any intersection with strip $r$ would therefore be on a vertical leg directly over a slot of $r$. But each such slot lies strictly outside the entire slot span of $s$. The distance to that span is at least $10T$ and the drawing of $s$ overhangs by at most $T$. This gives [separation](TriAPX/MountedClear.lean) independent of the labels.

The slot-to-slot walk of one visit has length strictly below $J/4$. Indeed, each fan route costs at most $80Tk$ vertically and $160Tk$ horizontally. The two fans and the path between the exits therefore cost at most $480Tk+8j+52$. [MountedBudget](TriAPX/MountedBudget.lean) checks this bound and the coordinate box. [MountedTrace](TriAPX/MountedTrace.lean) identifies the translated strip subwalk exactly. The time before its first socket equals the sum of the fan length and the local incoming leg length.

[Rack](TriAPX/Rack.lean) indexes these visits in backbone order. A visit meets the slot line only at its two endpoints. Since a lower join lies at or below that line and touches it only at its own endpoints, the slot bijection forces every meeting to be between consecutive ends. [RackJoin](TriAPX/RackJoin.lean) assembles two consecutive visits with their short join. The distance from the last H to the next first H equals the two corresponding socket margins, plus the length of the join, plus two steps. It is at least three and strictly below $J$ since the entire concatenation costs less than $J/4+J/2+J/4$.

The remaining work here includes the two long connections, the outer leads, and composing all visits into the full spelled word.

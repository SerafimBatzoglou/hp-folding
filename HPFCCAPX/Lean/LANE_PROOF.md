# Filling the seven lanes with the compiled triangle words

[Stack.triangle](FccHP/TrioStream.lean) and [Trio.split](FccHP/TrioKeys.lean) trace the AB, AC and BC words of any graph triangle. For any positive bit count $w$, positive packet count $P$, arbitrary vertex code and grid row $u$, they assign the three literal strands to pairwise disjoint sets of visits. Their union is exactly
$$
\{(i,u,z): 0\le i<216wP,\ i\text{ even},\ v\le z<v+7\}.
$$
The entering and leaving lanes are $v+2,v+3,v+4$ for AB, AC, BC respectively. Every assigned visit has the exact sites and HP bonds from the [signed walk proof](SIGNED_WALKS.md). The theorem idle_line gives a straight strand through all odd markers in any specified lane.

## Matching the word clock

Choose marker zero at $X=0$. At each nonnegative index $i$, the next gap is the width of the corresponding cyclic tag. At negative indices use the gap of the incoming arm at zero. Only the gap at $-1$ is needed on that side. [GridClock](FccHP/GridClock.lean) proves the two required gaps for every nonnegative marker, including zero and wraps. This choice leaves the finite visits unchanged and avoids periodicity obligations outside the used range.

Time $t$ represents marker $2t+d$ for parity $d=0,1$. A [Run](FccHP/RunBand.lean) records its literal tag list, the exact occupied lanes at each time of a half-open interval, and the two through lanes at the endpoints. It gives a fold of the corresponding strand word. Concatenation of consecutive intervals on the same through lane uses the step from marker $i$ to $i+2$. The half-open time ranges make the visit sets disjoint, so Grid.Traced.join applies.

[RunClock](FccHP/RunClock.lean) proves that time $108w p+s$ in zero-based packet $p$ produces exactly the tag of local time $s$. Thus every single forward interval has a run on one fixed lane. [RunTriple](FccHP/RunTriple.lean) realizes a full excursion on distinct lanes $a,b,c$ with $a,b$ adjacent and $b,c$ adjacent. Reverse the entire middle pass including the order and signs of its visits. At the far end join the finishes of lanes $a,b$, and at the near end join the starts of lanes $b,c$. These are the two proved grid turns. Each pass has its own lane and is part of this same open walk.

## The lane assignment

Use offsets from $v$. Each consecutive pair of entries in a triple differs by one along the traversal. The regular AB triple is $(2,1,0)$ and the regular BC triple is $(4,5,6)$. The following table describes [LaneBlock](FccHP/LaneBlock.lean) and [BorrowRun](FccHP/BorrowRun.lean). Each interval is in chronological rows of one test.

| Role | Intervals and traversals |
| --- | --- |
| Outer, triple $(a,b,c)$ | $[0,12)$ on $(a,b,c)$ and $[12,18)$ on $(c,b,a)$ |
| Donor, triple $(a,b,c)$ | $[0,3)$ on $(a,b,c)$, $[3,9)$ on $c$, then three triples of length three in order $(c,b,a),(a,b,c),(c,b,a)$ |
| Central | $[0,18)$ on lane 3 |
| Borrower | $[0,3)$ on lane 3, $[3,6)$ on $(3,b,c)$, $[6,9)$ on $(c,b,3)$, then $[9,18)$ on lane 3 |

The borrowing triple is $(3,2,1)$ for an AB donation and $(3,4,5)$ for a BC donation. Thus exactly the two lanes vacated in rows $[3,9)$ go to the center. [ThreeRoles](FccHP/ThreeRoles.lean) proves a disjoint partition of all seven lanes for each of the three possible donor configurations. It checks the actual role functions of all six tests for all eight incident bit triples. All configurations return to the same three through lanes.

## From a test to the graph

[TrioPacket](FccHP/TrioPacket.lean) joins all six tests per bit, then concatenates arbitrary positive lists of these blocks. The same list theorem joins the packets. The three name equalities in Tripartite.Forms ensure that the role functions of the actual three edge streams are exactly those used by the bit proof. Equality of symbols from unrelated vertices poses no problem here. The result does not use the expansion theorem or an injectivity hypothesis on the code.

Run `python3 -B lane_check.py` to recover the lane occupations from the original per-unit signs independently of the proof's interval description. The check covers 6,048 visit keys, 640 turns and 192 seams across the eight bit triples. The separate compiler fixture checks Lean's emitted signed tags.

[Stack.Plan.loss](PLAN_PROOF.md) turns a disjoint collection of such schedules, together with spare strands, into one fold of the compiled word.

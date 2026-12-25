# Recovering the positioned blocks from the binary word

Let the core have inclusive indices $0,\ldots,s$. A [spelling](TriAPX/Spelling.lean) gives a position $x_a$ and a nonnegative integer label $j_a$ for each block of a finite family. The intervals $[x_a,x_a+4j_a]$ are inside the core and the next start is at least three indices beyond the preceding end. Label zero represents a singleton H.

Put $L=(2s+1)^2+1$. Output a list of $2L+s+1$ letters. At index $i$ write H if for some $a$ the index lies in $[L+x_a,L+x_a+4j_a]$ and its displacement from the left endpoint is even. Write P elsewhere. This procedure treats all unused coordinates as actual polar letters. Its scan of each position and each block is explicit in Lean. We still need a machine time analysis and a polynomial bound on $s$ for the reduction.

Every H has index $L+x_a+2k$ for $0\le k\le2j_a$. Indices from one block differ by even integers. Indices from distinct blocks differ by at least three. All H sites are therefore isolated and the two tails meet the strict inequality required in the page lemma.

The [root calculation](TriAPX/BlockIndex.lean) starts with $k=0$, where an H two indices earlier is impossible. At $k+1$ the preceding H at distance two gives the same root by the definition of the backward scan. Thus each block starts at its specified base, and different bases have different roots. The scan finds no additional starts. Bijection with the $2j_a+1$ offsets gives the exact block cardinality. The blocks partition the H indices, so
$$
    \#\mathrm{starts}=\#\{a\},\qquad h=\sum_a(2j_a+1).
$$
The [markers](TriAPX/SpellCount.lean) are precisely the positive labels, with equal block cardinalities precisely for equal labels.

## Triples and the upper bound

For each [triple](TriAPX/Triples.lean) of positive label $j$ starting at $x$, put the three blocks at $x,x+3,x+6+4j$ with labels $0,j,0$. A next triple can start at $x+9+4j$ or later. This realizes the exact two-P internal gaps, including when the gap between triples is minimal. If there are $a$ triples, the number of starts is $3a$ and $h=\sum(2j+3)$. When $a$ is even, the integer
$$
  U=\left\lfloor (4h-3a)/2\right\rfloor
$$
read from the binary word satisfies $D=2(U-S)$ for every fold of score $S$. The elementary isolated-H bound gives $S\le U$. If every label is at most $b$, then $U\le a(4b+6)$.

For $n\ge1$ clauses, $N\le147n$ columns and $q\le47n+1$ rows before the floor, the prescribed inventory has
$$
    a=22(200n)+2(N+q+200n)+8(N+95n)\le7126n.
$$
This count is even. [Triples.upper](TriAPX/Ceiling.lean) proves the manuscript's $U\le 8000(4b+6)n$ for words with that inventory. It remains to place all these triples so the geometry, every measurement and the intended score are realized on this same word.

## The actual strip walk

Let $j>0$, $m=2j+2$ and $d=4j+8$. For a bottom visit from left to right, time $0$ is the left socket. Use the following integer coordinates.

| Times $i$ | Site |
|---|---|
| $0,1$ | $(i-1,0)$ |
| $2,3$ | $(i-3,-1)$ |
| $4,\ldots,4j+5$ | $(\lfloor i/2\rfloor-1,-(i\bmod 2))$ |
| $4j+6$ | $(m,-1)$ |
| $4j+7,d$ | $(i-2j-5,0)$ |

The two sockets are $(-1,0),(m+1,0)$ and the number of steps is twice their separation. Within the central range, successive pairs of steps go down then diagonally up. The two end patterns use the horizontal, vertical and diagonal steps. The central sites occupy columns $1,\ldots,m-1$ once on each of their two rows. The end patterns occupy the disjoint column sets $\{-1,0\}$ and $\{m,m+1\}$ without repetitions. [StripPath](TriAPX/StripPath.lean) checks the inequalities and step transitions, including all endpoints.

Time $i$ is H precisely at $1$, at even times $4$ through $4j+4$, and at $4j+7$. These times give the entire horizontal row from $0$ to $m$. [Socket](TriAPX/Socket.lean) proves this pattern against the global word at the translated indices beginning one site before the first H. Other triples cannot enter even the two socket positions by the separation inequality.

The change $i\mapsto d-i$ preserves this pattern. For the upper visit use the half-turn $(x,y)\mapsto(m-x,1-y)$. Its rows have heights one and two, so the two visits are disjoint regardless of reversal. [Visits](TriAPX/Visits.lean) proves simplicity, adjacency and coverage. [PlacedStrips](TriAPX/PlacedStrips.lean) derives the hypotheses of the strip scoring theorem for any fold tracing these paths up to adjacency-preserving injections. The crucial cross-strip check follows from injectivity of the fold and disjointness of the socket intervals.

For a [single pair](TriAPX/StripFamily.lean), choose the minimum two-P gap and join the right sockets vertically. Both remaining polar tails run left at the two distinct heights zero and one. Every tail site beyond a socket has first coordinate strictly below $-1$. [SingleStrip](TriAPX/SingleStrip.lean) verifies the resulting injective walk even with unbounded straight tails. Restricting to the spelled list yields an explicit fold attaining the upper bound $8j+9$ for every positive $j$.

## One common word at all displacements

Take any completed unit with $4k$ strips and $8k$ visits as in [HEXAGON.md](HEXAGON.md). Use $(a,t)$, consisting of the physical strip number and one bit for the side, as the triple identifier. [PairOrder](TriAPX/PairOrder.lean) proves a bijection to the visits in backbone order by reading the appropriate coordinate of the two visit times. At both visits the lookup returns the same strip, label and translation.

For each visit let $\tau$ denote the starting time at its first polar socket, counted from the incoming terminal. [UnitText](TriAPX/UnitText.lean) sets $s$ to the walk length and puts the first H of that triple at $\tau+1$. The final socket is at $\tau+4j+8$, strictly before every later first socket, hence two distinct triples are separated by at least two P letters. The two terminal sites are polar as well. This gives a valid input to the original binary list constructor. The lengths, first H positions and tags agree identically for every allowed horizontal shift at fixed radius and rack. Consequently the entire list, including both quadratic P runs, agrees.

[DrawnText](TriAPX/DrawnText.lean) proves the exact two translated strip traces in this indexing. The displacement need not be the one used to generate the word. [RouteVisits](TriAPX/RouteVisits.lean) transfers traces to any fold agreeing with this path after the initial padding. This uses the actual list index of each socket and the fact that both sockets lie inside the indicated core.

With both ports on the baseline, extend the path straight left from the first port and straight right from the last. [OpenEnds](TriAPX/OpenEnds.lean) checks simplicity for all integer times since the two added rays avoid the entire finite path and one another. Restrict to the actual word, offsetting the time by the first padding length. The result is an unrestricted fold. [Outer.slide_value](TriAPX/SlidingScore.lean) proves that its score and the optimum of the same word are both
$$
                     \sum_{a=0}^{4k-1}(8j_a+9).
$$
This is a standalone unit with its own tails. For insertion into a longer construction the relevant result is the trace on the unpadded interval. The outside path will then come from the surrounding drawing.

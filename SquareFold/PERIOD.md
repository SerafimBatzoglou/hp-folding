# Three eighths for piecewise periodic spacings

A short gap between consecutive H's of one index parity has two
backbone steps. Any longer gap of that parity is long. The lengths
of the long gaps may vary independently.

In a linear HP word let \(m\) be the smaller H count by index parity.
Keep the first \(m\) H's of each parity for planning. In each of
the two linear lists separately, divide the \(m-1\) gaps into pieces.
Each piece must be a prefix of a repeating short/long pattern of
length five with at most two long entries per period. Phases and
patterns can change at every piece. A single gap is always allowed.
Write \(b\) for the **total number of pieces** across both lists.
The empty list needs no pieces. In the combined list of \(2m\)
selected H's put \(c=1\) if entries \(m\) and \(m+1\) are consecutive
on the backbone, otherwise zero. Set \(c=0\) for \(m=0\).

**Theorem.** [The interval algorithm](SYNC.md#a-polynomial-algorithm-choosing-the-groups)
gives a fold with score \(V\) satisfying
\[
                   10V \ge 8(m-c)-6-7b.                         \tag{1}
\]
In particular it gives an exact three-eighths approximation whenever
\[
                         m\ge 14b+27+16c.                        \tag{2}
\]
There is no restriction on the number or order of parity runs,
adjacent H's, excess H's of the larger parity, or tails. The solver
does not need a partition. A minimum-piece partition can be found
separately by minimizing over the last piece of every prefix.

## Local proof

Take two pieces of the same positive length \(t\) in the reading
directions of the two arms. A reversed piece or a subpiece still has
a permitted period, with a possible phase change. Even with no
incoming ray promise we can consume **both pieces in full** and earn
at least
\[
                         (8t-7)/5                               \tag{3}
\]
additional contacts. The moves are the links, slides and doubles of
[WEIGHTED.md](WEIGHTED.md#geometry).

Write \(t=n+5k\) with \(1\le n\le5\). There are sixteen possible
periods per side and five values of \(n\). For each of these 1,280
cases the following certificate works. Choose a prefix length
\(i\in\{0,1\}\) and a ray mask \(s\in\{0,1,2\}\).

1. From no ray promise, consume the first \(i\) gaps on each side
   for gain \(p\), leaving at least the rays \(s\).
2. From mask \(s\) consume the next five gaps per side and earn
   at least eight while leaving at least \(s\) again.
3. From \(s\) consume gaps \(i+1,\ldots,n\) per side for gain \(q\),
   with \(5(p+q)\ge8n-7\).

Repeat step 2 exactly \(k\) times. Periodicity ensures the same
phases whenever it starts and the correct phases for step 3.
Any extra ray promises may be forgotten. This proves (3).

[check_period.py](check_period.py) computes the best values by
consuming a first move and recursing on the remaining lists, keeping
separate maxima for the four final ray masks. Only empty lists on
**both** sides allow stopping. A target mask accepts any superset.
The first successful choices of \((i,s)\) have counts 1,090 for
\((0,0)\), 155 for \((1,0)\), 20 for \((1,1)\) and 15 for \((1,2)\).
[audit_period.py](audit_period.py) independently checks those four
options by a forward recurrence using physical lengths two and four.
Only the short/long distinction affects move feasibility.

## From pieces to a full fold

Split the combined selected H list into two halves of size \(m\).
For each parity \(p\) take all sites of parity \(p\) in the first
half in forward order and all sites of the opposite parity in the
second half in reverse order. These are two arms of equal length
since the full list is balanced. The two choices of \(p\) use
\(m\) pairs in total, in separate candidate drawings.

If the two innermost sites are consecutive along the backbone,
delete the last pair of that choice. This can happen only at the
middle cut, for at most one choice, at cost \(c\). All remaining
inner caps have length at least three. The outside caps cross the
padded seam and also have length at least three. The lists of each
parity are consecutive within each arm even in the original word
because only a final surplus of that parity was omitted. The interval
algorithm can therefore follow these plans. All original sites are
placed, including deleted pairs and omitted H's.

In each candidate, align the gap lists at equal ranks and overlay
their piece boundaries. With \(u,v\) nonempty pieces on the two sides
of a positive length list, the overlay has at most \(u+v-1\) pieces.
Over the two candidates there are at most \(b\) overlay pieces.
Indeed each original parity list splits at the middle, increasing its
piece count by at most one. If both candidates have gaps, subtract
one at each overlay. If only one has gaps then its two sublists are
each taken from an unsplit original partition by restriction to one
interval, so it uses at most \(b\) pieces as well.

For a nonempty candidate with \(q\) remaining pairs and \(a\) overlay
pieces start with one rung, then use (3) on the \(q-1\) gaps per side.
The score times five is at least \(8q-3-7a\). This lower bound also
holds for an empty candidate. Sum over both choices and take the
better drawing to get (1). Since \(\mathrm{OPT}\le2m+2\), condition
(2) suffices.

## Application to the separated matching obstruction

In the [family limiting our earlier estimates](LIMIT.md), write
\(r\) for the runs per parity in the original necklace with \(n\)
beads of each color. Each internal run uses one allowed pattern.
Each join between runs of a given parity can use its own singleton
piece. Hence \(b\le4r-2\), \(c=0\) and \(m=Kn\). Since \(r\le n\),
\(K\ge60\) gives \(m\ge56r-1\), enough for (2). Thus the algorithm
meets the actual goal on this entire family from that scale on,
including the necklaces used in the upper bound on the old estimates.

The audit also checks the half-list inequality and physical contacts
on 2,474 inputs with 2,972 nonempty drawings. It compares to the
interval optimizer on 2,130 inputs and includes 27 large examples
satisfying (2). See [STATUS.md](STATUS.md#reproduction).

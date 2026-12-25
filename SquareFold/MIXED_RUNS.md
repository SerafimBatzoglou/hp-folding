# Reflected runs with arbitrary backbone HH edges

**Theorem.** Color the H's of a finite linear word by index parity.
Suppose both colors occur and every run of a single color in the
circular H list has size **two through eight**. Then the polynomial
algorithm [solve.best](solve.py) attains at least three eighths of
the optimum score with both ends free. There is no restriction on
the number of runs or on spacings between H's. In particular, changing
colors across an HH edge is allowed.

We first give a stronger input-dependent result with no upper limit
on run sizes. Its proof is purely geometric and combinatorial. Only
the last step of the two-through-eight corollary uses a computer.

## Exact sum of guaranteed scores

Assume every run has size at least two. Write their sizes in circular
order as \(x_0,y_0,\ldots,x_{r-1},y_{r-1}\). Mark each run boundary
where the last H before it and the first H after it are consecutive
in the **linear** word. Let \(h_0,h_1\) count marks before x and y
runs, respectively. Put
\[
 Z=\sum_{i,j}\min(x_i,y_j),\qquad
 W=Z+r^2-\sum_{b=0}^1 h_b(r+1-h_b).
\]
Then [mixed_runs.py](mixed_runs.py) constructs a fold of score at least
\(\lceil W/r\rceil\). For example this proves the target whenever
\(W>r(\lceil3(2m+2)/8\rceil-1)\), where \(m\) is the smaller H count.

Append two P's to even length and three to odd length as in
[CHAIN.md](CHAIN.md#rung-paths). Number the runs from 0 through
\(2r-1\), with the boundary just before a run given the same number.
For a cut \(s=0,\ldots,r-1\), pair run \(s+k\) with \(s-1-k\)
modulo \(2r\) for \(0\le k<r\). Read them away from the cut, one
forward and one backward. These paired runs form the blocks of a
nested rung list. In each block take the shorter length \(q\) as
the number of rungs. **Keep both extremes in each run**, for instance
by using the first \(q-1\) sites and the last. This is possible
precisely because \(q\ge2\). The first and last rungs of the whole
list are covalent exactly at marked boundaries \(s,s+r\). A unit cap
is just the horizontal backbone edge. It contributes zero and leaves
both outside rays clear when starting the drawing.

Write \(S_s\) for the sum of the \(q\)'s and \(C_s\) for the number
of marked cap boundaries. The switch just before block \(k\),
\(1\le k<r\), crosses boundaries \(s+k,s-k\). Call the switch
mixed when just one of the two is marked. Let \(M_s\) be the number
of mixed switches. We claim a score of at least
\[
                     S_s+r-M_s-C_s.                         \tag{1}
\]

### One extra contact per segment

Break the list at every switch which is not mixed, making \(r-M_s\)
segments. At each break both advances are one, or both are odd and
at least three. The straight or height-three switch P is legal from
any state and restores both clear rays. The initial cap also gives
both clear rays.

Number the switches **inside** a segment starting with 1. For each
odd switch use B, the one-row switch in [CHAIN.md](CHAIN.md).
It earns one additional contact on the nonunit side. For each even
switch drop the **last rung of the preceding block**. That block
retains at least one rung, including its first. Both advances at
the even switch have now increased by positive even lengths, so
they are at least three. Use P to restore both clear rays. This
costs exactly one listed rung. No other switch or cap changes its
endpoints. In particular the final block of the segment is intact.

Use even links within a block, preserving clear rays when given
and needing no clear ray otherwise. Thus every B gets both rays.
With an odd number of switches there is one more B than dropped
rung. With an even number, including zero, they cancel but we enter
the last block clear. Use a Z slide on its first internal transition
to earn one contact. This is possible since it has at least two
rungs. In all cases the net gain is one.

The bonus edges remain noncovalent even with unit caps. For B the
long advance has length at least three and the complementary arc
contains the other advance and the two intervening arcs, each
positive. For Z either arc between the touching H's contains an
even advance and at least one more step. These are distinct new
edges by the construction. The ending U above the last rung uses no
outward ray and is allowed to have length one. Delete the appended
P's. This proves (1) for the actual linear word.

### Sum over cuts

Each pair of opposite runs occurs in just one cut since their
indices sum to \(2s-1\bmod 2r\), so \(\sum_s S_s=Z\).
Each boundary is used as a cap once. Every unordered pair of
distinct boundaries of the same parity occurs as the two sides
of one switch. Indeed their sum is \(2s\bmod 2r\), which specifies
the cut. The displacements from that cut are \(k,-k\) modulo
\(2r\), with exactly one in \(1,\ldots,r-1\). Thus
\[
 \sum_s C_s=h_0+h_1,\qquad
 \sum_s M_s=h_0(r-h_0)+h_1(r-h_1).
\]
Summing (1) gives exactly \(W\). Take the best cut and draw only
its schedule. With \(h\) H's and word length \(n\), this takes
\(O(rh+n)\) time and \(O(n)\) working space. The original algorithm
also includes the [nested rung search](CHAIN.md) used below.

## Proof for sizes two through eight

By [UNIVERSAL.md](UNIVERSAL.md) assume \(m\ge17\). Let \(e=0\)
if the two color counts are equal and \(e=1\) otherwise. The
[degree bound](SPARSE.md#parity-and-ends) on the original optimum
is \(2m+1+e\). Write
\[
               g=\lceil(6m+3+3e)/8\rceil .
\]
For bounding \(Z\) we may reduce the larger total to \(m+e\),
keeping each run of size at least two since \(m\ge2r\). This only
decreases the sum of minima. We always use
\[
                  W\ge Z+r^2-2\lfloor(r+1)^2/4\rfloor .
\]
For \(2\le x,y\le8\) we have
\(\min(x,y)\ge2+(x-2)(y-2)/6\). Consequently
\[
 \frac Wr\ge 2r+\frac{(m-2r)^2}{6r}+r-\frac{(r+1)^2}{2r}
 =\frac{3m}{4}+\frac{5r}{32}-1-\frac1{2r}
                     +\frac{(m-17r/4)^2}{6r}.
\]
For \(r\ge12\) this gives at least \(3m/4+3/4\), as required.

### Finite boundary

[check_mixed_runs.py](check_mixed_runs.py) verifies the following
remaining ranges by integer arithmetic and interval optimization.

1. For \(1\le r\le11,\ \max(17,2r)\le m\le8r,\ e=0,1\)
   with \(m+e\le8r\), first minimize \(Z\) by concentrating each total
   as much as possible. Start with all twos and fill one run at a time
   up to eight. This is valid because for fixed opposite lengths the
   sum of minima at a run is concave in that run length. Moving a unit
   from a smaller or equal entry to a larger entry within the allowed
   range never increases the sum. Apply this to each color in turn.
2. If the resulting bound on \(W\) is not strictly above \(r(g-1)\),
   enumerate nonincreasing partitions of the totals with the allowed
   lengths, testing the same inequality with their exact \(Z\).
   For every remaining partition pair, enumerate all distinct orders,
   keeping only a largest cyclic rotation of the first. Simultaneous
   rotation leaves the problem unchanged.
3. For each such order mark **all** changes of color as unknown
   and use the robust [interval test](UNIVERSAL.md#a-lower-bound-valid-for-every-completion)
   of [check_universal.cpp](check_universal.cpp). All 204,614 orders
   have guaranteed value at least \(g+1\). Thus even the weaker target
   \(g\) holds. These intervals are on a subsequence of the original
   H list of sizes \(m,m+e\). Their unit indicators and physical
   spacings are covered regardless of which majority H's were omitted.
   The solver's full chain search contains every such nested choice.

| Runs of each color | Remaining \((m,e)\) | Orders |
|---:|---|---:|
| 4 | (17,0), (17,1), (18,1), (20,0) | 2,826 |
| 5 | (18,1), (20,0), (21,0), (21,1), (22,1) | 27,040 |
| 6 | (24,0), (25,0), (26,1) | 80,773 |
| 7 | (29,0), (30,1) | 93,975 |

The [independent coordinate checks](check_mixed_runs.py) verify
every claimed edge, self-avoidance, all steps and the exact sum
identity on 320,352 drawings from 90,940 words. See
[STATUS.md](STATUS.md#reproduction) for commands. Only the proof
uses the finite search. The returned fold is computed in polynomial
time on the input.

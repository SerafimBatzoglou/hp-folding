# Weighted color changes and a deficit of four partner units

Let a linear HP word have no HH and suppose X is an index parity
whose H sites are at least four indices apart. Write \(x,y\) for
the numbers of X and Y sites and \(m=\min(x,y)\). Within the Y
list, greedily pair sites at backbone distance two. Let \(s\) be
the number of pairs. Each contributes a single S unit and each
remaining Y contributes one L unit, giving \(B=y-s\) partner units.

**Theorem.** The polynomial algorithm [solve.best](solve.py)
achieves three eighths of optimum with both ends free whenever
\[
                            y-s\ \ge\ m-4 .                        \tag{1}
\]
In particular this permits four disjoint pairs at any locations
on the Y side, regardless of the parity counts. If there are
surplus Y's, each surplus site allows one additional pair in (1).
The statement imposes no bound on the number of H's, the positions
of the endpoints or the lengths of the gaps between clusters.

## A weighted junction inequality

On a circular list with \(A\) X's and \(B\) units (S or L),
a nested matching pairs X with S for value two and X with L for
value \(3/2\). Let \(W\) be its maximum value. Assume \(A,B>0\)
and write the runs of X and of units as
\(X^{a_1}Y^{b_1}\cdots X^{a_r}Y^{b_r}\), temporarily using Y
for either type. Define
\[
 J=\sum_{i,j}\min(a_i,b_{j-1})\min(b_i,a_j).
\]
Then
\[
         4(A+B)W\ \ge\ 2A(3B+s)+3J+\mathbf{1}_{s>0}.              \tag{2}
\]

Use the two opposite readings and the partition at tile boundaries
in [S33](JUNCTIONS.md#exact-sum-of-the-improvements). Work in
half-units, valuing S at four and L at three. Keep the value of all
opposite columns. Their sum over all shifts is \(2A(3B+s)\).
Within each linear piece, any opposite columns all have the same
orientation. With \(p\) columns XX and \(q\) columns YY, the other
columns can supply \(\min(p,q)\) extra pairs of that orientation.
Indeed retain all the original partners of the opposite columns
and also that many partners of the YY suffix. Pair these in order
against X's from the XX prefix and the opposite columns. If there
are no opposite columns, either orientation works. By S33 the
extra pair count summed over shifts is \(J\), each worth at least
three. If there is an S, align the start of its unit run with the
start of the reversed copy of the same unit run. The overlap of
these two tiles has simultaneous changes, so has at least one XX,
the entire unit run as YY and no opposite columns. One extra
partner here can be that S, giving the additional half-unit.
Take the best shift and keep the heavier half by the
[two-copy lemma](JUNCTIONS.md#from-two-readings-to-one-circle).
This proves (2).

Another sufficient bound, used in the computational checks, follows
when \(A>B\). If \(H\) is the largest total half-unit weight of
partners in any \(A-B\) consecutive tokens, then
\[
                            4W\ge 3B+s+H .                         \tag{3}
\]
Take two intervals of length \(A\) whose union is the circle and
whose intersection is such a maximizing interval. All partners
of either interval can be matched to all X's of its complement
in reverse order, by equal counts. Their two weights total the
right side in half-units.

## Enough units

For the folding claim use \(A=x\) and the [two-direction
construction](FLOOR.md) giving at least \(\lfloor W\rfloor\)
contacts. We may assume \(m\ge19\) by [S14](CHAIN.md), \(r\ge4\)
by [S23](THREE_RUNS.md), and \(s>0\) by [S2](SPARSE.md).
Indeed grouping Y's leaves the circular run count unchanged.
Let \(G=\lceil3U/8\rceil\) for the [degree bound](SPARSE.md#parity-and-ends),
so \(U\le2m+2\). The early return in the combined solver is exact
on its family.

If \(B\ge m\), take \(m\) X's and \(m\) units including one S.
When \(m\) is odd, consider the two length-\(m\) intervals starting
and ending at that S. Their partner counts total at least \(m\)
because they cover all but one position, counting S twice.
One gives at least \((m+1)/2\) partners including S against X's
on the complement. Thus \(W\ge3(m+1)/4+1/2\).
For even \(m\), an unbalanced half gives at least \(m/2+1\) pairs.
If all halves are balanced, the two halves coincide position by
position by sliding the cut. Start a half with X just after a unit.
Match all X's in that half against all units in the other, and
insert the final unit of the first against the first X of the
second as an innermost pair. Thus \(W\ge3m/4+3/2\). In each
residue the floor suffices for \(G\).

## One to four missing units

It remains to consider
\[
       A=m+u,\quad y=m+v,\quad uv=0,\quad
       B=m-z,\quad 1\le z\le4,\quad s=z+v.
\]
Put \(c=4G-2-3m\). Since \(W\) is half-integral, it suffices to
give \(4W>3m+c\). By (2) it suffices to show
\[
 3J\ \ge\ (z+2c)m-cz +u(4z+c-3m)-2mv .                            \tag{4}
\]
The strict inequality on \(4W\) will come from \(s>0\).

The degree bound gives upper bounds \(2,3,4,1\) on \(c\)
in residues \(0,1,2,3\) of \(m\), respectively. When \(u=v=0\),
[S48](EITHER.md) covers opposite H endpoints. Otherwise in this
balanced case one parity has no H endpoint and \(U\le2m\), so
\(c\le1\). Thus the right side of (4) is at most

* \(10m-16\) when \(m\equiv2\bmod 4\),
* \(8m-12\) otherwise.

Indeed it increases with \(z,c\). In the unbalanced case at
\(z=4\), the subtracted amount is at least \(2m\) for \(v\ge1\)
or for \(u\ge1\) with \(m\ge16+c\). The latter holds for \(m\ge19\)
using the residue bounds. In the balanced case use \(c\le1\)
directly.

## A lower bound for the junction sum

Let \(C=\lceil2G/3\rceil-1\). A run longer than \(C\) can be
matched directly to that many tokens of the opposite type on its
complement, taking only \(C+1\) of the run. Both totals are at
least \(C+1\) since \(m\ge19\) and \(C\le(m+1)/2\). This gives
\(W\ge G\). We may therefore assume all \(a_i,b_j\le C\).
Write \(M=\sum_{i,j}\min(a_i,b_j)\). For positive integers the
product of two numbers is at least their sum minus one. Also
\(\min(a,b)-1\ge(a-1)(b-1)/(C-1)\) in our range. Thus
\[
 J\ge 2M-r^2\ge
       r^2+\frac{2(A-r)(B-r)}{C-1}
 \ge   r^2+\frac{2(m-r)(m-4-r)}{C-1} .                            \tag{5}
\]
For the last inequality, if \(r>m-4\) and \(r\le m\) the
last product is nonpositive. Here \(r\le B<m\).

Use \(C\le(m+1)/2\), improved to \(C\le m/2\) for \(m=2\bmod4\).
After either substitution the last expression increases for
\(r\ge4\), by differentiation. At \(r=4\) the resulting bounds are
\[
 \begin{array}{ll}
 3J\ge12m-84+252/(m-1)>8m-12 & (m\ge19),\\
 3J\ge12m-72+144/(m-2)>10m-16 & (m=2\bmod4,\ m\ge26).
 \end{array}
\]
At \(m=22\) and \(r\ge5\), (5) gives \(J\ge25+2(17)(13)/10>68\).
For \(r=4\) reduce the totals to 22 and 18, keeping entries
positive and bounded by 11. The sum \(M\) is separately concave
and symmetric in the two lists. Moving mass from smaller entries
to larger ones until one reaches 1 or 11 can only decrease it.
The resulting lists are \((11,9,1,1)\) and \((11,5,1,1)\), giving
\(M\ge42\) and \(J\ge68\). Hence \(3J\ge204=10m-16\) even here.
This proves (4) and the theorem.

## Checks

Run `python3 check_junction_weight.py`. This compares (2) and,
when applicable, (3) with the full interval optimum on 87,316
token circles, including all ternary strings of length at most
ten with both types. It checks 2,120 pairs of partitions in the
exceptional calculation and independently recounts 800 folded
walks. No solver change beyond the two endpoint choices in S48
is needed. The proof relies on the earlier computer-assisted
results and is pending external review and formal verification.

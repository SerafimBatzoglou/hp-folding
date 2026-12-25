# Counting the ends of H blocks on arbitrary HP strings

Work with the ordinary four-neighbor square grid. A fold of a finite
linear HP word is a self-avoiding unit-step walk, with both ends free.
Only adjacent H's at nonconsecutive indices score.

Let \(b\) be the number of maximal **linear** H blocks of length at
least two, regardless of their lengths. Let \(g\) count H sites with
**no H two steps away**, in either direction. A missing residue past
the end counts as P for this test. Set \(J=2b-g\).

**Theorem.** The polynomial-time algorithm [solve.best](solve.py)
achieves at least \(3\,\mathrm{OPT}/8\) whenever
\[
                              J\ge 8 .                             \tag{1}
\]
There is no restriction on the counts by index parity, the HPH
pattern, the number of HHH triples or the terminal letters.

For example, the string HPHHPH supplies one block and every H has
a neighbor two steps away. Use four such pieces and arbitrarily
many HPH pieces in any order, separated by at least two P's. This
gives \(J=8\) even though nearly all H sites may have no **immediate**
H neighbor. In general the test permits up to \(2b-8\) sites with
no H two steps away, including sites deep in the word.

The proof gives an additive bound on **every** word, plus two new
linear-time tests using gap counts. It strengthens the analysis of
the existing [marked-arm algorithm](marked.py). The algorithm itself
needs no change. The unrestricted approximation problem stays open.

## A local bound that counts single marks

Use the padding of [S44](MARKED.md), two P's at even length and
three at odd length. Take two disjoint arcs of this circle. On one
arc read H's of one index parity forward and on the other read H's
of the other parity backward. Pair \(q\ge1\) consecutive sites on
each list, in those orders. A rung joins two such paired sites.
Each transition consists of a positive even advance on each arm.

For an advance of two steps, give it label S or T according as the
middle residue is P or H. For any longer advance mark each of its
first and last interior residues that is H. Give it label 0, 1, 2
or 3 for neither, first only, last only or both. Let \(w_i\) be
the number of marks on label \(i\), zero for S and T.

Choose a capacity \(r=1\) or \(2\), constant over the drawing. Each
arm has a counter initially at **any** integer from zero to \(r\).
Add one for any long advance and subtract one for S or T. Clip the
result to \([0,r]\). Write \(u,v\) for the indicators that the
respective updates on the two arms exceeded \(r\) before clipping.
For transition \((i,j)\), put
\[
\begin{aligned}
 L &= w_i+w_j+[i=j=\mathrm T],\\
 P_1 &= L-[u\lor v],\\
 P_2 &= L-[\{i,j\}=\{0,3\}]-[u\ne v].
\end{aligned}
\]
At capacity two, simultaneous overflows cost nothing. A single mark
can be credited even when its opposite gap has no mark.

**Arm lemma.** Write \(c\) for the number of covalent rungs. For
either fixed capacity the optimizer constructs a walk of score
\[
                         2V\ \ge\ 3q-1-2c+\sum P_r .              \tag{2}
\]
Only the two caps can cost rungs. The \(q-1\) transitions, their
geometric bonuses and the closure use [the paths of S44](MARKED.md#moves).
In particular a rise from a long gap can use the first or last
mark to put that H next to the distant endpoint of its own gap.
Their separation is at least three steps. The two upper and lower
U caps include the unused residues, with a unit cap just one edge.
Removing the padding leaves an injective drawing of the full word.

### Finite proof

Store two alternative complete drawings of each prefix. Every drawing
has a horizontal top rung with everything above empty and an indicated
subset of the two outer rays at the rung free. For an unordered pair of
promised ray masks store an attainable lower bound on
\[
           B_1+B_2-\sum(1+P_r),
\]
where \(B_1,B_2\) are the bonuses in the two drawings beyond the
rungs. They may coincide. Both masks start full so all weaker promises
have bound zero. There are ten entries including equal masks.

On every new pair of labels, update both counters. For each surviving
entry choose one allowed S44 move for each drawing, independently.
If their respective bonuses are \(s,t\), offer the old bound plus
\(s+t-1-P_r\) for the two new masks and every weakening. Take the
largest offered bound per entry, clipping above one and dropping
bounds below minus one. No operation increases a guaranteed bound
without a witness. The two masks can be exchanged since the gap
streams and counters are identical for the two drawings.

The following complete state searches start from **all** initial
counter pairs. For every successor they verify an entry at least
zero with no ray promises. Thus at least one drawing has bonus
at least \(\sum(1+P_r)/2\) on every finite input. Adding \(q-c\)
proves (2). All arithmetic in these checks is integral.

| Check | Capacity | Reachable states | Transitions |
|---|---:|---:|---:|
| [Unordered pairs](check_boundary_marks.py) | 1 | 62 | 2,232 |
| Unordered pairs | 2 | 231 | 8,316 |
| [Ordered replay](replay_boundary_marks.py) | 1 | 589 | 21,204 |
| Ordered replay | 2 | 2,576 | 92,736 |

The replay uses exact ordered output masks without weakening,
the separate [move definitions](check_ledger.py), explicit price
tables and truncation to the interval from minus two to two.
Both searches try all 36 label pairs at every state. For a given
word the ordinary four-mask optimizer maximizes the bonus directly
and hence does at least as well as either of the maintained drawings.

## All cuts and a linear-time evaluation

Let \(a\ge m\) be the counts of H's on parities X and Y, respectively.
Write \(d=a-m,\ h=a+m\) and let \(u\) now denote the number of
covalent HH edges in the whole word. Assume \(m\ge1\).
Use all \(h\) cuts in the cyclic H list. Pair every X of the next
\(m\) sites to the Y's of the complementary arc in reverse order.
These counts agree. By [the S44 bijection](MARKED.md#every-ordered-pair-appears-once)
every X–Y pair occurs once, giving \(am\) rungs and \(u\) covalent
rungs. Write \(n_+\) for the number of nonempty cuts.

Run the counters periodically on the full X and reversed Y lists.
Starting at zero and iterating whole laps stabilizes in at most
\(r+1\) laps by monotonicity. Each site now has an outgoing label
and overflow flag. Compute \(Q_r\) by summing \(P_r\) over the
product of the two lists, and \(E_r\) by summing it just on the
last rung of each nonempty cut. Formula (2) applies with the
periodic initial counters of each cut. Its transitions use all
outgoing pairs except the indicated last rungs, so
\[
           2hV\ge3am-n_+-2u+Q_r-E_r.                             \tag{3}
\]
Here and below \(V\) is the largest score available to the
marked-arm algorithm. The correction \(E_r\) can be negative.

The product uses only histograms. For each boundary just after
the first \(m\) H's of a cut, the last rung of a nonempty list
consists of the preceding X and the following Y, including the
sites immediately beside the boundary when appropriate. Prefix
counts give these ranks in constant time per cut. Thus (3) takes
linear time. For example with \(P,Q\) overflows on the two lists
the total capacity-two overflow charge is \(mP+aQ-2PQ\).
Computing the best physical drawing still takes polynomial time.

## A count bound without gap histograms

Assume \(m\ge2\). Let \(t_X,t_Y\) count T gaps on the respective
parity lists. Put \(T=t_X+t_Y\). Let \(M_X,M_Y\) count marks, and
\(g_X,g_Y\) count sites contributing to \(g\). Put
\(r_X=M_X-g_X,\ r_Y=M_Y-g_Y\). Each block of length \(k\ge2\)
contains \(k-1\) covalent HH edges and \(k-2\) T gaps. Each HH
edge supplies one potential mark on each parity, with two of
that parity's potential marks used up by each T. Hence
\[
 u=b+T,\quad M_X=b+t_Y-t_X,\quad M_Y=b+t_X-t_Y,\quad r_X+r_Y=J.
\]

We claim the following estimate with \(R=\max(0,t_Xt_Y-2\min(t_X,t_Y))\).
\[
         2hV\ \ge\ 3am-3h+(m-2)J+d r_Y+R .                        \tag{4}
\]

Use (2) at capacity one, **starting afresh at zero** on both arms
of every cut. Overflow occurs exactly at the second of two
successive long gaps. Their common site has no H two steps away.
Each X appears \(m\) times but is first at least once and last
at least once in distinct cuts. Indeed put it at the first or
last of the \(m\) positions of the first arc. The corresponding
statement for Y uses \(a\) positions. Neither arm endpoint incurs
this cost. Charging separately on both sides therefore costs at
most \((m-2)g_X+(a-2)g_Y\).

An X gap with \(z\) intervening Y sites has rank distance \(1+z\)
on the H circle. Among the \(m\) occurrences of its start, at most
\(1+z\) miss that outgoing transition. Thus missing marks cost at
most \(M_X+2(m-t_X)\) in total. Indeed the \(z\)'s sum to \(m\),
each T uses one intervening Y and carries no marks, and every
other gap has at most two marks. The reverse Y list similarly
costs at most \(M_Y+2(a-t_Y)\). Finally each T has rank distance
two, so among the \(t_Xt_Y\) potential simultaneous T transitions
at most \(2\min(t_X,t_Y)\) are missed. At least \(R\) survive.

Summing (2), replacing \(n_+\) by \(h\), gives
\[
\begin{aligned}
 2hV\ \ge{}& 3am-h-2u+m M_X+a M_Y-(2b+2h-2T)\\
           &-(m-2)g_X-(a-2)g_Y+R .
\end{aligned}
\]
Substitution yields (4).

### Eliminating the remaining parity dependence

Each X site contributes its incident marks minus its possible
charge in \(g_X\), at most one. Indeed two marks require both
gaps long and hence the charge. A site with no immediate H
neighbor has no marks and contributes at most zero. The number
of X sites in nonsingleton blocks is \(b+t_X\), since each
such block with \(k\) X sites gives \(k-1\) X gaps of type T.
Consequently
\[
 r_X\le b+t_X,\qquad r_Y\ge b+t_X-m .
\]
For the second inequality, the starts of the \(t_Y\) Y gaps
of type T are distinct Y sites excluded from \(g_Y\). Thus
\(g_Y\le m-t_Y\). Substitute \(M_Y=b+t_X-t_Y\).

Subtract to get \(r_X-r_Y\le m\), so
\(r_Y\ge\lceil(J-m)/2\rceil\). Also \(r_Y\ge-g=J-2b\).
We may therefore replace \(d r_Y+R\) in (4) by
\[
              d\max\{b-m,J-2b,\lceil(J-m)/2\rceil\}.
\]
[boundary_marks.py](boundary_marks.py) implements this estimate and (3).

## Endpoints and the integer target

Use [S16](UNIVERSAL.md) at \(m\le16\). For \(m\ge17\) let
\(G=\lceil3U/8\rceil\) with the free-end degree bound
\(U=\min_i(2h_i+e_i)\), where \(h_i,e_i\) count H's and H
endpoints on parity \(i\). For \(d=0\), \(U\le2m+1\), so
\(2G-1\le3m/2+3/2\) by residues modulo four. For arbitrary
\(d\), \(U\le2m+2\) gives \(2G-1\le3m/2+2\).

Suppose \(J\ge8\). For \(d=0\), subtracting \(2h(G-1)\)
from the lower bound in (4) gives at least
\(8(m-2)-7m=m-16>0\). For \(d\ge1\), use
\(r_Y\ge (8-m)/2\). The difference is at least
\[
  8(m-2)-4h+\tfrac32md+d(8-m)/2
  =md-16>0 .
\]
Thus \(V\ge G\) by integrality. This includes all residue classes,
both free ends and every count imbalance. The earlier exact return
of the combined solver suffices independently on its own family.

## Validation

[audit_boundary_marks.py](audit_boundary_marks.py) enumerates every
word through length 13 and adds 480 larger examples. On the 16,242
words with H's of both parities it checks the two bijection sums,
the omitted credits, the site bounds and the physical optimizer.
It checked 723,603 rungs on 121,594 nonempty cuts, reconstructed
20,516 individual cut drawings and checked 16,242 optimizer drawings.
On 2,509 inputs the new tests reach the degree target where the
S44 product bound alone does not. This compares lower bounds, with
no claim that those words evade every earlier theorem. External
review and formal verification are pending.

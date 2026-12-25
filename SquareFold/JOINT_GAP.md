# Two matches at a four-step gap

**S115 theorem.** For a finite linear HP word on the ordinary
four-neighbor square lattice, use [solve.best](solve.py). The output
is an injective unit-step walk with free ends. Count adjacent H pairs
at nonconsecutive indices. The following tests guarantee at least
**three eighths of optimum with no subtraction**. The algorithm is
deterministic and polynomial. The all-word question remains open.

Let \(m\) be the smaller H count by index parity. Use either reading
of the word. Read the H sites circularly, keeping their original
parities. An H is isolated if neither of its immediate neighbors in
the linear word is H. A maximal run of one parity in the H list is
eligible if it contains an isolated H. Write \(R\) for the smaller
of the two counts of eligible runs.

In each parity list, split the sites into maximal clusters at spacing
two, with no wraparound. Group each cluster into doubles, leaving a
singleton first in an odd cluster. Each singleton or double is one unit.
Let X be the parity with more units, allowing either choice in a tie.
Read X forward and the other parity Y **backward** when grouping.

* In the forward direction count even Y clusters of size at least four
  followed by an isolated X before the next Y, allowing the gap to cross
  the seam. Write \(J\) for this count. Count a cluster just once.
* Write \(K\) for the number of these clusters of size at least six.
* Set \(c=6\) without HH and \(c=10\) otherwise.

Either row suffices. There is no restriction on four-step gaps on X.

| Cluster counts | Sufficient run count |
|---|---|
| \(J\ge m/6\) | \(R\ge(1+\sqrt{13})m/24+c\) |
| \(J\ge m/6,\ K\ge m/10\) | \(R\ge m/\sqrt{32}+c\) |

The coefficients are approximately **0.19190** and **0.17678**.
For instance at \(m=300\) without HH, \(J=50,\ K=30\), the second
row needs 60 runs per parity. [S105](INSERTS.md) used 75 in its
run test. The example in the audit has 240 four-step X gaps and
no HPPH. The test of [S114](SPACED_GAP.md) based on few four-step
gaps does not cover those counts.

More generally for \(m>0\), put
\[
 \rho=(R-c)/m,\quad s=\min(J/m,1/6),\quad t=\min(K/m,1/6).
\]
The sufficient test is
\[
 \rho\ge 1/\sqrt{32},\qquad
 4\rho^2+s-(2s-t)\rho\ge 1/4.                                  \tag{1}
\]
For \(m=0\) no contact is possible by parity.

## 1. The drawing

Keep the base matches, reversed insertions, even padding with P,
and half-contact prices of [S105](INSERTS.md), with **all** the
marks of [S114](SPACED_GAP.md). In a base match, X is read forward
on the left and Y backward on the right. A mark costs one extra
half contact. Here is an additional mark at the first of two
consecutive base matches.

1. A base match immediately precedes them. If a match follows them
   it is a base match too.
2. They match X singletons \(x_1,x_2\) to Y doubles
   \((y_1,y_2),(y_3,y_4)\) respectively. All four Y sites are at
   successive distances two. The X entries are four, then at least
   four.
3. From the previous Y endpoint to \(y_1\), the first H at an odd
   distance at least three is at distance \(z\ge5\) and has at
   least three steps remaining to \(y_1\).

The first match has neither earlier mark since the X entry is four
and the H at step three is absent. The second has Y entry two, so
cannot be marked or start another such pair. Its short Y entry
qualifies it as a predecessor for a possible S114 singleton mark.
The two ordinary prices are four and four. Contracting them gives
**nine half contacts**. The guarantee for a list of total price
\(W\) is \(\lfloor W/2\rfloor\) contacts less the two unit-cap costs.

### Why use two matches?

A direct three-contact move for one match has a local obstruction.
Take vertical input with X below, advances four and eight, one extra
H at step five in the Y gap, and a second Y site two steps later.
Use only the guaranteed free region and finish at the two new ends.
Require adjacent ends with no higher occupied row and, for vertical
output, the two outward rays free as usual. Even permitting both
horizontal orders, there are only 14 routings. Twelve gain one
contact, two gain two, and none gain three.

The [finite check](audit_joint_gap.py) enumerates all four-step X
and ten-step Y paths from the vertical input, excluding collisions.
At each Y step it discards a point if its distance to the new X end
exceeds one plus the remaining steps. Every adjacent finish passes.
The only possible scoring edges run between the three H sites of
each checkerboard color. The old rung is subtracted. This obstruction
concerns direct moves in this region with these output conditions.
It does not bound folds with more information about the old rows
or a different choice of endpoints.

### Three routes paying five contacts

Here are the direct routes used by the scheduling proof. Let the X
advances be \(d,l\) even and at least four, and the first Y advance
be \(z+w\), with \(z\ge5,\ w\ge3\) odd. Write \(h\) for the H at
step \(z\) on Y. This permits earlier even pending advances to be
absorbed into \(d,z\). The program can also use an earlier H satisfying
these bounds. Put \(T=l/2\). Join consecutive points by all the unit
steps on the given segment. Coincident waypoints contribute no steps.

**Vertical to vertical.** The old ends are \(x_0=(0,0)\),
\(y_0=(0,1)\). Both negative horizontal rays are clear, as are rows
above one. Put \(A=(z-1)/2,\ B=2+(w-1)/2\). Use
\[
\begin{aligned}
X:\ &x_0,(-d/2,0),(-d/2,1),(-1,1)=x_1,\\
    &(-1,2),(-T,2),(-T,3),(-2,3),(-2,4)=x_2,\\
Y:\ &y_0,(0,2),(A,2),(A,3),(2,3),(2,4)=h,\\
    &(B,4),(B,5),(2,5)=y_1,(1,5),(1,4)=y_2,\\
    &(-1,4)=y_3,(-1,5),(-2,5)=y_4 .
\end{aligned}
\]
Count \(x_1y_0,hy_1,hy_2,x_2y_3,x_2y_4\). Below row four X is
strictly left of Y after leaving the start. On rows four and five
the new ends have both negative rays clear.

**Horizontal to horizontal.** The old ends are \(x_0=(0,0)\),
\(y_0=(1,0)\). Both horizontal starts use only the open rows above.
In both horizontal cases first draw X, with \(D=(d-4)/2\), along
\[
 x_0,(0,1),(-D,1),(-D,2),(0,2),(0,4)=x_1.
\]
For this case put \(A=(z+1)/2,\ B=3+(w-1)/2\) and draw
\[
\begin{aligned}
 X:\ &x_1,(-T,4),(-T,5),(-1,5)=x_2,\\
 Y:\ &y_0,(1,1),(A,1),(A,2),(3,2),(3,3)=h,\\
     &(B,3),(B,4),(3,4)=y_1,(2,4),(2,3)=y_2,\\
     &(1,3),(1,4)=y_3,(1,5),(0,5)=y_4 .
\end{aligned}
\]
Count \(hy_1,hy_2,x_1y_3,x_1y_4,x_2y_4\). X and Y use disjoint
columns through row four and the last row has adjacent endpoints.
Promise neither horizontal ray.

**Horizontal to vertical.** Put \(A=1+(z-3)/2,\ B=1+(w-1)/2\).
After the common X prefix draw
\[
\begin{aligned}
 X:\ &x_1,(1-T,4),(1-T,5),(-1,5),(-1,7)=x_2,\\
 Y:\ &y_0,(1,1),(A,1),(A,2),(1,2),(1,3)=h,\\
     &(B,3),(B,4),(1,4)=y_1,(1,5),(0,5)=y_2,\\
     &(0,7)=y_3,(0,8),(-1,8)=y_4 .
\end{aligned}
\]
Count \(hy_1,x_1y_1,x_1y_2,x_2y_3,x_2y_4\). X stays strictly left
until the final turn. The new negative rays are clear.

In each display the segments on each row have disjoint interiors
and meet only at successive waypoints. Summing lengths gives \(d,l\)
on X and \(z,w,2,2,2\) on Y. The old drawing uses none of the new
vertices. The contacts with \(h\) span at least three steps. Each
other claimed contact joins opposite arms and uses a new vertex.
Only a unit cap can render a cross-arm edge consecutive, as in S105.

### Finite induction

Use the S114 induction, adding one letter after any base feed. Treat
the letter as a base feed for the next-match obligation, with X entry
at least four. Its output requires a base next if there is a next
match, and is ready for a singleton mark. For a table of drawing
records, take the union of two ways of processing the letter.

* Take the ordinary closure on the two feeds in order, charging
  four then five half contacts. Their lower-bound gap tuples are
  \((4),(4,2)\) and \((4),(2,2)\) on X and Y respectively.
* From each record with even pending advances on both arms and
  horizontal or X-low vertical ends, draw directly as above. Consume
  all pending sites and both feeds. The balance increases by
  \(2\cdot5-9=1\). Output the vertical state and, from a horizontal
  start only, also the horizontal state with no ray promises.

The second operation depends on the pre-letter table. It needs
no intermediate stopping promise. Absorbing the pending sites only
increases the allowed lengths by even amounts. The same coverage
order, clipping and discard rules as in S114 apply, since stronger
ray promises also permit all the direct moves. At stopping, every
nonempty list other than the lone reversed opening has a record
with balance at least minus one. The earlier adjustment for a lone
reversed opening is unchanged.

| Check | States including root | Transitions | Joint letters |
|---|---:|---:|---:|
| [Forward](check_spaced_gap.py) | 1,945 | 31,727 | 1,796 |
| [Independent replay](replay_spaced_gap.py), final family | 960 | 15,321 | 849 |

The replay uses different state labels, recursive ordinary moves,
different clipping and explicit weakenings. It verifies the final
family for every permitted letter. In the executable algorithm,
[swing.schedule](swing.py) retains the table from two matches back
and offers the [direct drawings](joint_gap.py) in addition to the
ordinary paths. Prices only select a cut and set the final required
score. Earlier paths stay available. Testing both readings and both
parities takes quadratic time in the length for the added candidate,
with constant-size tables per match and precomputed nearest offsets.

## 2. Counting usable pairs

Use the notation of [S114 Section 2](SPACED_GAP.md#2-a-product-over-outgoing-gaps).
The counts on X,Y are \(N,L\) sites, \(a,b\) units with \(a\ge b\),
and \(p,q\) eligible runs. Put \(x=N-a,\ R=\min(p,q)\).
Let \(u\) count linear HH edges, \(j=2+[u>0]\), and \(Z\) be the sum
of pairwise minima of the isolated-site counts in eligible runs
of opposite parities. Write \(v_+=\max(v,0)\). With \(V_*\) the
larger of two and the best certified integer score over the cuts,
\[
\begin{aligned}
 G(q)&=(J-K)(N-3x-2q)_++K(N-3x-q)_+,\\
 (2V_*+1)(a+b)&\ge NL+2ab-2u+2pq+2Z+G(q)-j(a+b).               \tag{2}
\end{aligned}
\]

To see this, take the cyclic list of Y units backward. Each counted
cluster begins in this order with two doubles \(t',t''\). Its
preceding unit \(t\) has an isolated X in its outgoing gap, at least
three steps from the last site of \(t\) and the first of \(t'\).
The distances are odd and isolation excludes one. Different clusters
give different \(t\). The outgoing list of \(t'\) is empty by spacing
two. For a cluster of size at least six the outgoing list of \(t''\)
is empty as well.

Consider the occurrence of a base pair \((g,t)\) in the S105 product,
before removing overlaps. Its two successors, when present, are
\((g',t'),(g'',t'')\) with successive X units in the forward order.
Require \(g',g''\) single. At most \(2x\) choices of \(g\) fail.
Require the outgoing isolated-site list at \(g\) empty and, for a
four-site cluster, also that at \(g''\) empty. There are exactly
\(q\) nonempty X lists. This leaves at least \(a-2x-2q\) choices
for a four-site cluster and at least \(a-2x-q\) for a longer one,
or zero when the bound is negative. These conditions prevent any
reversed insertion before, between or immediately after the two
successors.

The singleton X entries are at least four. At the first successor
an entry of at least six earns the S114 mark. Otherwise an H at
step three earns the S112 mark, since the next X entry is at least
four. If neither applies, Section 1 earns the joint mark. The
isolated X guarantees a suitable offset even when an earlier H is
used. Each retained source marks its own successor, and the second
successor with Y entry two cannot have a competing mark.

Every possible pair \((g,t)\) occurs once by S105. Lose at most
the last two sources of each cut for missing successors. An overlap
can delete the final pair, costing at most one more source, and
requires an HH edge. Moving an insertion to the opening affects no
interior requirement here. Thus we get at least \(G(q)-j(a+b)\)
marks. Adding these to the [S105 product](INSERTS.md#2-an-extra-product-of-runs)
proves (2). Cuts consisting only of insertions are unchanged.

## 3. Proof of the thresholds

If \(R\ge m/4+2[u>0]\), apply S105. Under (1) this covers \(m\le80\)
and \(\rho\ge1/4\). In the rest suppose failure and \(m>80\).
Then the solver has tried the new candidate, since earlier exits
suffice against optimum. By the degree bound \(\mathrm{OPT}\le2m+2\)
and the four residues of \(m\), \(2V_*+1\le1.5m+2\) as in S114.
With \(D=NL+2ab-1.5m(a+b)\), (2) implies
\[
 D+2pq+2Z+G(q)\le(2+j)(a+b)+2u.                                \tag{3}
\]
Always \(Z\ge pq\). Without HH the run counts agree and
\(Z\ge pq+m-R\). Indeed remove one isolated site per run from
both lists. The remaining sum of pairwise minima is at least the
smaller residual total, by repeated subadditivity of the minimum
with one argument fixed.

Put \(r=\rho m=R-c\), \(v=2s-t\). Retain only the following part
of the bonus, prioritizing long clusters.
\[
 B(q)=m(s-t)(N-3x-2q)_++mt(N-3x-q)_+\le G(q).
\]
This is valid even for fractional coefficients since \(mt\le K\),
\(ms\le J\), and the second summand pays at least as much per cluster.
Raising \(q\) costs at most \(mv\) per unit in \(B\), and \(4r>mv\).
Starting at \(p=q=r\) and increasing both to at least \(r+c\)
therefore gives
\[
 4pq+G(q)\ge4r^2+B(r)+(8\rho-v)cm.                              \tag{4}
\]
In fact **\(8\rho-v\ge 5\sqrt{2}/6\)**. By (1) and \(s\le1/6\),
\(v\le4\rho-1/(12\rho)\). The resulting lower bound
\(4\rho+1/(12\rho)\) is increasing for \(\rho\ge1/\sqrt{32}\)
and starts at \(5\sqrt{2}/6\).

### Reducing to balanced site counts

Set \(A=N-m,\ E=L-m,\ \lambda=(a-m)_+\),
\(a_0=a-\lambda=m-X\). Then \(m/2\le b\le a_0\le m\),
\(0\le\lambda\le A\), and \(x=X+A-\lambda\).
Use a subscript zero for the substitution
\((N,L,a,b,x)=(m,m,a_0,b,X)\). Directly,
\[
 D-D_0\ge m(A+E)-m\lambda/2,\qquad
 B(r)-B_0(r)\ge-2ms(A-\lambda).
\]
Indeed \(2b-1.5m\ge-m/2\) and \(N-3x\ge m-3X-2(A-\lambda)\).
Since \(s\le1/6\), the combined surplus pays at least
\(2E+4(A-\lambda)+5\lambda\).

Without HH, subtract \(2(m-R)\) on the right of (3) for the
residual run contribution. With HH use \(u\le L-q+2x\). To see
this, select alternate X sites starting at each cluster's first.
The resulting \(a\) sites have spacing at least four. Each
nonisolated Y meets at most one of them on the backbone and at least
\(q\) Y sites are isolated. The other \(x\) X sites each meet at most
two Y sites. This proves the claimed bound. The surplus above pays
the increase from \(5(a_0+b)+2(m-R)+4X\) to \(5(a+b)+2u\)
when positive, and covers \(4\lambda\) without HH.

Put \(z=X/m,\ \ell=(2b-m)/m\), so \(0\le z\le1/2\) and
\(0\le\ell\le1-2z\). Equations (3) and (4) now yield
\[
\begin{aligned}
 m f(z,\ell)+(8\rho-v)c
 &\le \begin{cases}
  4+2\ell-4z+2R/m & (u=0),\\
  9.5+2.5\ell-z-2R/m & (u>0),
 \end{cases}\\
 f(z,\ell)&=4\rho^2-1/4+z/2+\ell(1/4-z)\\
 &\qquad +(s-t)(1-3z-2\rho)_++t(1-3z-\rho)_+ .
\end{aligned}
\]
For \(z\ge1/4\), the affine part \(z/2+\ell(1/4-z)\) is at least
\(1/4-z+2z^2\ge1/8\). Thus \(f\ge0\) by the first condition of
(1). For \(z\le1/4\) discard the nonnegative term with \(\ell\)
and replace each positive part by its argument. This gives
\[
 f\ge4\rho^2-1/4+s-v\rho+(1/2-3s)z\ge0
\]
by (1). Without HH the right side is at most \(6.5\), strictly
below \(6\cdot5\sqrt{2}/6\). With HH it is at most
\(12-2/\sqrt{32}\), strictly below \(10\cdot5\sqrt{2}/6\).
Both contradict failure.

Finally, \(J\ge m/6\) gives \(s=1/6\). Setting \(t=0\) reduces the
second inequality in (1) to \(48\rho^2-4\rho-1\ge0\), giving the
first row. If \(K\ge m/10\), use \(t=1/10\). The left side of (1)
is then bounded below by \(4\rho^2+1/6-7\rho/30\), increasing
from a value above \(1/4\) at \(1/\sqrt{32}\). This proves the
second row.

## 4. Reproduction and limits

Run in SquareFold with assertions enabled.

~~~sh
python3 -c 'import check_spaced_gap as c; c.check(True)'
python3 -c 'import replay_spaced_gap as r; r.replay(True)'
python3 check_joint_counts.py
python3 audit_joint_gap.py
python3 check_spaced_gap.py
python3 replay_spaced_gap.py
python3 audit_spaced_gap.py
~~~

[The coordinate audit](audit_joint_gap.py) checks 6,750 local paths,
including long and minimum spacings. It examines 3,970 words with
both parities present, including all such words through length 11.
On 36,189 cut lists it counts 8,619 joint marks, 1,040 lists using
both earlier and joint marks, and 12 strict improvements in the best
certified score for a fixed word and parity choice. It checks the
product independently from cluster counts. On sampled lists it
traces the actual indices of every contact, testing for duplicates,
consecutive pairs and collisions. The drawings used the three
new routes 455, 126 and 86 times in the order of Section 1.

There are also 32 threshold examples with \(m=240,300\), both readings,
balanced or one excess H, with and without HH, at the rounded run
thresholds. All have no HPPH. The examples for the second row meet
both cluster thresholds exactly. The audit totals 335 physical
drawings and 20,735 contacts. [The integer stress test](check_joint_counts.py)
checks 20,000 threshold comparisons and 127,178 profiles in the
original product. S114 retains its two closure counts and all 510
audited walks. These tests supplement the proofs. The two independent
state calculations are computer-assisted. External review and formal
verification remain pending.

# Using a previous singleton to score a double and a singleton

**S117 theorem.** Consider a finite linear HP word on the ordinary
four-neighbor square lattice. Count nonconsecutive adjacent H pairs
in an injective unit-step walk with both ends free. Let \(m\) be the
smaller count of H sites by index parity. In the circular list of H
sites with their original index parities, call a maximal run of one
parity eligible if it contains an H with no immediate H neighbor
in the linear word. Let \(R\) be the smaller of the two counts of
eligible runs. Then [solve.best](solve.py) gives at least
**three eighths of optimum with no subtraction** whenever
\[
 \boxed{R\ge \frac{18}{77}m+c,\qquad
 c=\begin{cases}2&\text{without HH},\\4&\text{with HH}.\end{cases}}       \tag{1}
\]
The algorithm is deterministic and polynomial. No assumption on
spacings or on the ratio of the two parity counts is needed. For
\(m=0\) there can be no contact.

The coefficient is \(0.233766\ldots\), down from
\(0.234862\ldots\) in [S116](WIDE_GAP.md) and \(1/4\) in the
run test of [S105](INSERTS.md). For \(m=350\) with HH, this requires
86 runs on each parity, compared to 87 and 90, respectively. Earlier
tests for other families stay available. The unrestricted three-eighths
problem remains open.

## 1. A second way to price a cut

Use exactly the cut lists of [S105](INSERTS.md). On the even circle
padded by four or five P's, read the X parity forward and Y backward.
Group each parity into units at spacing two, leaving a singleton first
in each odd cluster. A base match of units \(g,t\) costs \(2+|g||t|\)
half contacts. Keep the S105 reversed insertions using four at the
start of each reversed block and two for a repetition, with the
one-unit discount for an entire list of one reversed match.

In a contiguous block of base matches consider two successive matches
\[
                       x_1:(y_1,y_2),\qquad x_2:y_3.
\]
The two X units are singles, and the Y units are a double and a
single, respectively. Add one half contact if both conditions hold.

* There has already been a match with a Y singleton **earlier in
  this same block**, before the displayed pair.
* In each of the entries to \(y_1\) and \(y_3\) there is an H at an
  odd step at least three, with at least three steps remaining.
  The first entry starts at the preceding Y endpoint, the second
  at \(y_2\).

The two matches then cost eight in total. They can be followed by
any legal continuation, including a reversal. The second match itself
supplies a previous singleton for later marks. The marked pairs cannot
overlap since their two Y sizes are different and ordered.

For each cut take the **maximum** of this price and the entire S116
price. The [implementation](reset_gap.py) keeps the two accounts
separate. Their simultaneous sum has no justification. End costs
and rounding are identical for the two accounts. Use the best
certified cut over both readings and both choices of X. The
scans for prior singletons and interior H offsets take linear time
per cut, as do the old scans. There are linearly many cuts. The
[scheduler](swing.py) can use all routes of either drawing proof
and must realize the chosen guarantee.

### Geometry at an X advance of four

Use the [S114 gap routes](SPACED_GAP.md#paths-for-the-new-mark),
adding two possibilities from horizontal input when the total X
advance is four. As usual the old endpoints are \((0,0),(1,0)\).
The X path is straight to \((0,4)\). Write \(e=z+w\) for the Y
advance and \(h\) for the H reached after \(z\) steps, where
\(z,w\ge3\) are odd. Put \(A=(z-3)/2,\ B=(w-1)/2\).
Fill all indicated segments with unit steps, omitting repeated
waypoints. Use
\[
 (1,0),(1,1),(1+A,1),(1+A,2),(1,2),(1,3)=h,
                (1+B,3),(1+B,4),(1,4).
\]
The two lengths are \(3+2A=z,\ 1+2B=w\). With one Y partner this
gives two contacts, one to X and one from \(h\), and preserves
the left ray. With another partner two steps later append
\((1,5),(0,5)\). This gives another contact to X and leaves the
negative rays on rows four and five clear, as required for the
vertical interface.

With one partner and the old right ray free, instead take the
forward hook with \(C=(z-1)/2,\ D=(w-3)/2\),
\[
 (1,0),(1+C,0),(1+C,1),(1,1)=h,(1,2),
           (1+D,2),(1+D,3),(1,3),(1,4).
\]
Now the two lengths are \(2C+1=z,\ 3+2D=w\). The extra contact
is to the old Y endpoint, and both new rays are clear. These paths
stay in columns at least one and meet the old row only on the
specified ray. Within each path the horizontal segments on each
row are traversed once. Contacts to \(h\) span at least three steps.
The usual two cap costs handle any consecutive cross-arm contacts.

### Finite induction

Retain the [S105 state](INSERTS.md#1-a-rule-for-repeated-changes-of-orientation)
and the S83 pending suffix limit of two per arm. Record an additional
bit for whether the current block of base matches has seen a Y
singleton. Clear it at a reversal. A paired feed is allowed only
with this bit set. Process the two matches successively, tagging both
incoming Y advances as in S114. X entries are at least four by the
singleton-first convention. Use all ordinary moves and the general
odd-offset moves of S114 with the new horizontal options above. Only
use a tagged move if the tag is the first pending advance on Y.
Any additional Y advances before its partner extend the final
portion of the gap, so the offset still qualifies. Keep the
previous minimum X advance of six for a vertical start or the
S114 flat double output.

| Computation | States including root | Transitions | Paired feeds |
|---|---:|---:|---:|
| [Forward](check_reset_gap.py) | 402 | 3,984 | 199 |
| [Independent replay](replay_reset_gap.py), final family | 304 | 2,935 | 120 |

The forward calculation deducts four then four for the two matches.
The replay deducts five then three. Only the balance after the pair
is required. These splits give the same total and the intermediate
clipping only weakens either promise. The forward check uses the
S114 balance bounds and compares records by ray inclusion. The
replay uses physical left and right arms, its independent ordinary
move table, explicit weakenings and the S114 replay bounds. It
verifies closure again on the final family. Every nonempty stopping
state has a record with balance at least minus one except for the
usual lone reversed opening, where the price adjustment suffices.
Hence each cut realizes the floor of half its price less the two
unit-cap costs. In particular the scheduler need not predict the
actual interface from the singleton bit alone.

## 2. Charging the cases with no earlier singleton

Keep the notation of [S116 Section 2](WIDE_GAP.md#2-counting-opportunities-even-when-they-overlap).
Write \(N,L\) for the site counts on X,Y and \(a,b\) for their unit
counts with X chosen so \(a\ge b\). Put \(x=N-a,\ k=2b-L\), the
X double and Y singleton counts, and \(h=a+b\). Let \(p,q\) count
eligible runs on X,Y and \(Z\) sum the pairwise minima of their
isolated-site counts. Thus \(R=\min(p,q)\). Let \(u\) be the
number of HH backbone edges, \(j=2+[u>0]\).

On each arm there is an outgoing list of isolated sites of the
other parity at every unit. As in S105 there are \(q\) nonempty
lists at X units. Let \(\mathcal E\) be the set of Y units with
nonempty list, of size \(p\). For consecutive Y units \(t,t',t''\)
in backward order define two counts.
\[
\begin{aligned}
 T&=\#\{t\in\mathcal E: |t'|=|t''|=2\},\\
 U&=\#\{t\in\mathcal E: t'\in\mathcal E,\ |t'|=2,\ |t''|=1\}.
\end{aligned}
\]
Then
\[
                 T\ge p-2k,\qquad U\ge p-k-T.                       \tag{2}
\]
The first bound is the S116 exclusion of singleton successors.
For the second, each of the \(p-T\) remaining sources has a first
singleton among \(t',t''\). Assign the source to it. A singleton can
be assigned at most twice. A double assignment requires exactly
the pattern counted by \(U\), proving (2).

Write \(v_+=\max(0,v)\), and let \(V_*\) be the larger of two
and the best certified integer score. Put
\[
 A=(N-4x-3q)_+,\qquad B=(N-3x-2q)_+ .
\]
The two cut prices give
\[
\begin{aligned}
 (2V_*+1)h\ \ge\ &NL+2ab-2u+2pq+2Z\\
 &+\max\{0,\ TA/2-jh/2,\ UB-Tq-(j+1)h\}.                          \tag{3}
\end{aligned}
\]
For the first bonus keep the actual \(T\) in the S116 proof before
using (2). The zero option follows from S105. We prove the last bonus.

Before end deletions every pair \((s,t)\) of X,Y units occurs once
as a base pair. For each \(t\) counted by \(U\), require the next
two X units \(s',s''\) after \(s\) single, and require the outgoing
X lists at \(s,s'\) empty. At most \(2x+2q\) X units fail these
conditions, leaving at least \(B\) since \(a=N-x\). No reversed
insertion then interrupts the three base matches. The outgoing Y
lists at \(t,t'\) supply the required odd offsets by isolation. No
condition on the outgoing list of \(s''\) is necessary. Lose at most
\(j\) sources per cut as in S116 for absent successors and a possible
end overlap. We have \(UB-jh\) remaining sources as a lower bound.

A source can still lack an earlier Y singleton in its base block.
At most one such source occurs per block since a missed pair itself
ends with a singleton. Charge the first base block of each cut to
the additional \(h\), allowing a reversed block at the opening. Each
later base block follows an internal reversed insertion. Let
\((s_0,t_0)\) be the base match just before that insertion. Both
outgoing lists there are nonempty. If this block has a missed source
then its first two Y units are doubles. Indeed every Y unit from the
start of the block through \(t\) is double, and \(t'\) is double too.
They are the immediate cyclic successors of \(t_0\), so \(t_0\)
is counted by \(T\). There are at most \(q\) choices of \(s_0\)
and every base pair occurs only once. This pays for all other misses
by \(Tq\). Distinct surviving sources give disjoint marked pairs
because each has the ordered Y sizes two then one. Adding these
marks to the [S105 product](INSERTS.md#2-an-extra-product-of-runs)
proves (3).

## 3. Proof of the run threshold

Write \(\tau=18/77\). Apply S105 if \(R\ge m/4+2[u>0]\).
This includes \(m\le123\) under (1) since \(2/(1/4-\tau)=616/5\).
In the rest set
\[
              r=\tau m+c,\qquad \rho=r/m,\qquad
              \tau\le\rho\le R/m<1/4+2/m<0.267.
\]
Suppose failure. Earlier solver exits already attain three eighths.
The degree bound \(2m+2\) and the four residues of \(m\) give
\(2V_*+1\le1.5m+2\) as in S116. Put \(D=NL+2ab-1.5mh\).
For any \(0\le\beta\le3/80\), let
\[
       d=2+j/2+\beta(1+j/2),\qquad
       P_\beta=(1-\beta)TA/2+\beta(UB-Tq).
\]
Taking a weighted average of the two lower bounds in (3) gives
\[
          D+4pq+P_\beta\le dh+2u-2(Z-pq).                          \tag{4}
\]
Only the analysis uses this average. The algorithm takes a maximum.

### Reducing the counts

Set \(T_0=\min(T,r)\), \(U_0=(r-k-T_0)_+\). In the two contributions
to \(4pq+P_\beta\) we may reduce \(p,q\) to \(r,r\) and replace \(T,U\)
by \(T_0,U_0\) to obtain a lower bound. In the first term clipping
\(T\) only decreases the bonus and increasing \(q\) above \(r\)
can cost at most \(1.5r\) per unit. In the second, when \(T\le r\)
use (2) and the analogous bound \(2U_0+T_0\le2r\) per unit.
Both costs are covered by \(4r\) per unit in \(4pq\). When \(T>r\),
\(U_0=0\) and \(4pq+UB-Tq\ge(4p-T)q\ge3r^2\) since \(T\le p\).
This also justifies clipping in that case.

Use the reduction of [S116](WIDE_GAP.md#balancing-the-counts).
In detail let \(A'=N-m,\ E=L-m,\ \lambda=(a-m)_+\),
\(a_0=a-\lambda=m-X,\ K=2b-m\). Thus \(m/2\le b\le a_0\le m\),
\(0\le\lambda\le A'\) and \(x=X+A'-\lambda\). Replace
\((N,L,a,b,x,k)\) by \((m,m,a_0,b,X,K)\). Increasing \(k\) to \(K\)
can only decrease \(U_0\), and \(T_0\ge r-2K\). Relative to this
replacement the surplus in \(D\) is at least
\(m(A'+E)-m\lambda/2\), since \(2b-1.5m\ge-m/2\).
The loss in the reduced bonus is at most \(2r(A'-\lambda)\)
when bounding the original from below. Indeed the expressions
\(N-4x,N-3x\) are at least \(m-4X-3(A'-\lambda)\) and
\(m-3X-2(A'-\lambda)\) and both coefficients are bounded by
\(r/2,r\), respectively. Thus the combined surplus pays at least
\(2E+4(A'-\lambda)+d\lambda\), using \(m\ge124,\ d<4\).

With HH use \(Z\ge pq,\ u\le L-q+2x\). The last inequality counts
the neighbors of the alternate X sites starting at the first of
each cluster. They are spaced at least four apart, hence meet at
most one side of each of at most \(L-q\) nonisolated Y sites. The
other \(x\) X sites can use two sides each. Without HH, \(p=q=R\)
and \(Z\ge pq+m-R\) by the [S105 residual sum](INSERTS.md#3-from-the-product-to-three-eighths).
The surplus therefore covers all increases of the right side above
\(d(a_0+b)+2(m-R)+4X\) with HH, or \(d(a_0+b)-2(m-R)\) without HH.

Put \(z=X/m,\ \ell=K/m,\ t=T_0/m\). We have
\[
  0\le z\le1/2,\qquad 0\le\ell\le1-2z,\qquad
  (\rho-2\ell)_+\le t\le\rho .
\]
Expanding (4) yields
\[
\begin{aligned}
 f_\beta={}&4\rho^2-1/4+z/2+\ell(1/4-z)\\
 &+(1-\beta)t(1-4z-3\rho)_+/2\\
 &+\beta\big[(\rho-\ell-t)_+(1-3z-2\rho)_+-t\rho\big],\\
 m f_\beta\le{}&
 \begin{cases}
  2.5-3z+1.5\ell+2R/m & (u=0),\\
  7.25+0.5z+1.75\ell-2R/m & (u>0)
 \end{cases}\\
 &\qquad+\beta(1+j/2)(1.5-z+\ell/2).                              \tag{5}
\end{aligned}
\]

### The large values of either variable

Take \(\beta=0\). For \(z\ge1/4\) the contribution
\(z/2+\ell(1/4-z)\) is at least \(1/4-z+2z^2\ge1/8\).
If \(z\le1/4\) and \(\ell\ge1/4\) it is at least \(1/16\).
In either case \(m f_0\ge m(1/16-745/23716)+8\tau c\), since
\(4\tau^2-1/4=-745/23716\). At \(m\ge124\) this exceeds the
right side of (5), which is at most 4.5 without HH and 9.25 with HH.

Now take \(z,\ell\le1/4\). If \(z\ge3/40\) or \(\ell\ge3/20\)
the same contribution is at least \(3/80\), using either \(z/2\)
or \(\ell/4+z(1/2-\ell)\). Replacing \(1/16\) above by \(3/80\)
still suffices, since now the two upper bounds are 3.375 and 7.35.

### The remaining rectangle

Take \(z\le3/40,\ \ell\le3/20\). First suppose \(\rho\le1/4\).
Set
\[
 a_1=1-3\rho,\quad b_1=1-2\rho,\quad z_0=a_1/4,\qquad
 \beta=\frac{a_1-1/4}{a_1+b_1+2\rho}
       =\frac{3/4-3\rho}{2-3\rho}\in[0,3/80].
\]
We claim that
\[
 f_\beta\ \ge\
 F(\rho)=4\rho^2-1/4+\rho/8+\beta\rho b_1/2 .                     \tag{6}
\]

* At \(z=0\), replace \((\rho-\ell-t)_+\) by its argument.
  The coefficient of \(t\) is then
  \(d_1=(1-\beta)a_1/2-\beta(b_1+\rho)=1/8-\beta b_1/2>0\).
  Use \(t\ge\rho-2\ell\). The coefficient of \(\ell\) cancels
  since \(1/4-\beta b_1-2d_1=0\). This gives (6).
* For \(z\ge z_0\), the contribution beyond \(4\rho^2-1/4\)
  is at least \(a_1/8-\beta\rho^2\) by \(t\le\rho\). Its excess
  over the required value is \((1-4\rho)/8-\beta\rho/2\ge0\)
  by the formula for \(\beta\).
* With \(t,\ell\) fixed, \(f_\beta\) is affine in \(z\) between
  zero and \(z_0\), since \(b_1-3z_0>0\). This gives the full claim.

At \(\rho=\tau\), \(F(\tau)=67/474320>0\). On this interval
\(\beta'=-3.75/(2-3\rho)^2\ge-2.4\). Therefore
\[
 F'(\rho)=8\rho+1/8+\beta(1-4\rho)/2+
                    \beta'\rho(1-2\rho)/2
 \ \ge\ 8\tau+1/8-0.15>1.84 .
\]
So \(m f_\beta>1.84c\). With \(\beta\le3/80\) and
\(1.5-z+\ell/2\le1.575\) the right side of (5) is below 3.35
without HH and 7.24 with HH, giving the contradiction.

Finally \(\rho>1/4\) can only occur with HH. Take \(\beta=0\)
and \(z_0=(1-3\rho)/4\). At \(z=0\) the contribution beyond
\(4\rho^2-1/4\) is at least
\(\ell/4+(\rho-2\ell)_+(1-3\rho)/2\ge(1-3\rho)/8\).
For \(\ell\ge\rho/2\) the first term suffices. Below \(\rho/2\)
the expression is increasing in \(\ell\) and its value at zero
suffices since \(\rho>1/4\). At and above \(z_0\), \(z/2\)
suffices, and again affine interpolation covers the interval.
Thus by the tangent at \(1/4\),
\[
 m f_0\ge m/32+(13/8)\big(4-(1/4-\tau)m\big)>7.09 .
\]
This last lower bound is increasing in \(m\) and holds at 124.
The right side of (5) is at most
\(7.25+0.5(3/40)+1.75(3/20)-0.5=7.05\).
This finishes the proof.

## 4. Reproduction and scope of validation

Run in SquareFold with assertions enabled.

~~~sh
python3 check_reset_gap.py
python3 replay_reset_gap.py
python3 check_reset_counts.py
python3 audit_reset_gap.py
python3 -c 'import check_spaced_gap as c; c.check(True,True)'
python3 -c 'import replay_spaced_gap as r; r.replay(True,True)'
python3 audit_wide_gap.py
~~~

[The drawing audit](audit_reset_gap.py) checks 288 local paths and
3,970 words with both parities represented, including every such word
through length 11. It reconstructs the Y units independently and tests
the two separate bonuses and their combined product. The 36,255 cut
lists contain 12,815 new marks. In 12,579 of these both X advances
are four, and a reversal follows 6,037 of the marks. The certified
price increases on 2,411 lists and the best certified score improves
in 19 word and parity comparisons. For sampled lists the audit first
checks the new price using only the one-match routes. It traces every
credited edge, tests for duplication and consecutive contacts and
counts all physical contacts independently. Four further words have
\(m=350\) at the rounded thresholds, with tied or one-site surplus
counts, with and without HH. The audit totals 226 walks with 13,418
contacts.

[The arithmetic test](check_reset_counts.py) checks 309,568 profiles,
minimizing over allowed \(T\) by endpoints and line intersections
before the reduction. The S116 regression retains both transition
counts and all 331 walks. These tests supplement the algebraic
proof. The result is computer-assisted. External review and formal
verification remain pending.

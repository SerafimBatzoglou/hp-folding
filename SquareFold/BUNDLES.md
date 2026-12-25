# Reversing the rungs inside two facing gaps

**Theorem.** For a finite linear HP word on the ordinary square
lattice, let \(a\ge m\) be the H counts on the two index parities
X and Y. Read the H's circularly, retaining their index parities.
A run is a maximal sequence of one parity in this list. An H is
eligible when neither immediate neighbor on the original linear
chain is H. A run is eligible when it contains at least one such
site. Let \(s\) be the smaller of the counts of eligible runs on
the two parities. Put \(\rho=(\sqrt5-1)/4\).

[The polynomial solver](solve.py) attains at least \(3/8\) of the
optimum, with both ends free and no additive loss, if
\[
 s\ge \rho m+1,\qquad\text{or if there is no HH and }
 s\ge \rho m+5/8 .
\]
**A third sufficient condition**, also allowing arbitrary HH edges,
is
\[
        s\ge 3m/10+1
\]
if at least \(s/2\) runs of **each** parity have two or more
eligible sites. This lowers the leading coefficient for this class.

Only adjacent H's at nonconsecutive indices score. The case
\(m=0\) has optimum zero. As in [S74](RUN_DENSITY.md) the run
sizes and individual spacings are unbounded. The new additive
constants replace 3 and \(13/8\). The more precise identity (1)
below also applies outside these thresholds. The unrestricted
approximation problem remains open.

## Which rungs to add

Append two P's to an even-length word and three to an odd-length
word. This gives an even circle with all original index parities,
adjacencies and two-step H gaps unchanged. Write \(h=a+m\), and
assume there are \(r\ge2\) runs of each parity. The thresholds
imply this for \(m\ge17\). For smaller \(m\) use [S16](UNIVERSAL.md).

At each of the \(h\) starting ranks in the circular H list, take
the next \(m\) sites as the left arm and the remaining \(a\) in
reverse as the right arm. Pair every left X with a right Y in
order. The counts agree and are positive since a part containing
all Y's and no X's would imply \(r=1\). These are the base rungs.
Every ordered X–Y pair occurs exactly once over all starts.
Indeed for an X at H rank \(i\), write \(A(i)\) for the number
of X's strictly before it in forward numbering from zero. For
starting ranks \(j=i-m+1,\ldots,i\) the Y partner has forward
Y rank \(j-1-A(i)\pmod m\) by counting the intervening X's.
Use periodic extensions to interpret negative ranks.

On each arm partition the remaining H sites into slots before
the first base rung, between successive base rungs and after the
last. Keep the **eligible** ones in each slot. The left slots are
Y lists and the right slots X lists. Whenever both slots at the
same position are nonempty, insert any order-preserving matching
between them in the rung sequence. These new rungs have the
reversed parity orientation. The two arms are disjoint arcs.
All new rungs and all successive advances using them are
noncovalent because an inserted site is eligible.

### Every pair of eligible runs contributes once

Use the forward cyclic list of all X sites and the reverse cyclic
list of all Y sites. A gap between successive X's contains either
no H or one entire Y run. The analogous statement holds for Y.
Call a gap occupied if it contains eligible sites. Thus \(p\)
occupied X gaps and \(q\) occupied Y gaps mean \(p\) eligible
Y runs and \(q\) eligible X runs, with \(s=\min(p,q)\).

Fix a pair of occupied gaps. Their starting sites are a base
rung at exactly one cut. If there is a next base rung, the
intervening slots are exactly the two eligible lists in the
gaps. Otherwise look at the boundary between the two parts
of the cut, in **forward** order. The last rung consists of
the nearest preceding X and nearest following Y. The boundary
cannot be internal to a run, since then one of these gaps
would be unoccupied. There are two possibilities.

* At a Y-to-X boundary the two entire runs touching the
  boundary occur after the last base rung, in opposite readings.
  Their eligible lists are the two final slots.
* At an X-to-Y boundary the two outgoing gaps overlap the
  endpoint pair. Use this same boundary as a **starting** cut
  instead. The Y run now starts the left arm, and the X run
  starts the right arm in reverse. Both fit before the first
  base rung, since their lengths are less than \(m,a\)
  respectively.

Conversely, two nonempty initial slots require exactly an X-to-Y
starting cut, and two nonempty final slots require a Y-to-X inner
boundary. Hence the procedure accounts for every paired slot
exactly once. In particular it never uses a truncated nonempty
list in place of its full eligible list.

### Weights and optimization

For two eligible lists in their arm orders define \(w\) to be
the maximum of twice the number of matched pairs plus one for
each successive advance where both sides are short (distance two)
or both long (distance at least four). Put
\[
 W=\sum w,\qquad Z=\sum \min(\text{two list sizes}),
\]
summing over all \(pq\) pairs of occupied gaps. Thus \(W\ge2Z\).
The bonus is useful even when it pays to skip some sites.

[bundles.align](bundles.py) computes \(w\) by dynamic programming.
For a pair of endpoints, add two to the best value ending earlier
on both sides, allowing zero. Also try adding three to a nonempty
predecessor with both gaps short, or with both long. Short requires
the immediate predecessor at distance two. The long choices form
a prefix rectangle, obtained by excluding that predecessor on
each side where it is short. Keeping rectangle maxima and exact
endpoint values takes time proportional to the product of the
two list sizes. Summed over the cuts this is at most \(am\), by
the bijection and the disjointness of the eligible lists on each
parity. Forming the cuts and scanning their actual arcs takes
\(O(nh)\) time on a word of length \(n\). The whole candidate
is quadratic including traceback.

## Two drawings for a cut

Keep a horizontal rung at \((0,0),(1,0)\) after translation.
Higher rows are unused. A clear drawing promises both exterior
rays on this row are free, and a spent drawing gives no promise.
Use the [usual two U caps and strip moves](STRIP.md), allowing
a unit cap. At the lower cap both drawings can be clear. Treat
one as spent. At every step keep one clear and one spent, dropping
unneeded promises. Count rungs separately, deducting any actual
backbone HH rungs. The following bonuses are **summed over both
drawings**.

* An odd advance occurs at a change of orientation. Both distances
  are at least three. From clear, draw the one-row square of
  [S14](CHAIN.md), spending the rays and earning two. For a left
  distance \(2k+1\) go left \(k\), up one and right \(k\).
  Reflect on the right. The two vertical contacts span at least
  three steps. From spent use the ordinary height-three switch,
  restoring clear. The drawings exchange roles.
* For two short advances or two long advances with no eligible
  interior sites, slide from clear for one and take a link from
  spent to restore clear. If both advances have length two and
  both middle sites are H, the straight link earns **another**
  contact across the middle row. Both arcs between those sites
  contain at least three steps. Exchange roles.
* For a mixed advance, use the height-two link in both drawings.
  On the long side from clear take the lower loop, keeping clear.
  Its penultimate residue touches the starting H. From spent take
  the upper loop, keeping spent. Its first interior residue touches
  the ending H. Thus each H at either of these positions pays one.
  These are the marked paths of [S44](MARKED.md).
* When a pair of successive base rungs has two long advances
  and exactly one occupied gap, use the [S74 hook](RUN_DENSITY.md#local-paths)
  on that side, near from clear and far from spent. This earns
  one in each drawing and preserves the roles.

Within an insertion only H's of one parity per arm occur, so
there is no further hook or mark there. Two occupied internal
gaps always get an insertion. These cases exhaust the moves.
A slide touches one old H with a new H across the two arms.
Both circular routes between them include an even advance and
at least one more step. A marked or hooked same-arm contact spans
at least three steps. No move counts a rung as a bonus or reuses
a bonus edge. Each path respects the available rays and empty
rows, and the next upper half-plane is empty. The U caps occupy
only the outer half-planes apart from the rungs. Removing the
added P's leaves an injective unit-step drawing of every original
residue. The two drawings may have different coordinates throughout.

## An identity for all the cuts

Write \(x,y\) for the numbers of long X and Y gaps and \(u\) for
the number of HH edges in the word. Let \(T\) be the following
sum over last base rungs, using their two outgoing gaps.

| Outgoing types | Contribution to \(T\) |
|---|---:|
| Mixed | 0 |
| Both short, or both long with neither occupied | 1 |
| Both long with at least one occupied | 2 |

Let \(M\) count the marked bonuses on **nonterminal** mixed
advances and the extra middle-row bonuses on nonterminal pairs
of short gaps. If \(D\) is the sum of claimed scores of both
drawings over all \(h\) cuts, then
\[
 D=3am+pq+p y+q x-mx-ay+2xy+W-2u-T+M .                         \tag{1}
\]
Indeed the base rungs give \(2am-2u\). Initially allow one
bonus for every short-short or long-long pair of outgoing gaps,
a total of \((a-x)(m-y)+xy\). Add one for a single occupied
gap facing a long gap, and three instead for two occupied gaps.
The increase is \(p(y-q)+q(x-p)+3pq\). Before the terminal
correction a double occupancy therefore pays four, exactly two
switches. At a terminal double occupancy only one switch is
drawn, in the initial or final slot proved above. Hence subtract
two there, and the entire allocated bonus at other terminal
positions. This is precisely \(T\). Inside the insertions the
additional rungs and same-type advances pay \(W\). Finally add
the separately counted \(M\).

If \(V\) is the best of the drawings, \(2hV\ge D\). Without
HH, \(p=q=s=r,\ M=u=0,\ T=2(x+y)\). Indeed all \(2r\) run
boundaries cost two, as do internal long gaps, and internal
short gaps cost zero. Thus in this case
\[
 2hV\ge 3am+r^2+(r-2)(x+y)-mx-ay+2xy+W .                       \tag{2}
\]

## Paying for consecutive H's

For the threshold proof put \(A=a-x,\ B=m-y\). Let \(t_X,t_Y\)
count short gaps with middle H on each arm and set
\(t=\min(t_X,t_Y)\). The following inequalities make the
correction in (1) independent of the number of HH edges.

**Eligible sites.** Each parity has at least \(m-u\) eligible
sites since one HH edge can spoil at most one site of each
parity. Subtract one from each occupied list size. The sum of
pairwise minima of the resulting sizes is at least the smaller
of their two sums. This follows by summing first over a row,
using \(\sum_j\min(c,b_j)\ge\min(c,\sum_j b_j)\), and then
over the rows. Thus
\[
 Z\ge pq+\max(0,m-u-\max(p,q)),\qquad
 pq+W\ge 3s^2+2(m-s-u).                                         \tag{3}
\]
For the second inequality use \(3s\ge2\) to absorb the difference
between \(\max(p,q)\) and \(s\). Here \(s\ge1\).

**Terminal losses.** We have
\[
                 T\le \min(2h,\,2(x+y)+2t).                       \tag{4}
\]
At a boundary within a run, the opposite gap spans the entire
run and has length at least four. Charge at most two to the
internal gap if long, zero if short. At a boundary between runs
both outgoing gaps cross runs. When both are long, charge one
to each. Each such gap occurs at most twice in this role, at
the two ends of its intervening run. In a mixed pair there is
no charge. If both are short, their middle sites are H because
both gaps cross runs. There are at most \(2t\) such boundaries,
each costing one.

**Mixed and middle-row bonuses.** Write \(z_+=\max(0,z)\).
The geometric rules give
\[
 M\ge B(u-2t_X-4)_++ A(u-2t_Y-4)_+
                      +(t_Xt_Y-2t)_+.                           \tag{5}
\]
The number of marks on long X gaps is \(u-2t_X\). Each backbone
HH edge is incident to one X site, and the excluded short gaps
with a middle H use two such edges each. Every short Y gap
faces every X gap once. It is terminal at most twice, since
an internal short gap occurs at just one boundary and a crossing
short gap can occur only at the two ends of its intervening
singleton run. Each omitted pair costs at most two marks.
Exchange the arms for the second term. The third term counts
pairs of short gaps with both middle sites H, losing at most
\(2t\) terminal pairs as in (4).

If \(\max(A,B)\ge4\), equations (4) and (5) imply
\[
                          M-4u-2t\ge-52 .                         \tag{6}
\]
Indeed put \(b=\max(t_X,t_Y)\). If \(b\ge4\), the short gaps
on its side give at least \(4(u-2t-4)_+\) against the other
side. Including the last term of (5) leaves a lower bound of
\(tb-12t-16\ge (t-6)^2-52\). If \(b\le3\), use four short gaps
on the more numerous side against at least \((u-10)_+\) marks
apiece. This leaves at least \(-40-6\).

Combining (1), (3), (4), (6) gives
\[
 2hV\ge F=3am+3s^2+(s-2)(x+y)-mx-ay+2xy+2(m-s)-L              \tag{7}
\]
for \(L=52\) if \(\max(A,B)\ge4\). Without HH take \(L=0\)
without any restriction on \(A,B\), by (2) and (3).

## Thresholds including both free ends

Let \(a=m+d\), with \(d\ge0\), and put
\(G=\lceil3(2m+1+[d>0])/8\rceil\). Each H has two possible
contact edges plus one if it is an endpoint. Each contact uses
one site of each parity. At equal counts at least one parity
gets at most one endpoint. Thus \(G\) suffices, and by integrality
we need a bound **strictly** above \(2h(G-1)\).

As in [S74](RUN_DENSITY.md#the-four-corners), the amount
\(2h(G-1)-3mh/2\) is at most \(m\) for \(d=0\), and at most
\(2m+d\) for \(d>0\), by the four residues of \(m\). At each
corner of \([s,a]\times[s,m]\) the difference \(F-3mh/2\)
has slope in \(d\) at least \(m/2-2\). Indeed the slope beyond
\(3m/2\) is \(-y\) at \(x=s\) and \(s-2-m+y\) at \(x=a\).
Consequently for \(m\ge17\) a difference above \(3m/2+3\) at
\(d=0\) suffices for all \(d\). For direct comparisons with
\(2h(G-1)\) only \(d=0,1\) need checking, since \(G\) is fixed
for \(d\ge1\).

First dispose of arbitrary words with \(A,B\le3\) at
\(s\ge\rho m+1\). Use (1), \(W\ge2pq,\ T\le2h,\ M\ge0\)
and \(u\le2(m-s)\). The last follows since at least \(s\)
Y sites have neither neighbor H. Minimize at \(p=q=s\) and
\(x=a-3,y=m-3\), since the coefficients of \(x,y\) are positive
in this range. The difference from \(3mh/2\) at \(d=0\) is
\[
                       3s^2+(2m-2)s-14m+18 .
\]
Its slope in \(d\) before specializing \(d=0\) is \(3m/2+s-5\).
Since \(s\ge7\) and \(s=7\) implies \(m\le19\), the displayed
difference exceeds \(3m/2+3\) throughout. For \(s\ge8\) even
the linear term \(2m(s-7)\) suffices together with the constant.

Now use (7). A separately affine expression in \(x,y\) is
minimized at a corner. At \(d=0\) the corner differences
from \(3mh/2\) are

| Corner | Difference |
|---|---:|
| \((s,s)\) | \(7s^2-(2m+6)s+2m-L\) |
| \((m,s),(s,m)\) | \(4s^2+(2m-4)s-m^2-L\) |
| \((m,m)\) | middle entry plus \((m-s)(m+s-2)\) |

For \(d=0,1\) every corner difference increases with \(s\) at
\(s\ge\rho m+5/8,\ m\ge17\). For the first corner the derivative
is \(14s-2m-6-d>0\), for the middle it is at least \(8s+2m-4\)
and for the last at least \(6s+2m-2\).

For \(m\ge100\) use \(\rho>309/1000\) in the first corner and
the weaker \(s\ge(309/1000)m+5/8,\ L\le52\). This gives at least
\(0.050367m^2+1.59975m-65/64-52\). For the middle use
\(4\rho^2+2\rho=1\). The arbitrary case \(s\ge\rho m+1\)
gives at least \((4\rho+2)m-52\), and the case without HH
at least \((\rho+5/4)m-15/16\). All three bounds strictly
exceed \(3m/2+3\) from 100 onwards. The decimals are exact.

For \(17\le m\le99\) evaluate the four corners directly for
\(d=0,1\) at the least allowed
\[
          s=1+\left\lfloor(\lfloor\sqrt{20m^2}\rfloor+k-2m)/8
                       \right\rfloor .
\]
Here \(k=8\) or \(5\) respectively. The square root is irrational.
The minima of \(F-2h(G-1)\), with an attaining \(m\) in parentheses,
are as follows. The full calculation is in
[audit_bundles.arithmetic](audit_bundles.py).

| Case | \(d=0\) | \(d=1\) |
|---|---:|---:|
| Arbitrary | 18 (29) | 6 (22) |
| Without HH | 18 (17) | 14 (30) |

This proves both assertions. The only separate small-input result
needed here is [S16](UNIVERSAL.md) through \(m=16\).

## A second eligible site in many runs

Suppose \(s\ge 3m/10+1\). It is enough that
\(W-2pq\ge s^2/2\). Indeed this last condition holds if both
parities have at least \(s/2\) runs with two or more eligible
sites. Every such pair of runs contributes at least two beyond
its first pair of sites, for a total of at least \(s^2/2\).

Use S16 again below 17. For \(A,B\le3\) use the preceding
argument for few short gaps, now with \(s\ge7\) and \(s=7\)
implying \(m\le20\). Otherwise (5) gives
\(M-2u-2t\ge-24\). When \(b\ge2\), at least two short gaps on
the more numerous marked side face at least \((u-2t-4)_+\)
marks each. With the middle-row bonuses this gives at least
\(t^2-8t-8\ge-24\) after the deductions. For \(b\le1\) take
two short gaps against at least \((u-6)_+\) marks each,
leaving at least \(-14\).

Use (1) and (4) to get
\[
        2hV\ge 3am+\tfrac72s^2+(s-2)(x+y)-mx-ay+2xy-24 .
\]
The slopes in \(d\) are unchanged and all four corner derivatives
in \(s\) increase. For \(d=0,\ s=3m/10+1\), the first and middle
corner differences from \(3mh/2\) are respectively
\(0.075m^2+1.3m-20.5\) and \(0.005m^2+2.1m-21.5\). The bottom
corner still exceeds or equals the middle. These bounds suffice
at \(m\ge100\).

For \(17\le m\le99\) put \(s=\lfloor(3m+19)/10\rfloor\) and
test the same corners against \(2h(G-1)\). The minima are
\(45/2\) at \(m=20,d=0\) and zero at \(m=30,d=1\). The only
zero occurs at \(s=x=10,y=30\). A separately affine expression
is a convex combination of its corner values, with positive
weight on at least one other corner away from this point.
At the exceptional corner \(B=0,\ t_Y=t=0,\ A=21\).
Equation (5) gives \(M\ge21(u-4)_+\), so \(M-2u\ge-8\).
This restores a strict inequality and proves the third condition.

## Checks

Run `python3 audit_bundles.py`. An exhaustive subsequence search on
3,969 pairs of short/long lists through size six agrees with the
prefix optimization. An independent all-predecessor search supplies
the weights in (1). The audit checks every word of lengths one
through eleven with both parities present and 360 additional sampled
words. It checks both pair bijections, the exact sum on 2,526
multi-run words, 40,291 cuts, 16,586 internal and 4,501 terminal
insertions and 43,348 literal walks, checking the available rays
and scoring directly by index pairs. Of the longer examples 27
pass the degree test by (1) when all three S74 cut averages fall
short. The comparison concerns these specific bounds only.
There are also 3,198,976 corner checks and 399,872 checks with
few short gaps, plus 399,872 corners for the third condition.
Three separate 61-H fixtures exercise the counts at the unique
arithmetic tie, with different choices of backbone HH edges.
The full solver passed all 65,520 exact comparisons at lengths four
through fifteen. The lowest observed ratio on the 64,080 positive
optima was 1/2. External review and formal verification are pending.

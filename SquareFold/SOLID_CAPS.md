# Three eighths from two-step density, allowing arbitrary consecutive H's

**S125 theorem, proof corrected at S144.** Let \(n\ge m>0\) count the H's by index parity in
a finite linear HP word. On the same respective parities let \(A_0,B_0\)
count the indices \(i\) where both \(i\) and \(i+2\) are H. Include
overlaps and both HPH and HHH. Use the ordinary four-neighbor square
lattice with free ends and count nonconsecutive H contacts.

If \(A_0,B_0>0\) and
\[
                         \frac n{A_0}+\frac m{B_0}\le 3,            \tag{1}
\]
[solve.best](solve.py) constructs an injective unit-step walk with
**at least three eighths of optimum**, in deterministic polynomial
time. In particular two thirds of the sites on each parity having an
H two indices later suffices. There is **no restriction on HH**, no
size cutoff and no additive loss. For \(m=0\) the optimum is zero.

This removes the extra hypotheses from [S124, condition 1](GAP_PRODUCT.md).

For an equality example start with 21 consecutive H's. Three steps
after the block put the first site of a run of 20 H's with 11 gaps
of two and 8 of four. After a gap of three start a final run of 19
H's with 10 gaps of two and 8 of four. Fill all other sites with P.
This gives \(n=m=30,\ A_0=B_0=20\). There is one long H block and
one eligible run of each parity.

The unrestricted question remains open. This proof combines the
[S124 five-row drawing](GAP_PRODUCT.md#2-a-new-local-price) with two
cap contacts and two-column paths for consecutive H's. Only the final
small-size arithmetic requires a new finite check.

### Correction and regression

The original derivation of (4) deducted too little for HPH gaps
facing end marks in **both** readings. For example take two copies
of \((\mathrm{HP})^{28}\mathrm H\) concatenated and use the direct
closure below. Summing the prices (3) over both orientations gives
6,706, below the former claimed lower bound 6,772 for that sum.
The corrected lower bound is 6,676. This is a failure of a price
estimate. The walk guarantee in the theorem is unchanged.

The corrected proof counts both marks, strengthens the window and
hook estimates, and extends the independent finite checks to 207.
It supersedes the old formula and numerical checks. No change
to the drawing algorithm is needed.

## 1. Which circle to draw

Each contact uses one site of each parity. The degree bound is at
most \(2m+1+[n>m]\), using at most two free sides at each internal H
and one more per H end. By [S110](PREFIX_SHARDS.md) take \(m\ge26\).
By S124 assume the original word has at least two HH edges and at
most ten maximal H blocks of length at least two.

Put \(h=n+m,\ d=n-m\). If \(d\ge8\), S124 (3) on its padded word
gives \(2hV\ge3nm-4m-2h\) since (1) holds. This exceeds
\(3mh/2+2m+d\) by \(3md/2-10m-3d>0\), so S124 (6) suffices.
Take \(0\le d<8\).

Normally close the word by adding two P's at even length, three
at odd length. Make only the following exceptions.

* If \(d=0,\ m\equiv1\pmod4\) and both ends are H on opposite
  parities, directly connect the ends. Opening this edge after
  drawing adds one actual contact. If the word consists entirely of
  H's in this case, two adjacent rows of \(m\) sites in reverse
  orders give \(m-1\) contacts and suffice.
* If \(d>0,\ m\equiv2\pmod4\) and both ends are H on the minority
  parity, close with just one P. Set \(j=1\) in this case and
  \(j=0\) otherwise. This adds one short gap on the minority parity.

All circles now have a P. Count contacts on the cycle with the closing
edge treated as covalent. Deleting the padding preserves every counted
contact. In the direct closure case also use the extra contact just
described. It suffices to reach the following **cycle** demand.
\[
 G=\left\lceil\frac{3C}{8}\right\rceil,\qquad
 C=\begin{cases}
  2m & d=0,\\
  2m+1 & d>0,\ m\equiv2\pmod4,\ j=0,\\
  2m+2 &\text{otherwise}.
 \end{cases}                                                       \tag{2}
\]
Indeed with equal counts only residue one can require an extra
contact for the increase from \(2m\) to \(2m+1\). Both parities
would have to supply an H end. For unequal counts, \(2m+2\)
requires both ends on the minority parity.

Use \(X,Y\) for the two parities in the order \(n,m\). On this
circle let \(A,B\) be their short counts, and put
\[
 x=n-A,\quad y=m-B,\quad w=x+y,\quad S=3AB-mA-nB.
\]
Thus \(A\ge A_0>n/2,\ B-j\ge B_0>m/2\) by (1) and the fact
that each linear list has a last site. In particular
\(3A(B-j)\ge mA+n(B-j)\) and \(S\ge0\).
Write \(u\) for the number of HH edges and \(b\) for the number
of maximal H blocks of length at least two on the circle. We have
\(2\le u\le2m,\ 1\le b\le11\). Direct closure can add one block.

## 2. Three additions to the drawing lemma

Use both orientations of the S124 cuts. In an orientation with the
first parity read forward, take an arc of as many H sites as the
total of the **other** parity. Match its first-parity sites in order
against the other-parity sites of the complement read backward.
Each cut with a nonempty matching supplies horizontal rungs.
Each opposite site pair occurs exactly once per orientation by the
[S124 product calculation](GAP_PRODUCT.md#3-summing-the-cuts).

Recall its local price \(P\). For short bits \(s,t\), previous
short bits \(s',t'\), hook bits \(f,g\) and end marks \(i,j'\),
\[
 P=3st-s-t-(s-s')(t-t')+f(1-t)+g(1-s)+3fg+2(it+j's).
\]
A hook is an interior H at odd distances at least three from both
ends of a long advance. An end mark is an H one step before its
end. A short advance with middle H will be called a triple.

**More credit for a marked advance.** Give one further unit of
price to an end mark facing a triple. For a long left advance use
the lower excursion from a free left ray. The mark now touches both
the old left H and the right triple's middle H. The latter rises
straight on the right. Both outgoing rays are clear. These two
bonuses supply four doubled units. The cost \(1+P\) including the
increase is three unless the previous short mask was left only,
in which case it is four. The S124 incoming left-ray column is
always at least −1 and is zero in that exceptional row L.
This proves the new inequality. Reflect for the other side.
Write \(P^*\) for the resulting price.

**One extra half contact at either cap.** Give a cap a credit of
one in doubled units if, from either endpoint, it has an interior
H an odd distance \(s\ge3\) along the cap with at least two more
steps to the other endpoint. For cap length \(D\) set
\(a=(s-1)/2,\ k=(D-s)/2\). With the left ray clear, use the path
\[
 (0,0),\ (-a,0),\ (-a,1),\ (0,1),\ (0,k),\ (1,k),\ (1,0)
\]
with unit steps between successive points. The interior H at
\((0,1)\) touches the left endpoint. This uses only the left ray
on the old row. Reflect for the right and turn downward for the
opening. All other cap points are strictly on the cap side of
the row. The plain U is always an alternative.

At the closing cap the required single-ray column in any of the
five S124 rows costs at most one doubled unit, and we gain two.
At the opening, use the **actual previous short mask**, coming
from the two gaps spanning the opening boundary. Read from the first
arm to the second around this cap. The unused H's first have the
opposite parity to the first arm and then its own parity, by the
choice of the opening pair. Hence any cap H giving the extra contact
lies within the preceding gap of the side it touches. That gap is
long, since this H is at least three steps away. Its row is O or
has just the other side short. The ordinary
opening supplies balance zero in all four columns, and the new
opening supplies two for the empty mask and the opposite single
ray. Their maximum dominates the required row **plus one**.
Consequently both cap credits can be used together, even with one
rung. Unit caps still cost a rung as in S124.

**Rectangles on consecutive H's.** For a maximal stretch of
\(t\ge4\) transitions with triples on both sides, use the following
left path from \((0,0)\) and reflect in \(x=1/2\) on the right.
Put \(k=t\bmod 2\). At odd \(t\) first rise to \((0,1)\).
For \(r=k,k+2,\ldots,t-2\) append
\[
                  (-1,r),\ (-1,r+1),\ (0,r+1),\ (0,r+2).
\]
At odd \(t\) append \((0,t+1)\). Each path uses exactly \(2t\)
steps. The only old row use is at even \(t\), when we request
both rays. The final rays are free.

There are \(t+k\) new edges between arms. On each arm a filled
two-column rectangle of height \(t-k\) has \(3(t-k)-2\) edges,
of which \(2(t-k)-1\) are backbone edges. Thus the gain counting
new rungs is \(3t-2-k\) before the usual unit cap deduction.
The price including rungs is at most \(4t\) in doubled units.
At even \(t\) obtaining both rays costs at most two doubled units.
At odd \(t\) there is no incoming cost. This leaves at least
\(2(t-3)\) extra doubled units in either case, with both rays
clear, sufficient for any next row. Equivalently charge two per
window of **four** successive paired triples, counting overlaps.

All these contacts are distinct. In particular an internal rectangle
edge counted as a bonus has an intervening path of at least three
steps. Only the outermost or innermost cross-arm edge can be covalent.
For \(l\) rungs, \(c\) unit caps, \(E\) cap credits and \(F\)
four-transition windows we have proved
\[
                2V_{\rm cut}\ge3l-1-2c+\sum P^*+E+2F.             \tag{3}
\]
[solid_caps.py](solid_caps.py) implements (3) by retaining the best
score for each outgoing mask with backpointers. It tries both cap
directions and the plain U. All other moves are the S124 moves.
There are \(2h\) cuts with at most \(h\) rungs apiece. Scanning
advances and caps within each cut takes at most linear time in the
word length, since their interiors are disjoint. Only the best
schedule has to be drawn. The combined solver can skip this branch
if three eighths has already been reached against a valid upper bound.

## 3. Summing over the two orientations

Let \(a,v\) count triples on the X and Y lists respectively, using
the parity of the **endpoints**. Put
\[
 T=a+v=u-b,\quad s=a-v,\quad
 e_X=b-s,\quad e_Y=b+s,\quad
 D=\min(x,A-a)+\min(y,B-v).
\]
Across both readings \(e_X,e_Y\) count end marks. Indeed a solid
H block contributes one at the second H from either end. A block
of even length has equally many triples of both colors and one
mark of each color. At odd length the starting color has one more
triple, and both marks have the other color. In particular \(|s|\le b\).

Write \(p,q\) for the numbers of hooked gaps on X and Y, and \(R\)
for their minimum. Introduce
\[
\begin{aligned}
 H_* &=p(y-2)+q(x-2)+3pq-8R+4[p=q>0,\ T>0],\\
 L(e,c,t)&=\begin{cases}
  0 & e=0,\\
  \left[e(2c+t-3\min(e,2))-2\min(e,2)(c-t-2)_+\right]_+ & e>0,
 \end{cases}\\
 M_*&=L(e_X,B,v)+L(e_Y,A,a),\\
 z&=(u-7b-8)_+,\qquad
 Z_*=\begin{cases}
  2\lfloor z^2/2\rfloor & b\le2,\\
  (z^2-b^2)_+ & b\ge3.
 \end{cases}
\end{aligned}
\]
Here \([\,]\) around a condition means its indicator and \(z_+=\max(z,0)\).
For the best cycle score \(V\) of the two orientations we claim
\[
 2hV\ \ge\ 3nm+S+2h-2w-D-6u-2b+H_*+\frac{M_*+Z_*}{2}.           \tag{4}
\]

### The ordinary price

Sum (3) over cuts and average orientations. First leave out the
cap credits, rectangles and all end marks. Assign the outgoing price
even to the last pair of each cut, then subtract the missing price.
As in S124 the product of the two short-bit differences sums to zero.
The full product including rungs gives \(3nm+S+py+qx+3pq\).
The initial loss is at most \(h\), and all unit caps cost \(2u\)
by the same pair bijection.

In the circular H list a run consists of consecutive sites of one
parity. There are \(r\) runs of each parity. The terminal pair
straddles the boundary after the first arc, using the last site of
the first parity before it and the first site of the other parity
after it. Both outgoing gaps span this boundary. At most \(2R\)
boundaries have both gaps hooked, since each hook spans a run
and only the two ends of that run can face another hook. When
\(p=q>0\) and \(T>0\), at least one run is enclosed by a short
gap. The hooked runs are a nonempty proper subset of the runs on
a circle. At most \(2R-1\) boundaries join two of them.

Each terminal price without end marks is at most one, plus four for
a double hook. At the \(h-w-T\) boundaries of HPH short gaps the
price is at most −1 except that a short gap preceded on its own
list by a long one can have price zero. There are at most \(D\)
exceptions by injection into the preceding long gaps on each list.
These cuts are nonempty since an empty first-parity list would put
all of the other parity in the first arc, whose two ends would
both be run changes. The total missing price is therefore at most
\[
 h+8R-4[p=q>0,\ T>0]-2(h-w-T)+D .
\]

### Cap credits and marks

For a closing cap look at the \(h-2r\) boundaries inside runs.
At each such boundary an H of the run is strictly inside the cap,
on the way to the endpoint of the other parity. It is at least two steps from the same-parity
endpoint. The other distance is odd. Failure requires that there be
just one such intervening H and that it be adjacent to the endpoint
of opposite parity. This is the edge at one end of a solid H block,
since the intervening H has a same-parity neighbor in the H list
on its other side. More explicitly, for forward X the edge goes
from X to Y. It can be the first edge of a block for a boundary
inside X, or the last for one inside Y. Thus a given block might
pay at **both** ends in one orientation. In the two orientations
together each first or last incidence pays at most once. The
opening calculation is the reverse, using the boundary before the
first arc. Consequently the **average combined** credit is at
least \(2h-4r-2b\).

Let \(l_X\) count the long unhooked X gaps enclosing a nonempty
Y run, and define \(l_Y\) symmetrically. Every enclosed run with
no hook consists solely of sites adjacent to the enclosing
endpoints, so each such long gap uses at least one end mark in
the two readings. We have
\[
 r=p+a+l_X=q+v+l_Y,\qquad
 l_X\le e_X,\quad l_Y\le e_Y .
\]
The cap lower bound is thus
\[
 2h-2p-2q-2u-4b+2(e_X-l_X)+2(e_Y-l_Y).                         \tag{5}
\]

Consider the X end marks facing \(c=B\) short gaps, \(t=v\)
of them triples. Put \(e=e_X\). The full product of these
marks over the two readings pays \(e(2c+t)\).
At a missing terminal pair with a triple, its middle X must be
an endpoint of this marked X gap. There are at most two such
boundaries per mark. If \(e=1\), only one end of the entire
marked gap can be adjacent to a Y, so there is at most one.
The triple deduction is at most \(3e\min(e,2)\).

For the HPH deduction work in the sum of both readings. Write
\(g=c-t\) and \(l=l_X\). In each long X gap enclosing Y sites,
let \(j\in\{0,1,2\}\) count its ends immediately adjacent to an
enclosed Y. These are the end marks from the two readings, so
\(\sum j=e\). A Y gap of type HPH is inside one Y run, enclosed
by a unique long X gap. Its missing price for marks is at most
\(2j\), since only the terminal boundary between those two Y
sites can charge it, once per reading. In particular one HPH
can cost **four**. The last terms in (5) supply \(4(e-l)\)
in the sum of both readings. Each unhooked gap contributes
\(j-1\) to \(e-l\), and each hooked one contributes \(j\).
These contributions are nonnegative.

* If \(e=l\), each marked gap is unhooked with just one adjacent
  end. Its run has only one site, hence no HPH loss.
* If every gap has \(j\le1\) and \(e>l\), the loss after the cap
  credit is at most \(2g-4\).
* If some gap has \(j=2\) and \(e-l\ge2\), the net loss is at most
  \(4g-8\).
* In the remaining case \(e-l=1\) and a gap has \(j=2\).
  That gap must be unhooked. It encloses exactly two Y sites
  and can cost at most four. Every other marked gap has zero
  contribution to \(e-l\) and encloses only one Y. The cap
  credit pays the entire loss.

Thus the net HPH deduction is bounded above by
\(2\min(e,2)(c-t-2)_+\), as used in \(L\). The surviving products
and the extra cap credit are nonnegative, so we may truncate the
bound below at zero. Exchange X and Y for the other side. This
proves the \(M_*/2\) contribution to the average.

### How many windows survive?

In a solid block of length \(l_i\), put \(z_i=(l_i-8)_+\).
There are \(z_i\) starts with eight H's immediately following them
and \(z_i\) ends with eight H's immediately preceding them. Shift
each end back eight, so the two lists coincide and parity is
unchanged. Each opposite pair of start and end occurs once in
the product with the corresponding forward color.

It gives a real four-transition window when the inward circular
distance from start to unshifted end exceeds 16. Indeed both
arms then still have their next site in each of the four steps.
At a premature terminal pair the outgoing advances would meet or
cross since both span the terminal boundary. Distinct solid blocks
always give distance greater than 16, because the intervening arc
contains the two lengths eight and at least one non-H site.
Within the same block, it suffices that the positions in the
shifted list differ in absolute value by at least nine. With the
end later this is immediate. With the start later the inward arc
goes around the outside of the block.

Put \(f(z)=\lfloor (z-8)_+^2/2\rfloor\).
Within one block the number of ordered opposite pairs at distance
at least nine is \(2\lfloor (z_i-8)_+^2/4\rfloor=f(z_i)\).
Subtract eight from the larger index to count them. For distinct
blocks the number of ordered opposite pairs over both readings
is at least \(z_i z_j-1\) per unordered block pair, since each
alternating list has imbalance at most one.

For positive integers \(a',b'\) we have
\[
 f(a'+b')\le f(a')+f(b')+a'b'-1.
\]
If the sum is at most eight this is immediate. Otherwise the
difference
\[
 2a'b'-(a'+b'-8)_+^2+(a'-8)_+^2+(b'-8)_+^2
\]
is at least 15. If both arguments are at least eight it is 64.
If just one is below eight, say \(a'\), it is
\(16a'-a'^2\). If both are below eight it is
\(64-(8-a')^2-(8-b')^2\), with positive deficits summing to
at most seven. This slack suffices for both floors and the
subtracted one.

Thus when \(b\le2\), the number of ordered pairs is at least
\(f(\sum z_i)\), also true when one or both sizes vanish.
Since \(\sum z_i\ge u-7b\), this is at least \(Z_*/2\).

For more blocks, summing the separate bounds gives at least
\[
 \tfrac12\sum_i (z_i-8)_+^2+\sum_{i<j} z_i z_j-\tfrac12 b^2
 \ \ge\ \tfrac12\left[(\sum_i z_i-8)_+^2-b^2\right].
\]
For the last inequality use superadditivity of the convex
function \(t^2-(t-8)_+^2\), which vanishes at zero. With
nonnegativity this gives \(Z_*/2\). The distinction matters.
Eleven blocks of length nine can have all their shifted
singletons on the same parity. The pair count then vanishes,
whereas \(f(11)=4\).

Each counted window contributes two in (3) and we average the
two readings, proving the \(Z_*/2\) term. Combining with (5)
and the ordinary price proves (4).

## 4. Comparison with the target

It suffices that the right side of (4) strictly exceed \(2h(G-1)\).
The following estimates are useful for all sizes.
\[
\begin{aligned}
 H_*&\ge-6b-12,\\
 H_*&\ge w-9+(2+2[\min(x,y)\ge3])[T>0] &&\text{if } u+2b<2m,\\
 M_*/2&\ge\max(0,(b-4)m-6b-2d),\\
 Z_*/2-6u&\ge-42b-66-b^2/2.                                    \tag{6}
\end{aligned}
\]
For the first inequality use \(|p-q|\le |a-v|+l_X+l_Y\le3b\)
and \(3R^2-12R\ge-12\). For the second, at most
\((u+2b)/2\) sites of either color belong to solid blocks of
length at least two. Thus each color has at least one isolated H
and \(p,q\ge1\). With \(p=q=1\) the expression before the indicator
equals \(w-9\). With \(p=q=R\ge2\) its increase over \(w-9\)
is \((R-1)(w+3R-9)\ge1\), since \(w\ge2R\).
With \(p\ne q\), increasing the larger count from equality adds
at least two per step, since \(x,y\ge1\). If \(\min(x,y)\ge3\)
each increase is at least four. At equality the indicator
itself supplies four when \(T>0\). For the third inequality
drop at most \(6e+4c\) per side from \(2ec\), then use
\(A,B>m/2\), \(A+B\le 2m+d\) and \(e_X+e_Y=2b\).
For the fourth put \(z=(u-7b-8)_+\) and use \(z^2/2-6z\ge-18\).

By Cauchy's inequality (1) implies
\(A+B\ge(\sqrt n+\sqrt m)^2/3\ge4m/3\), so \(w\le2m/3+d\).
Also \(D\le w\). For \(d=0\), (2) gives
\(2h(G-1)\le3mh/2\). For \(d>0\), use
\(2h(G-1)\le3mh/2+2m+d\). In particular in both cases
\(3nm-2h(G-1)\ge-m/2-d\).
Using (6) the desired excess is at least
\[
 \tfrac32m-2d-50b-78-b^2/2+\max(0,(b-4)m-6b-2d).
\]
At \(m=208,\ d=7,\ b=4\) the bound is 12. It increases with
\(m\) and is larger for smaller \(d\) or \(b<4\).
For \(5\le b\le11\) the term inside the maximum is positive
and grows by \(m-6\) per step, more than the loss
\(50+b+1/2\) from \(b\) to \(b+1\). The first step from
four to five already gains at least \(208-30-14\) inside
the maximum. This covers every \(m\ge208\).

### Finite check

For \(26\le m\le207,\ 0\le d\le7\) use both values of \(j\)
when permitted in Section 1. Check all integers
\[
 \begin{gathered}
  0\le x<n/2,\qquad
  0\le y\le\left\lfloor\frac{m(n-2x)}{2n-3x}\right\rfloor-j,\\
  1\le b\le11,\qquad \max(2,b)\le u\le\min(2m,h-w+b),\\
  a+v=u-b,\qquad 0\le a\le A,\quad 0\le v\le B,\quad |a-v|\le b.
 \end{gathered}
\]
The bound on \(y\) is \(3A(B-j)\ge mA+n(B-j)\).
The upper bound on \(u\) follows from the number of triples.
The checker deliberately includes some unrealizable profiles.

[The C++ checker](check_solid_caps.cpp) starts with
\[
 C_0=3nm+S-2h(G-1)+2h-3w-2b.
\]
Skip a profile if adding the first, third and fourth lower bounds
of (6) to \(C_0\) gives a strictly positive result. Otherwise put
\(H_0=w-9+(2+2[\min(x,y)\ge3])[T>0]\) when the second bound applies, and
\(H_0=-6b-12\) otherwise. Skip if \(2(C_0+H_0-6u)+Z_*>0\).
For every remaining profile verify
\[
          2(C_0+H_0-6u+w-D)+Z_*+M_*>0.                            \tag{7}
\]
This is twice the required strict excess with \(H_*\) replaced
by its lower bound. The two loops over the short counts use
5,423,087 profiles. After the first reduction the checker examines
6,489,930 block profiles. After the second it checks 10,086,591
refined profiles. The minimum in the last test is **4**.

[The separate Python replay](replay_solid_caps.py) starts with
the minority short count before any change of seam and recovers
the permitted majority short counts by ceiling division. It uses
\(M_*/2\ge2b(\min(A,B)-3)-2(A+B)\) in the reductions and loops over
\(e_X\) to recover \(a,v\). It checks the same 5,423,087 short
profiles and performs 281,657 refined tests. The minimum is again
4, at \(m=26,n=27,A=16,B=21,b=1,u=18,a=8\). Both programs
use only integer arithmetic. This proves (7) throughout the
remaining range and establishes the theorem.

## 5. Reproduction

Run in SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
clang++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined check_solid_caps.cpp -o .scratch/solid
.scratch/solid
python3 replay_solid_caps.py
python3 audit_terminal_marks.py
python3 audit_solid_caps.py
python3 check_gap_product.py
python3 audit_gap_product.py
python3 audit_hook_credit.py
~~~

[The geometry audit](audit_solid_caps.py) independently reconstructs
the cuts and the price of each pair, counts four-transition windows
with overlaps, and checks the sum against (4). For every cut it
constructs the actual cycle and checks injectivity, all backbone
steps including the seam, and the score from coordinate neighbors.
It includes short binary words through length 11, seeded longer
inputs, consecutive H blocks and tests of both special seams.
The replay checked 63,456 walks on 4,051 words, 35,490 cap
credits, 82,588 overlapping solid windows and 1,006,284 physical contacts. The two special closures
occurred on 46 and 60 words respectively. The equality example
and three additional examples also test the combined solver.
[The terminal audit](audit_terminal_marks.py) checks the mark
deduction separately, using each actual boundary in both
orientations. It visits 79,296 sides including 20,568 HPH
gaps charged twice. It counts literal shifted pairs for
118,754 lists of block sizes and tests the eleven-singleton
obstruction to extending the two-block improvement.
These tests supplement the proof. The finite comparison uses the
integer checkers above. External review and formal verification
are pending.

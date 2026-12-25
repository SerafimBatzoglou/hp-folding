# Using a run end in two different folds

**S90.** Let \(m\le M\) be the numbers of H's on the two index
parities of a finite linear HP word. Use the ordinary square lattice
with four neighbors, unit backbone steps, distinct vertices and free
ends. A contact is a nonconsecutive adjacent pair of H's.

**Theorem.** The polynomial algorithm [solve.best](solve.py) achieves

\[
 V\ \ge\ \frac{173}{500}\,\mathrm{OPT}-\frac{21}{10}.
\]

There is no restriction on HH. The following are guarantees with
**no additive loss**.

| Sufficient condition | Fraction of OPT |
|---|---:|
| \(m\ge2100\) | \(691/2000=34.55\%\) |
| \(m\ge10500\) | \(3459/10000=34.59\%\) |
| \(m<512,\ M\ge\lceil123m/100\rceil+11\) | \(3/8\) |
| \(m\ge512,\ M\ge\lceil27m/22\rceil+11\) | \(3/8\) |

Keep the guarantees of [S89](SWITCH_ENDS.md), including the smaller
additive loss at its coefficient, and [S16](UNIVERSAL.md) for
\(m\le16\). The uniform three-eighths problem is open.

The new point is that consecutive H's can obstruct a restoration in
one construction while identifying a usable pair of marked gaps in
another. We count these obstructions separately in the two readings.
The counts need not agree.

## 1. Two inequalities on one selection

Pad the word with four P's if even and five if odd to form a circle.
Select \(N,L>0\) H's of opposite parities X and Y respectively,
retaining all letters in the drawing. Let \(u\) count backbone edges
between the selections. In each reading and parity independently,
partition each maximal cluster with gaps two into doubles, leaving a
singleton **first** in an odd cluster. Write \(a,b\) for the two unit
counts, \(x=N-a,\ y=L-b\) for the double counts, and \(k=2b-L\)
for the Y singleton count. These inventories do not depend on direction.

For \(a>b\) use the two rows of [S87](RESTORE.md), one for each
reading. A token is a unit ordered by its **last** site. For X this
site is called its center. Consecutive centers are at least four
apart. Starting after a minimum of the running count X minus Y,
cancel each Y against the latest uncanceled center. Each surviving
center makes one plain slot. Each Y ends a marked slot. In a run of
\(v\) consecutive marked slots between plain slots there are \(v\)
centers, with at least \(i\) in its first \(i\) slots. Assign the
\(i\)-th center of this run to rank \(i\).

Flag a run when its last Y site is one step before the next plain
center. Include plain singletons as well as doubles. Let \(f_1,f_2\)
count flags in the two rows. Each lies between 0 and
\(\min(b,a-b)\). For \(a=b\) set both to zero. Put

\[
 r_i=(\min(x,b)-k-f_i)_+,\qquad l_i=(k-f_i)_+,\qquad
 R=r_1r_2+l_1l_2+f_1f_2 .
\]

For \(a\ge b\) the best score of the constructions below satisfies

\[
 \begin{aligned}
 4aV &\ge 2a(L+2b)-4b^2+R-4u-2x-2a,                  &&\text{(1)}\\
 2(a+b)V &\ge NL+2ab-(a+b)-2u+
      \tfrac12\sum_{i=1}^2 f_i(f_i-3)_+.              &&\text{(2)}
 \end{aligned}
\]

The version of (2) with flags omitted holds in either naming order
by [S88](COUPLED_MARKS.md). All charges below are in **half contacts**.

## 2. Drawing certificates

For a nested list of matches with total charge \(H\) we use the
guarantee \(\lfloor H/2\rfloor-c\), where \(c\) is the number of
closing arcs of length one. Here are the two extensions of the
earlier finite inductions. In an incoming gap 1 and 2 mean exact
lengths, and 3, 4, 5 mean lower bounds of the same parity.

* **Directed lists.** Use all the prices in
  [S89, Section 1](SWITCH_ENDS.md#1-a-drawing-with-two-prices-for-a-singleton-partner).
  A single X against a Y double earns 4. Against a Y singleton it earns
  3 at opening, at unchanged orientation with entries \((4,4)\),
  or at a switch with \((3,5)\). At switches \((1,3),(3,3)\)
  it may instead earn 2 and 1 respectively. Entries are given in
  the order of the new X and Y roles. **Add two doubles at price 5**
  at opening, at unchanged orientation with either entry 2 or 4, or
  at a switch with entries \((1,3)\) or \((3,3)\).
* **Symmetric lists.** Use a fixed X arm and a fixed Y arm. Each
  side has gap list \((4),(4,2)\) or \((2,2)\), including the
  internal gap of a double. At opening ignore the incoming gap.
  The basic price is \(2+|X_{\rm unit}|\,|Y_{\rm unit}|\).
  After opening add **one** if the two lists can be labeled
  \[
    X\in\{(\bar4),(4,\bar2),(2,\bar2)\},\qquad
    Y\in\{(\bar4),(\bar4,2)\},
  \]
  where a bar specifies an H immediately before the destination
  in that arm's reading. These are the only bonus labels required.

For clarity, the certificate method uses a set of attainable records
after each prefix. A record gives the current rung interface, pending
advances on both arms and a lower bound on twice the current contact
gain minus the charges so far. Open with one contact between first
sites, or two by using a double on one side in the horizontal or
vertical opening. Leave unused second sites pending. Subtract the
next charge and append its advances. At a switch allow only even
pending advances and absorb those by skipping into the new incoming
gap. Close under consumption of nonempty prefixes of both lists
using the physical moves of [S85](UNIT_SWITCH.md) for directed lists
and [S88](COUPLED_MARKS.md) for symmetric lists. Add twice the gain
each time. In particular the symmetric procedure uses S88's marked
horizontal moves with literal first and last interior H positions.

Keep at most one advance per side at a directed boundary and two at a
symmetric one. A stronger balance and additional free rays can replace
a weaker record with the same pending data. Thus if every record in a
previously checked set has a witness in a successor, the successor
inherits all continuations. The forward calculation discards balances
below −10 and clips above \(2+(v\bmod 2)\) for balance \(v\).
The separate replay uses recursive consumption, clips at 1 and
discards below −12 (−9 for the old directed labels).

| Calculation | Directed states / transitions | Symmetric states / transitions |
|---|---:|---:|
| [Forward](check_flag_pairs.py) | 203 / 3,033 | 102 / 1,519 |
| [Replay](replay_flag_pairs.py) | 31 / 453 | 82 / 1,219 |

Both include the initial state and check closure over every allowed
next label. Every noninitial successor contains a balance at least
−1. This proves the drawing guarantee by induction, with the end
closures of S85 and S88. Unconsumed sites lengthen the inner cap.
Remove the padding to recover the original linear word. The solver
uses the corresponding physical scheduler with actual lengths and
unclipped gains.

## 3. Directed comparison

Suppose \(a>b\). Use all \(a\) cyclic alignments of the two rows.
In a singly marked column match the Y unit to the opposite plain
center. In a doubly marked column match the center of smaller
ordinal to the Y unit of larger rank. Average the two fixed choices
of priority at ties. Leave doubly plain columns unused for now.

The order argument of [S89, Section 2](SWITCH_ENDS.md#2-charging-the-switches)
uses only the spacing of the centers within each reading. A run can
supply centers only in an initial stretch where the opposite marks
have larger ranks or lose the priority tie. If it supplies center
\(i\), its partners through rank \(i\) are unused. A used center
cannot be immediately followed in token order by a used Y. Thus in
its own row it cannot be inside a used Y double, one step before a
used Y or three steps before a used singleton. In the last case a
possible intervening Y would end two steps before the singleton,
violating grouping. No center can intervene by spacing.

Credit 4 for a Y double and 3 for a Y singleton. Deduct one for a
singleton facing a plain center after a flag if the flagged partner
was used. This includes every possible one-step switch into the center.
A marked center one step after a Y would leave that earlier partner
unused. The other entry conditions follow from the preceding exclusions.

At aligned run ends let V be the row supplying the center and U the
other row. If V is flagged, insert its unused final Y site against
the next plain U center. Both next slots are plain. The advance on V
is at least three by spacing from the next V center. The U advance
is one exactly when U is flagged. The insertion therefore earns
\(1+[\text{U flagged}]\). On V the skipped plain center keeps the
next X center at least five steps away. On U the inserted center is
plain and so has the ordinary outgoing conditions. The insertions
use disjoint doubly plain columns.

**Restoration.** On the original matches only, restore the earlier
site of each X double facing a Y double unless a used Y ends one
step before that center on its row. The exception can occur only
at a plain center just after a flag. The incoming X advance shortens
by two from at least four if even and at least three if odd. The
outgoing site is unchanged. This earns one extra half contact by
Section 2. No insertion obstructs a restoration, since a plain
center was skipped after the inserted Y.

### Savings that can be kept simultaneously

The two rows together start with \(2a(L+2b)\) over the shifts.
Deduct four per doubly marked column, for \(4b^2\) in total.
Every discarded Y singleton saves one relative to that deduction.

Fix a pair of runs of lengths \(v,u'\), now using V and U as fixed
row names. Charge a loss after the V flag facing singleton rank
\(j\) in U to the comparison of ranks \(v,j\) over all shifts.
If \(j>1\), the preceding column has ranks \(v,j-1\) and V's
partner must be used. Thus the loss is at most one for \(j\le v\),
one half for \(j=v+1\), and zero beyond. This includes the trivial
bound for \(j=1\). Use the reverse assignment for losses after U.

* With a final V double, the singleton saving covers \(j<v\).
  Residual costs at \(j=v,v+1\) are at most one half each. Hence
  the residual is at most one if V is shorter, one half at equality
  and zero if V is longer. These are the probabilities that V supplies
  the center at aligned ends.
* With a final V singleton the comparison saves one unconditionally.
  The only comparison chargeable in both directions is the comparison
  of two flagged final singletons. It leaves at most one unpaid.

With one flag the insertion therefore covers the residual on average.
With two flags the total residual is at most **one**, since in the
double case the two supply probabilities sum to one, and the shared
singleton exception has no double cost. The insertion earns two.
Reserve the other one for each such pair, giving \(f_1 f_2\).
All comparisons of two singletons neither of which ends a flagged
run retain their entire saving. There are at least \(l_1 l_2\).

Independently tag every X double in a marked run at its ordinal rank,
including the identity of its run. Assign unblocked plain X doubles
arbitrary unused ranks until exhausted, excluding all plain centers
just after flags. At least \(\min(x,b)-f_i\) tags are available in
row \(i\). Delete tags at Y singleton ranks, leaving at least \(r_i\).
For each pair of retained tags the earlier ordinal supplies a center
against the opposite double, with priority at equality. For a plain
tag use the actual plain slot against that opposite partner in the
collection of shifts. Every such restoration is legal. Distinct
credited pairs cannot use the same match, since the supplying center
identifies its tag and the opposite partner identifies the other rank.
This yields \(r_1r_2\) on top of the savings just proved.

When \(a=b\), shift X units from one reading directly against Y units
from the other. All eligible restorations are safe. The total charge is
\(a(L+2b)+xy\). Its excess over \(2a(L+2b)-4b^2\) is
\(ak+xy\ge k^2+(x-k)_+^2\), since \(y=a-k\) and \(x\le a\).

### End costs

Use the decreasing circle correspondence of
[S87, Section 4](RESTORE.md#4-splitting-and-paying-the-ends) on
**first** sites after restoration. Each shift splits into at most
two nested lists. Drop a final pair if the inward distance between
first sites is at most the sum of their extensions. One double with
distance one has two backbone adjacencies, paying its charge of four.
Two doubles with distance one or three have three adjacencies, paying
five. Any remaining unit cap costs two. A base center and partner
occur together at most once per supplying direction per priority.
Thus these end costs are at most \(4u\) per priority over all shifts.

An insertion can cost two at a unit cap. Its Y site lies immediately
before the next plain V center. If adjacent to the inserted U center,
the centers cannot coincide, since in the opposite reading the same
Y would then cancel the plain center. Hence they flank the Y. It
must end its U unit too, since a double containing the plain center
would cancel it. Both runs are flagged. Both following X units are
doubles, since each center has a selected X two steps earlier in its
own reading. The middle Y identifies a unique pair of run ends and
a unique shift. At most \(x\) such pairs exist, by counting the
following doubles on either fixed row. This costs at most \(2x\).

Rounding costs at most one per list, hence \(2a\). Average over
priorities and bound every list score by the maximum to obtain (1).

## 4. Symmetric comparison

Fix one reading as forward. Group X forward and Y backward.
A flag names a Y site \(z\) ending its run and a plain X center
\(q=z+1\) in forward coordinates. There is no selected Y at \(z+2\).
If there were, it would either be in the same unit, contradicting
the end at \(z\), or start another unit ending by \(z+4\), before
the next possible center. That unit would cancel \(q\).

Thus \(z\) is a first site of a backward Y unit with a long incoming
gap marked by \(q\). The X unit ending at \(q\) is either a singleton
with long entry marked by \(z\) or a double with internal step marked
by \(z\). Name its first site \(s\), which is \(z+1\) or \(z-1\).
The \(f=f_i\) names in this reading identify distinct units on both
sides. Every named X against any named Y after opening earns the
extra half contact of Section 2.

Use the \(a+b\) cuts on first sites of [S85](UNIT_SWITCH.md).
Every unit pair occurs once before overlap removal. For a fixed
named X with first site \(s\) we lose at most three named Y units
to opening or overlap. For \(f\le3\) this is immediate. Otherwise
let \(r\) be the preceding X first site.

* An opening cut is between \(r\) and \(s\). Its first Y is the
  last Y representative before the cut. The only possibility outside
  \((r,s)\) is the last before \(r\). For a named Y inside, its
  associated X first site differs by one and so is \(r\) or \(s\).
* An overlap at distance one has \(z=s+1\). The X center named by
  this Y is \(s+2\), so its X unit has to be the double starting at
  \(s\). That name is already included. Distance three would require
  a double starting at \(s\) and a named Y at \(s+3\). The latter
  forces a double ending at \(s+4\) and using \(s+2\) again, impossible.

We therefore gain at least \(f(f-3)_+\) over the cuts. The basic
price sums to \(NL+2ab\). By the S85 end calculation the overlap
and unit caps cost at most \(2u\), and rounding at most \(a+b\).
Average the two readings to prove (2).

## 5. Arithmetic of the approximation

Each contact uses both parities. An H has at most two available
edges, plus one at a chain end. Thus \(\mathrm{OPT}\le U\), where
\(U=2m+1\) for equal counts and \(2m+2\) otherwise. For ordinary
inputs select \(m\) minority sites and \(m+[M>m]\) majority sites.
For the surplus assertion select \(m\) and exactly the threshold
in the theorem. Take the first sites in each parity.

Below \(m=512\) the ordinary additive assertion follows directly
from S89. The coefficient difference is less than 0.00051 and
\(U\le1024\) for \(m\ge24\) in this range, leaving enough of
the difference \(2.1-1.5\). Below 24 use \(U\le48\) and the
difference \(2.1-1.82\). For surplus use S16 up to 16, and
[S87](RESTORE.md) at \(m=18\), where the threshold is 34.

### Finite surplus comparison, 17 through 255 except 18

Name the selections so \(a\ge b\), preferring smaller \(N\) at
equality. Take the first, third and subsequent alternate X sites
in each cluster as a fixed set of centers. Let \(p\) be the number
of selected backbone adjacencies to these centers. S88 and S89 on
the **same selection** give
\[
\begin{aligned}
 p&\le L,\qquad u\le u_*=\min(p+2x,N+2y),\\
 4aV&\ge 2a(L+2b)-4b^2-2a-4p,\\
 2(a+b)V&\ge NL+2ab-(a+b)-2u+B(p),\\
 B(p)&=h(\lfloor p/2\rfloor)+h(\lceil p/2\rceil),
 \qquad h(v)=(v-x)_+(v-3)_+ .
\end{aligned}
\]
The center sets determining \(p\) need not be the centers of (1).

If the goal fails, \(V\le t=\lfloor(3m+2)/4\rfloor\). For each
inventory put
\[
 J=NL+2ab-(2t+1)(a+b),\qquad
 D_0=2a(L+2b)-4b^2-2a-4at.
\]
The [finite check](check_flag_counts.py) takes every double count
from zero to half the relevant site count, rounded down. For each
\(0\le p\le L\) with \(D_0\le4p,\ J+B(p)\le2u_*\), take every
unordered pair of flag counts in \([0,\min(a-b,b)]\) satisfying
\(2J+\sum_i f_i(f_i-3)_+\le4u_*\). In every case
\(D_0+R>4u_*+2x\), contradicting (1). There are 1,841,922
inventories, 2,576 surviving incidence counts and 316,282 flag
tests. The [replay](replay_flag_counts.py) loops by unit counts,
takes the largest surviving \(p\) since \(u_*\) is nondecreasing,
and checks ordered flags. It visits 1,830,605 inventories and
27,560 flag pairs.

### Continuous comparison

Divide all counts and scores by \(m\), reusing their names, and
write \(z=1/m\). We seek a score strictly above the following
normalized value \(R_0\).

| Case | Normalized selections | \(R_0\) |
|---|---|---|
| Ordinary, \(m\ge512\) | \(N=1+iz,\ L=1+jz,\ (i,j)=(0,0),(1,0),(0,1)\) | \(173(N+L+z)/500-21z/10\) |
| Surplus, \(256\le m<512\) | \(L=1,\ 1.23+11z\le N\le1.23+12z\) | \(3/4+z/2\) |
| Surplus, \(m\ge512\) | \(L=1,\ 27/22+11z\le N\le27/22+12z\) | \(3/4+z/2\) |

In the ordinary case choose \(a\ge b\). In surplus X is the majority
for this calculation. If \(a<b\) we only use the symmetric bound.
An integer score above \(3m/4+1/2\) is at least \(3(m+1)/4\).
Put
\[
 s=2b=L+k,\quad t=2R_0+z,\quad
 P=2NL-(4L+8N)z-ts,\quad D=t-s-4z .
\]
Use \(u\le L+2x\). Twice the right side of (2) without bonuses
minus twice its target, in normalized units, is at least \(P-2Da\).

Here are the elementary cases. Throughout, \(t\le1.384\) in the
ordinary case, and \(t=1.5+2z\) in surplus.
\[
 P-sD=(s-t+2z)^2+2NL-(4L+8N)z-(t-2z)^2>0 .
\]
Indeed in the ordinary case bound \(2NL\) below by 2 and
\(N,L\) above by \(513/512\). In surplus use \(2NL\ge54/22\),
\(N<1.277,\ L=1,\ z\le1/256\). Thus \(D\le0,\ a\ge b\) and
\(D\ge0,\ a\le b\) are done. For \(D<0,\ a<b\) only surplus
is relevant. Since \(2a\ge N,\ s\le2,\ N<t\),
\[
 P-2Da\ge P-DN=N(2-t+s-4z)-ts-4z
 \ge (2.5-6z)N-3-8z>0 .
\]
In the remaining \(D>0,\ a\ge b\) case, if \(x>b\), use \(2a<2N-s\).
Then
\[
 P-D(2N-s)=2N(L-t+s)-s^2-4z(L+s)>0 .
\]
This is concave in \(s\) on \([L,t-4z]\). At the upper end use
\(P-sD>0\), and at \(s=L\) use \(2N(2L-t)-L^2-8zL>0\) from
the same bounds.

It remains that \(D>0,\ a\ge b,\ x\le b\). Write
\(f=(f_1+f_2)/2,\ g=(f_1-f_2)/2\). Restoring the bonuses in
the doubled symmetric comparison gives at least
\[
 P-2Da+2f^2+2g^2-6fz .
\]
For \(h\ge0\) we have
\((r-g)_+(r+g)_+\ge2hr-h^2-g^2\). For \(r\ge |g|\) this follows
by squaring \(r-h\), and otherwise the right side is nonpositive.
Apply this to \(r=x-k-f\) with slope parameter \(h\) and to
\(r=k-f\) with parameter \(w\). Use \((h,w)=(0.075,0.047)\)
in the ordinary case and \((0.15,0)\) in surplus. For zero \(w\)
drop the entire second product. Including \(f_1f_2=f^2-g^2\)
makes the right side of (1) minus its target at least
\[
 2Ea-F-2(h+w)f+f^2-J'g^2 ,
\]
where
\[
 \begin{aligned}
 E&=L+s-t+5z-h>0,\\
 F&=s^2+(4L+10N)z-2h(N-k)+h^2-2wk+w^2,\\
 J'&=3\text{ in the ordinary case and }2\text{ in surplus}.
 \end{aligned}
\]
Multiply the symmetric comparison by \(E\) and the directed one
by \(D\). Their sum is bounded below by
\[
 T-2Bf+(2E+D)f^2+(2E-J'D)g^2,\qquad
 T=EP-DF,\quad B=3zE+(h+w)D .
\]
Since \(0\le g^2\le f^2\), it suffices to prove
\[
 A>0,\quad AT-B^2>0,\qquad A\in\{2E+D,\ 4E+(1-J')D\}.
\]
Indeed completing the square gives strict positivity at both
endpoints, so at least one score beats its target. In surplus
\(T\) has positive slope \((2L-8z)E-(10z-2h)D\) in \(N\).
Substitute the lower endpoint of \(N\).

### Reproducing the polynomial signs

All four expressions have degree at most four in each of \(k,z\).
Use the full rectangle \(0\le k\le1/2\) implied by \(D>0\) and
\(0\le z\le1/512\), extending to \(1/256\) for the first surplus
case. The checks include the limit \(z=0\).

1. [The Bernstein check](check_flag_counts.py) evaluates the
   expressions at five equally spaced nodes per axis. In each
   dimension interpolate in the degree-four Bernstein basis on
   the current interval. In local coordinates on \([0,1]\) the
   conversion sends power \(i\) to coefficients
   \(\binom{j}{i}/\binom4i\) for \(j\ge i\) and zero otherwise.
   All positive tensor coefficients imply positivity since the
   basis is nonnegative and sums to one. Otherwise bisect both
   axes. The five cases visit 29, 29, 21, 1 and 9 boxes.
2. [The independent replay](replay_flag_counts.py) starts from
   the two undoubled score differences at \(a=0,1\), eliminating
   \(a\) by a determinant. For \(g=0,f\) recover the quadratic
   from \(f=0,1,-1\) and check its leading coefficient and negative
   discriminant. Interpolate in central powers using nodes at
   zero, plus and minus one and two half-widths. Accept if the
   constant exceeds the sum of absolute values of the other
   coefficients. With bisection this visits 149, 261, 125, 53
   and 105 boxes.

Both use scaled integer evaluations, with rational arithmetic to
construct the Bernstein transform. This proves the two large
comparisons. For the stated multiplicative consequences use the
ordinary bound \(0.346 U-2.1\) with \(U\ge2m+1\), or the stronger
three-eighths guarantee whenever the solver already attained it.

## 6. Implementation and audit

[flag_pairs.py](flag_pairs.py) enumerates shifts, priorities and cuts
in both readings. For the finite surplus case it includes S89 with
fixed centers. It includes the S88 symmetric plans as well, in both
naming orders for surplus. Only the best guaranteed plans need to be
drawn. Each family takes quadratic time in the selected count plus
linear time in input length using the bounded-buffer schedulers.
The combined solver keeps all prior constructions and may stop upon
reaching three eighths of an upper bound.

[The audit](audit_flag_pairs.py) tests all 258,064 pairs of runs of
length one through seven with arbitrary types and flags, reserving
both the singletons and common flags. It reconstructs rows by cyclic
deletion and checks 5,884 selections, 21,242 alignments, 93,053
restorations, 4,251 insertions and 31,550 symmetric cuts. The direct
walk inspection checks 41,570 drawings and counts 104,068 contacts.
Eleven additional examples check the transitions between size ranges.
The combined solver passed the exact comparison for all 65,520 words
of lengths 4 through 15. The smallest ratio at positive optimum was
one half in that test. The finite input tests supplement the proof.
External review and formal verification are pending.

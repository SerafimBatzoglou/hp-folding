# A single sponsor per split and a bound on excluded centers

**S98.** Consider any finite linear HP word. A fold is an injective
unit-step walk in the ordinary four-neighbor square lattice with both
ends free. Score one per pair of H sites at grid distance one whose
indices are nonconsecutive. Write \(m\le M\) for the H counts by index
parity and \(V\) for the score returned by [solve.best](solve.py).
The capacity bound is \(U=2m+1+[M>m]\ge\mathrm{OPT}\), since
contacts use opposite parities and an internal H has capacity two
while a terminal H has capacity three. The one-site case is immediate.

**Theorem.** The polynomial algorithm achieves, on every word,
\[
\begin{split}
 V\ge\max\{&0.34750\,\mathrm{OPT}-2.495,\quad
             0.34740\,\mathrm{OPT}-2.245,\\
           &0.34725\,\mathrm{OPT}-1.95,\quad
             0.34700\,\mathrm{OPT}-1.694\}.
\end{split}
\]
The three-eighths question for all words remains open. We prove
**three eighths without subtraction** in the following additional
range. Each row is a separate sufficient condition.

| Minimum \(m\) | Sufficient \(M\) |
|---:|---:|
| 256 | \(\lceil1.221m\rceil+8\) |
| 512 | \(\lceil1.220m\rceil+8\) |
| 1,536 | \(\lceil1.219m\rceil+8\) |
| 2,048 | \(\lceil1.218m\rceil+10\) |

For general words we prove the following estimates in the
minority count, with **strict** inequalities.
\[
\begin{array}{rl}
 V>0.69400m-1 & (m\ge256),\\
 V>0.69450m-1 & (m\ge512),\\
 V>0.69480m-1.55 & (m\ge512),\\
 V>0.69500m-1.80 & (m\ge512).
\end{array}                                                        \tag{1}
\]
Consequently these ratios hold **without subtraction**.

| Minimum \(m\) | Fraction of optimum |
|---:|---:|
| 767 | 34.62% |
| 1,114 | 34.65% |
| 1,497 | 34.67% |
| 2,464 | 34.70% |
| 3,064 | 34.71% |
| 4,123 | 34.72% |
| 4,923 | 34.725% |
| 6,182 | 34.73% |
| 12,382 | 34.74% |
| 24,782 | 34.745% |
| 124,382 | 34.749% |

The construction builds on [S97](PAIRED_SLOTS.md). There are two
independent improvements. A second bit of memory lets one unsplit
double pay for repeated use of another. This lets us split half
the eligible doubles. When few are eligible, opposite readings of
the same backbone edges force a larger credit in the symmetric
drawings. Both improvements enter the numerical proof.

## 1. Splitting half the eligible doubles

Use the padded even circle of S97, adding four or five P's. Select
H sites of opposite parities X and Y, with counts \(N,L\), retaining
the entire original word for the drawing. A unit is a singleton
or a double at gap two. In each reading group maximal clusters of
each parity at spacing two into doubles with a singleton **first**
in odd clusters. Write \(a,b\) for the unit counts, \(x=N-a\),
\(y=L-b\) for double counts, \(k=2b-L\) for singleton Y's and
\(u\) for selected consecutive HH edges. These counts agree in
both readings.

In each directed row use the order of the last sites of the units.
An X unit ends at its center. Centers are at least four apart.
For \(d=\pm1\), let \(\gamma_d\) count X doubles whose center
has at least one selected Y neighbor. All other X doubles are
eligible. Let \(B_d\) count X centers, including singles, with
selected Y at \(p-d\) and none at \(p+d\), for center \(p\).
Write \(\gamma=\max_d\gamma_d,\ B=B_++B_-\).

Assume \(a>b>0\). Set
\[
                    t=\lfloor(x-\gamma)/2\rfloor,\qquad A=a+t.
\]
In each reading activate any \(2t\) eligible doubles. A split makes
two consecutive X tokens. Plain X tokens have rank zero. In each
balanced block the \(j\)-th X and \(j\)-th Y form slot \(j\) at
rank \(j\). Every prefix has at least as many X as Y. The two
tokens of each split occupy consecutive slots. We split \(t\)
active doubles and give each a distinct unsplit active double of
rank at most its second rank, called its sponsor.

This is the grouping proof of [S97 Section 1](PAIRED_SLOTS.md#1-rows-and-sponsors)
with group size two. For clarity, start at a surviving X after cyclic
cancellation and scan backwards. When a double under consideration
has zero or one pending Y, it is free with that key and a cut before
it. Otherwise tentatively split it and stop at the first earlier
active double or at the first X that would be plain, whichever
comes first. An active double at the stop forces the pair. It is
plain or earlier in the same block, so has the required rank.
Otherwise cut before the stopping X. This leaves a free double of
key two plus the intervening X count. Without the split the stopping
X takes rank one, leaving the same key for the unsplit double. In
both choices the count exits at zero. Pair the free doubles by
key, splitting the greater of each pair. There are an even number
of them. The original survivor guarantees termination. The cuts
have exactly the properties used in S97.

Try all \(A\) cyclic shifts of the opposite rows. Fix one priority
for ties. Ignore a doubly plain column. In all others the lower
rank supplies X and the higher rank Y, breaking ties by priority.
The X choices in each balanced block form a prefix, giving physical
order. An X unit with center \(p\) is shortened to \(p\) if
\(p-d\) is selected Y. No split or sponsor is shortened.

### Two bits of history

Retain the [S97 drawing and end rules](PAIRED_SLOTS.md#2-paying-for-two-uses-of-one-x).
The prices in half contacts before the new upgrade are as follows.

| Use | Y partners | Price |
|---|---|---:|
| One use, either X size | Single | 3, reduced to 2 at a center counted in \(B_d\) |
| One use, single X | Double | 4 |
| One use, double X | Double | 5 |
| Two uses of a split | Two singles, retain both | 4 |
| Two uses of a split | Mixed, retain only the double | 5 |
| Two uses of a split | Two doubles, retain both | 6 |

The two equal-size cases with two uses are called joined. On each
arm read inward. Let \(d_X,d_Y\) be the advances from the previous
last sites to the first sites of the arriving X and Y. A switch
interchanges the X and Y arms.

**Upgrade.** For a price-five match allow **six** if X is unsplit
or both copies supplied, under either condition below.

* The roles are unchanged and the previous retained Y ends in a
  double, including a join of two doubles.
* The roles switch and \(d_Y\ge5\).

Test this cyclically on retained matches, before dividing into
nested lists. A price-six double against double is also allowed at
an opening. Keep S97's rule for joined matches at the ends. Trim
the Y to its first unit at an opening with no loss, and at the
last match with a loss of one, giving the last rule precedence.
An opening trim preserves whether the previous Y for the next
match ends in a double. A last trim has no successor.

The first bit permits an incoming switch to an ordinary singleton
Y at distance three. It is set after a double X at an ordinary
match of price three or five. Clear it at joined matches and
upgrades. Indeed, by the S97 entry argument, a used Y singleton
three after an X center must immediately follow the last copy
in token order. That copy cannot have supplied. Thus only a
split supplying just its first copy can require the permission.
The upgrade explicitly excludes this case. The second bit records
a previous Y ending in a double. All other entry conditions are
unchanged. In particular Y advances at switches are at least
three, and the one-step discount on a pair of singles is covered
by \(B_d\).

**Drawing certificate.** With these bits, a nonempty nested list
of total price \(W\) realizes at least \(\lfloor W/2\rfloor-c_1\)
contacts, where \(c_1\) counts unit-length caps. Use the physical
moves and induction of [S97](PAIRED_SLOTS.md#drawing-lemma).
Records retain a horizontal free-ray mask or a vertical low arm,
at most one pending advance per arm at each feed boundary, and a
lower bound on twice the contacts less the prices fed. Use S93's
one- and two-contact openings. Append a feed, deduct its price,
and close under moves consuming nonempty prefixes of both arms.
A switch discards records with odd pending advances and skips
pending even advances into the entry gaps. Add twice each gain
and retain the best balances under the allowed weakening of ray
promises. Longer gaps of the same parity preserve the moves.

The only new feeds use X and Y internal gap two and price six,
with ordinary even entries \(2,4\) when the second bit permits,
or switch entries \(d_X=1,3,\ d_Y=5\). Their new bits are false
and true. The opening was already allowed by S97. The [forward
check](check_one_sponsor.py) uses physical arm order with balance
cutoffs \(-10\) and \(2+(v\bmod2)\) for balance \(v\). The
[replay](replay_one_sponsor.py) uses the independent S86 moves in
X coordinates through S93, discarding below \(-12\), clipping above
one and rechecking its final family. At common history bits a state
covering all records of a checked state can follow its continuations.
Every successor has balance at least \(-1\) in some record, proving
the floor bound for lists of arbitrary length. The caps and deletion
of the padding work exactly as in S97.

| Check | States with root | Transitions |
|---|---:|---:|
| Forward | 478 | 17,349 |
| Replay, final closure | 86 | 4,103 |

### Accounting for the sponsor

**Directed estimate.** In addition to S97 (2), the new drawings give
\[
\begin{aligned}
4AV\ge{}&2A(2L+k)-(L+k)^2+k^2\\
        &-Bk-5tk-(u-B)t-4A-8u .                              \tag{2}
\end{aligned}
\]

Provisionally charge \(2+|Y|\) per supplied slot. S97's count gives
\(2A(L+2b)-4b^2+k^2-Bk\) before consolidating double uses, including
the discounts. The \(Bk\) deduction covers all the discounted centers
because they cannot split. Each time both copies of a split supply,
the two Y partners, say \(f,h\), are consecutive in the cyclic Y
list. Indeed their slots are successive and every Y has a slot.
Consolidation costs two before possible upgrades.

Charge against the sponsor at the shift where it faces **the same**
second Y slot \(h\). The rank bound and the fixed priority force it to
supply X. These payments are disjoint, since the sponsors are distinct
and a fixed second slot meets the second copy only once. A double
partner on a sponsor earns at least one extra over the provisional
price, and two on an upgrade.

Fix a split in one row and work in forward coordinates on the
opposing row. We bound the unpaid costs over all shifts.

1. If \(h\) is single there can be at most two unpaid. This totals
   at most \(2k\).
2. If \(f\) is single and \(h\) double, the sponsor pays at least
   one. The mixed use itself also earns an upgrade unless the Y
   immediately preceding \(f\) in **physical Y order** is single.
   To see this, call that predecessor \(g\) and assume it is double.
   At a switch the incoming gap to \(h\) includes the advance to
   the unused \(f\) and at least two more steps. The advance to
   \(f\) was at least three by S97's entry argument applied before
   discarding it. With unchanged roles the preceding match ends
   in a double Y. Indeed, at the slot of \(g\), either X on that row
   supplied, giving a switch if no later match intervenes, or \(g\)
   supplied. In the latter case it is retained, as every offered
   double that supplies Y survives consolidation. Any intervening
   nonempty column on a plain slot of this row gives X there and
   hence forces a switch. Thus the mixed use earns six in either
   case with \(g\) double. The exceptions are ends of runs of at
   least two singletons followed by a double. Their preceding two
   singles are disjoint, so the remaining cost is at most \(k/2\).
3. If \(f,h\) are double, inspect the shift of the sponsor against
   \(h\). The slot of \(f\) is immediately before this comparison.
   If \(f\) supplies it ends the preceding retained Y in a double,
   also when it is the last partner of a join. Thus the sponsor
   earns six. Otherwise X on that row supplies in the slot of \(f\).
   Its center \(p\) strictly precedes the end \(j\) of \(f\) by the
   rank ordering. It remains the last X site of the preceding match
   even if that match used two slots. This is a switch. The first
   site of \(h\) is at least \(j+2\), so an advance less than five
   requires \(p=j-1\) and that first site equal to \(j+2\).
   The center is between the two sites of \(f\) and has **both**
   neighbors selected Y. Only one unit is unpaid in this case.
   Distinct \(h\)'s for a fixed split give distinct \(f\)'s and
   hence distinct such centers.

For the last case let \(D_2\) count X sites with both neighbors
selected Y. There are at most \(D_2\) exceptional partners for
each split. Since \(B\) counts a subset of X sites with exactly
one Y neighbor, \(2D_2\le u-B\). Over \(t\) splits on each side the
three deductions total at most \(5tk+(u-B)t\).

For completeness, split the cyclic correspondence at the two fixed
points of its decreasing interpolation on first sites as in S97.
There are at most two nested lists per shift. Trim the ends as above.
Only the last match may overlap, since all earlier extensions end
before the next representative. At an overlap, drop the last match.
Its price is at most four with one double and at most six with two.
The respective two and three selected backbone edges pay two each.
Any surviving cap of length one also costs two on its own edge.
A fixed edge has fixed physical units in each supplying direction
and can pay at most twice there, once per X token. Thus \(8u\)
covers drops and caps. Trimming and rounding each cost at most
\(2A\). Comparing each list with \(V\) proves (2).

## 2. The cost of excluding centers

Use the symmetric drawings of [S94](INNER_TURN.md) on the same
selection. In each reading orient coordinates along X and read Y
backwards. Mark each selected edge from Y at \(p-1\) to X at \(p\).
Write \(q\) for its count, \(G\) for S94's extra credit in this
reading, and \(V_*=\max(2,V)\) for the single-overlap convention.
We use the individual inequalities
\[
 2(a+b)V_*\ge NL+2ab-(a+b)-2u+G,\qquad
 G\ge\max(0,7q^2/16-2q).                                     \tag{3}
\]
Here \(q_++q_-=u\). Define \(J=G+4q\) in each direction and
\[
 D=\max(J_+,J_-),\qquad R=\sqrt{D/0.69}.
\]

**Incidence theorem.** For the directed rows on this selection,
\[
 \gamma\le R,\qquad B\le 2\sqrt{4D/7},\qquad B+\gamma\le2.17R . \tag{4}
\]

### Counting marked long entries

Work in one symmetric product of X and Y units. A first site is
called long if the preceding site of its own parity is at least
four steps away in that reading. Let \(\lambda\) count Y units
with a marked long first site. Equivalently they are the marks
at \(p-1\) with no selected Y at \(p+1\). Thus \(B_d\le\lambda\).
Write \(n,d\) here for the counts of single and double units
among these \(\lambda=n+d\) units. Let \(F\) be the number of
fully marked X doubles, and \(r=q-F\) the number of marked X units.

We use the [S91 bonus table](MATCHED_EDGES.md#drawing-lemma),
including its weakening of a full mark to a single mark. In the
product count only marked Y units and at most \(q\) X units.
Include all marked X units and fill with unmarked doubles up to
at least \(\xi=\min(x,q)\) units if necessary. This is possible
since there are \(x\) doubles. Every bonus below is at most two.
The S91 opening count loses at most twice the sum of the two
subset sizes, hence at most \(4q\). S94 pays the usual bonus at
every nonopening overlap. Thus \(J\) covers the gross product
credits used here.

The \(\lambda\) marks have distinct X units. If both sites of one
X double were so marked the Y of the first mark would have another
Y two steps ahead. A long marked Y singleton against any marked X
earns two. A long marked Y double earns at least one against every
chosen X and two against every fully marked X. Moreover it earns
two against every one of the \(d\) X units corresponding to long
marked Y doubles. Indeed the only marked X type earning less than
two against such a Y double is type 6, a long double with only
its second site marked. For that mark at X site \(p\), there is
no Y at \(p-3\), and by the long Y condition none at \(p+1\).
So its Y partner at \(p-1\) must be a singleton, excluding type 6
from the \(d\) units.

Two bounds follow. On the product of just the \(\lambda\) units
and their corresponding X units we lose at most \(nd\) from
two per pair. Thus
\[
                      J\ge2\lambda^2-nd\ge7\lambda^2/4.        \tag{5}
\]
For a second bound, the other marked Y units pay at least one
per mark against every fully marked X, by S91. There are at least
\(q-n-2d\) such marks. Consequently
\[
\begin{aligned}
 J&\ge 2rn+d(\xi+\max(F,d))+F(q-n-2d)\\
  &=Fq+n(2q-3F)+d(\xi-2F+\max(F,d)).                          \tag{6}
\end{aligned}
\]
Both coefficients are nonnegative, since \(2F\le q,\ F\le x\).
We may decrease the two counts \(n,d\) in the last line, even
fractionally.

### A numerical form of (6)

Suppose \(x,q\ge g>0\) and \(\lambda\ge t g\), with \(0\le t\le1\).
Then
\[
 \frac{J}{g^2}\ \ge\
 f(t)=\min\left\{
 \begin{cases}
 t+t^2 & t\le1/2,\\
 2t-1/4 & t\ge1/2,
 \end{cases}
 \quad 2t-9t^2/8,\quad (1+t)/2\right\}.                        \tag{7}
\]
Divide linear counts by \(g\), use \(\xi\ge1\), and reduce
\(n+d\) to \(t\) before replacing \(\xi\). The expression is
piecewise affine in \(F\in[0,q/2]\) with a possible break at \(d\).

* At \(F=0\) it is at least \(2t-d+d^2\) by \(q\ge1\). Minimize
  on \(0\le d\le t\) to get the first term.
* At \(F=d\) it is \(2tq+d(1-q-3t)+2d^2\) after the replacement.
  Its minimum over \(q\ge1\) is at one, and minimizing the remaining
  quadratic gives the second term.
* At \(F=q/2\) it is at least
  \(q^2/2+tq/2+d(1-q)\), nondecreasing for \(q\ge1\) since
  \(d\le t\le1\). This gives the third term.

### Combining the readings

Take the reading attaining \(\gamma\) as forward. Use primes for
reverse. Every excluded forward X double ending at \(p\) gives a
reverse mark from Y at \(p-1\) to X at \(p-2\) if possible, and
otherwise from \(p+1\) to \(p\). These marks are distinct. If the
chosen Y does not start its cluster in the reverse product's Y
order, both \(p-3,p-1\) are Y and the forward X double is fully
marked. Conversely, for each fully marked forward X double, either
\(p+1\) is absent and the Y at \(p-1\) has a forward long mark,
or both X sites have reverse marks. Hence
\[
 q'\ge\gamma,\qquad F+\lambda'\ge\gamma,\qquad
 q'+\lambda\ge\gamma+F .                                     \tag{8}
\]

If \(\gamma>0\) and \(D\le0.69\gamma^2\), apply (7) in reverse
with \(g=\gamma,\ t=0.47\). Since \(f(0.47)>0.69\),
\(\lambda'<0.47\gamma\), so \(F>0.53\gamma\).
By (3), \(q'<1.256\gamma\), whence \(\lambda>0.274\gamma\).
In the forward product \(q\ge2F\), so \(\xi\ge\gamma\).
Set \(s=F/\gamma\). If \(s\ge1\), the term \(Fq\) already
contradicts the bound. Otherwise (6) gives
\[
 J/\gamma^2\ge2s^2+0.274(1-s)\ge
             2(0.53)^2+0.274(0.47)=0.69058 .
\]
This is impossible, proving \(\gamma\le R\). The second bound
in (4) follows by adding (5)'s upper bounds for the two counts.

For the joint estimate each \(\lambda\le\sqrt{4D/7}\le0.628R\).
If \(\gamma\le0.91R\), the result follows by addition. Otherwise
take \(i=91,\ldots,99\) such that \(iR/100\le\gamma\le(i+1)R/100\).
Put \(t=154.2/(i+1)-1\). The nine rational comparisons
\(f(t)(i/100)^2>0.69\) hold, with the smallest left side greater
than 0.6939. They are included in the [integer check](check_one_counts.py).
Thus by (7) in reverse, \(\lambda'<t\gamma\). Adding gives
\(B+\gamma\le0.628R+(1+t)\gamma\le2.17R\).
The zero case follows from (5) and the first bound. This proves (4).

## 3. Combining the scores

We give the reduction in full for the new tests. The auxiliary
surplus test and small-size comparisons come from
[S97 Section 4](PAIRED_SLOTS.md#4-numerical-consequences-for-all-sizes).
When used, the [three-arm shortcut](THREE_ARMS.md) earns at least
\(2m-1\), sufficient at these sizes. Other early exits before the
last candidate earn three eighths against a capacity bound of at
least \(2m\), sufficient for (1) and for the ratio in surplus.
Assume the last candidate is evaluated.

Normalize linear counts and scores by \(m\), product credits by
\(m^2\), and put \(z=1/m\le Z\). We retain the same letters.
The factor \(z\) now multiplies each linear deduction in a product
inequality. In each comparison below, an assumed upper score gives
a symmetric allowance \(C(w)\) such that
\[
\begin{aligned}
 0&\le C(2u),\qquad 7u^2/64\le C(3u),\\
 7q_d^2/16&\le C(2u+2q_d),\qquad J_d\le C(2u+4q_d).
\end{aligned}                                                     \tag{9}
\]
These follow from (3) in each reading and its average, using
\(q_++q_-=u\). In particular we may use \(C(2u+4q_{\max})\)
as an upper bound on \(D\), for any common upper bound on the
two \(q_d\)'s. We also use the [S97 bound](PAIRED_SLOTS.md)
\[
       B_d\min(2B_d,x)\text{ summed over }d\ \le 2C(4.5u).      \tag{10}
\]
The notation \(w_+\) denotes \(\max(w,0)\).

### Ordinary selection

Except in the stated surplus ranges take the first \(m\) minority
and \(m+[M>m]\) majority H's and give the name X to the side with
at least as many units. In normalized counts \(N,L\) are each
\(1\) or \(1+z\), with at least one equal to one. For \(a=b\)
[S95 Section 4](SPLIT_CENTERS.md) gives the unnormalized lower
score \(\sqrt{(m^2-11)/2}-1/2\), sufficient for (1). For \(a>b\)
suppose \(V_*\le T-cz\) for one row of this table.

| \(T\) | \(c\) | \(Z\) |
|---:|---:|---:|
| 0.69400 | 1 | 1/256 |
| 0.69450 | 1 | 1/512 |
| 0.69480 | 1.55 | 1/512 |
| 0.69500 | 1.80 | 1/512 |

Use the S97 allowance
\[
\begin{aligned}
 a_0&=1-x,\quad b_0=(1+k)/2,\quad H=4-4T,\\
 P&=2T(a_0+b_0)-1-2a_0b_0,\\
 C(w)&=P+Z\big(w-(2c-1)(a_0+b_0)\big)_+ .
\end{aligned}
\]
Indeed the symmetric allowance \(2T(a+b)-NL-2ab\) at fixed
\(x,k\) increases on reducing \(N,L\) to one by its derivatives
\(2T-L-2b,\ T-N-a\), and \(a+b\ge a_0+b_0\).

Write \(E=a_0 H-1-2xk,\ P_0=8u+(4-4c)a_0\).
We need both directed comparisons below whenever their indicated
conditions hold.
\[
\begin{aligned}
 E-Bk+(x-\gamma)(H-2k)/3
 &\le Z\big(P_0+2(H-2k)/3\big)_+
 &&(H\ge2k),\\
 E-Bk+(x-\gamma)(H-3k-u+B)/2
 &\le Z\big(P_0+(H-3k)/2\big)_+
 &&(H\ge3k+u).
\end{aligned}                                                     \tag{11}
\]
The first is S97 (7), also valid at zero coefficient. For the
second substitute the proposed score into (2). Reduce \(L\)
first using \(4A-2(L+k)\ge0\), then reduce \(N\), using
\((4-4c)A\le(4-4c)a_0\). The resulting coefficient of \(t\)
is \(H-3k-u+B\). Use \(2t\ge x-\gamma-z\), bounding the
rounding penalty by \(z(H-3k)/2\) since \(B\le u\).

### Surplus selection

Each row uses the first \(\lceil N_0 m\rceil+o\) majority H's as X
and all minority H's as Y. Thus \(N_0+oz\le N\le N_0+(o+1)z\),
\(L=1\). Assume \(V_*\le3/4+z/2\).

| \(N_0\) | \(o\) | \(Z\) |
|---:|---:|---:|
| 1.221 | 8 | 1/256 |
| 1.220 | 8 | 1/512 |
| 1.219 | 8 | 1/1,536 |
| 1.218 | 10 | 1/2,048 |

If \(a\le b\), the symmetric drawings are available in either naming
order. For \(a\ge3/4\) minimize \(N+2ab-1.5(a+b)\) first at
\(b=a\), obtaining at least \(N-1.125\). For \(a<3/4\) minimize
at \(b=1\), giving at least \(1.25N-1.5\). Both exceed
\(8z\ge z(2(a+b)+2u)\) since \(N\ge1.218+8z,\ a\le b\le1\)
and \(u\le2\). This contradicts (3).

For \(a>b\) put
\[
\begin{aligned}
 a_0&=N_0-x,\quad a^+=N_0+(o+1)Z-x,\quad b=(1+k)/2,\\
 P&=1.5(a_0+b)-N_0-2a_0 b,\\
 C(w)&=P+Z\big(2(a^++b)+w-o(0.5+k)\big)_+ .
\end{aligned}
\]
The symmetric allowance drops by \((N-N_0)(0.5+k)\) when
increasing \(N_0\) to \(N\). This proves (9)–(10).

Use (11) with \(H=1,\ E=(a_0-1)(1+2k)\), replacing \(P_0\)
in the right sides by
\[
               6(a^++x/j)+8u-o(1+2k)
\]
with \(j=3\) on the first line and \(j=2\) on the second.
Indeed the constant term on the left before reducing \(N\) is
\((a-1)(1+2k)\). Use \(a\ge a_0+oz\) and \(A\le a^++x/j\)
in the correction. The split coefficients and rounding losses
are unchanged at \(T=3/4\).

We keep S97's unsplit flag test. Let \(f\) be the larger of the
two flag counts of [S93](PRIOR_DOUBLE.md), and let \(F_0\) be an
upper bound for it. Their sum is at most \(B\) since a flag has
a plain center one step after a Y with no Y one step ahead.
By S93 (1), (3), as in S97 (9)–(10),
\[
\begin{aligned}
 \min(2f^2,xf+7f^2/16)&\le 2C(2u+5.5f),\\
 E-k^2+p\min(2s,(1-k)/4)&\le
     Z\big(4a^++4u+2x-o(1+2k)\big)_+,\\
 p&=(x-k-F_0)_+,\qquad s=(x-k-\min(F_0,B/2))_+ .
\end{aligned}                                                    \tag{12}
\]
The factors \(p,s\) bound the S93 counts from below using the
two flag bounds. The smaller flag is at most \(B/2\).

### Excluding all boxes with integers

The [first computation](check_one_counts.py) and
[separate replay](replay_one_counts.py) use different scales,
quadratic inversions and subdivisions. These are finite checks
of inequalities over entire rectangles, including real-valued
normalized counts.

1. Start with \(x\in[0,1]\), \(k\in[0,2]\) in ordinary selection
   and \(k\in[0,1]\) in surplus. Use \(2x\le N,\ k\le L,\ a\ge b\)
   with outer endpoints for \(N,L\). Take the largest corner
   value of the separately affine \(P\), bounding each term of
   the positive part in the allowance from above.
2. Bound \(u\) initially by \(2+Z\) in ordinary selection and
   two in surplus. The first check tightens this five times by
   (9), then starts \(q_{\max}\) at this bound, tightening four
   times by the separate \(q_d\) test. The replay instead writes
   twice the allowance as at most \(\max(R_0,Q_0+2wZ)\). It
   solves each branch of the two quadratic inequalities in
   \(u,q_d\), taking the larger upper root for each variable.
   A negative discriminant gives no feasible value on that branch.
   Square roots round outwards.
3. Use these upper estimates in \(D\) and hence \(R\) and (4).
   For \(l\) the lower endpoint of \(x\) and \(G_0=2C(4.5u)\),
   use \(B\le\sqrt{G_0}\) also when \(2G_0<l^2\). In that case
   both \(B_d<l/2\) by (10), and \(2\sum B_d^2\ge B^2\).
   Always use \(B\le u\).
4. In (11) take \(\Gamma=\min(l,R)\) with \(R\) at its upper
   estimate. Replace \(x-\gamma\) by \((l-R)_+\).
   When \(H\ge5k\) in the first test, one may also use
   \(B\le 2.17R-\Gamma\) **in this substitution**. To see why,
   first reduce \(x\) to \(l\) in the split difference, using
   \((l-\gamma)_+\). If \(\gamma\ge\Gamma\) the stated bound
   on \(B\) holds directly. Otherwise replacing \(\gamma\) by
   \(\Gamma\) loses at least \(k(\Gamma-\gamma)\) on this term,
   covering the change in \(-Bk\) if the bound on \(B\) is
   tightened. On the second line the same argument works when
   \(H\ge5k+u\), since the coefficient of the split difference
   is then at least \(k\), and reducing \(B\) increases the
   expression by at most \(k\) per unit. After substituting the
   difference, take the smaller value at zero and the upper bound
   for \(B\) on the second line. This accounts for both signs of
   its coefficient. Use the upper \(k,u\) in the left-side
   deductions and the lower \(k\) in the rounding terms. Use
   the lower \(E\), checking both \(k\) endpoints in surplus.
   Apply each test only if its condition holds throughout.
5. In (12) start at \(F_0=B_{\max}\). The first check tightens
   it five times by solving the two quadratic inequalities with
   \(x=l\) and the previous bound on the right. The replay uses
   both polynomials and both branches of the positive part, taking
   the greatest upper root. Insert the lower endpoints of \(p,s\)
   into the second line.
6. Discard a box only by a contradiction on its whole extent.
   The first program quarters remaining boxes. The replay bisects
   a longer axis. Both check termination with sufficient precision.

| Selection | Minimum \(m\) | First check | Replay |
|---|---:|---:|---:|
| Ordinary, 0.69400 | 256 | 7,333 | 8,191 |
| Ordinary, 0.69450 | 512 | 4,089 | 4,863 |
| Ordinary, 0.69480 | 512 | 5,433 | 5,749 |
| Ordinary, 0.69500 | 512 | 252,257 | 280,389 |
| Surplus, 1.221 | 256 | 5,229 | 4,633 |
| Surplus, 1.220 | 512 | 2,761 | 2,507 |
| Surplus, 1.219 | 1,536 | 2,801 | 2,551 |
| Surplus, 1.218 | 2,048 | 22,617 | 19,931 |

### Returning to integer scores

Both computations close every box. All proposed upper scores exceed
two in the original units, so the use of \(V_*\) is harmless.
In surplus an integer strictly above \(3m/4+1/2\) is at least
\(3(m+1)/4\), sufficient for three eighths against \(U\), and also
for (1). At and above 256 the new surplus conditions include the
previous \(M\ge\lceil1.227m\rceil+7\) range, since
\(0.006m>1\). The previous selection is retained below 256.

For \(m\ge512\), use \(U\le2m+2\) in (1). For \(256\le m<512\),
the first line of (1) gives a loss at coefficient \(r\) of at most
\(1+2r+(2r-0.694)511\). At \(r=0.34725\) this equals \(1.95\).
At \(r=0.347,0.3474,0.3475\) it is at most the corresponding
claimed loss. Below 256, [S94](INNER_TURN.md) gives loss at most
\(1.081+(r-0.34622)512\), also sufficient in all four cases.

For the no-subtraction table use the largest applicable
\(\lfloor Tm-c\rfloor+1\) from (1), comparing with \(2r(m+1)\)
until some applicable \(T>2r\) satisfies \(m\ge(c+2r)/(T-2r)\).
Afterwards the unrounded bound suffices. The first program performs
these integer comparisons. \(\square\)

## 4. Solver and checks

[paired_slots.py](paired_slots.py) keeps the S97 construction and
adds the option to use groups of two and the upgrade rule. It
uses [three_sponsors.py](three_sponsors.py) with group size two,
testing both tie priorities at every shift. [matched_edges.py](matched_edges.py)
uses the best applicable directed and symmetric plans. For each
word meeting several surplus conditions it uses the last such row.
The physical scheduler, caps, and reversal to recover the original
order are unchanged. As in S97 the pending lists have bounded length,
with at most four sites on the shorter side just after a feed in
the scheduler. The upgrades add only a linear scan per shift.
The algorithm is deterministic and polynomial.

* [audit_one_sponsor.py](audit_one_sponsor.py) reconstructs the
  group ranks, entries, bit conditions, cuts, charges and cap
  costs. It tests symbolic rows through length eleven, binary
  selections through length twelve and seeded longer cases. The
  run covered 213,690 splits, 62,834 alignments, 119,878 nested
  lists, 81,784 upgrades with unchanged roles and 23,123 upgrades
  at switches. It checked 5,119 actual walks and recounted 164,067
  contacts. The seeded comparison found 299 strict improvements
  over S97's directed score. The comparison concerns those two
  directed constructions only.
* [audit_one_credits.py](audit_one_credits.py) reconstructs the
  incidence counts and tests (4)–(8)'s underlying bounds using
  products with all opening bonuses removed. For each duplicate
  it locates the actual shift supplying the sponsor, tests
  uniqueness, and checks the reason for any unpaid cost. The
  inputs include all binary masks of lengths 3–14 in both naming
  orders and 1,300 seeded longer masks. It checked 130,148
  products and 54,009 duplicates, including 3,470 losses with a
  preceding singleton and 564 with a center having two neighbors.
  It also reconstructs full candidate walks at the new surplus
  boundaries. At the four threshold pairs in increasing order
  the independently recounted scores were 306, 547, 1,784 and
  2,373.
* The combined solver passed the exact optimum comparison for
  all 65,520 words of lengths 4 through 15. Its minimum observed
  ratio for positive optimum was one half. This is a finite test
  only. Formal verification and external review remain pending.

Run with assertions enabled from SquareFold. See the [master
handoff](STATUS.md#reproduction) for generation of the exact tables.

```sh
python3 check_one_sponsor.py
python3 replay_one_sponsor.py
python3 check_one_counts.py
python3 replay_one_counts.py
python3 audit_one_sponsor.py
python3 audit_one_credits.py
python3 check_small.py 15
```

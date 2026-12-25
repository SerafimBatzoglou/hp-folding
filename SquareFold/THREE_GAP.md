# An extra contact from the third step of a gap

**S112 theorem.** Let \(m\) be the smaller H count by index parity
in a finite linear HP word. The ordinary square lattice has four
neighbors per site. The score counts adjacent nonconsecutive H pairs
along an injective unit-step walk with free ends.

Call an H isolated if neither immediate neighbor along the word is H.
Read just the H's circularly with their original index parities. A run
is a maximal block of one parity in this list, and is eligible when
it contains an isolated H. Let \(R\) be the smaller of the two counts
of eligible runs. Count occurrences of **HPPH with both H's isolated**
in the linear word. Separate these occurrences by the index parity of
their first H and let \(S\) be the larger count. Overlaps are allowed.
Put \(c=2\) if the word has no HH, and \(c=4\) otherwise.

The deterministic polynomial algorithm [solve.best](solve.py) gives
**at least \(3\,\mathrm{OPT}/8\)**, without subtraction, if
\[
       R\ge c,\qquad 16(R-c)^2+m(S-c)\ \ge\ m^2.                \tag{1}
\]
In particular it suffices that
\[
              S\ge \frac{\sqrt{65}-1}{32}\,m+c .
\]
The coefficient is approximately 0.22070. Indeed each counted HPPH
joins two consecutive eligible runs and within a fixed direction
no run is used twice, so \(R\ge S\). At \(R=S\) the positive root of
\(16t^2+t=1\) gives the stated coefficient.

For example, with \(m=192\), no HH and \(R=46\), just \(S=33\)
suffices. The earlier [S105](INSERTS.md) sufficient threshold using
only \(R\) is 48. Keep S105 and the other earlier guarantees too.
The all-word three-eighths problem remains open.

## 1. Three paths

Use the two inward arms and the base and reversed matches of
[S105 Section 1](INSERTS.md#1-a-rule-for-repeated-changes-of-orientation).
In the forward arm a base unit belongs to parity X and in the backward
arm to Y. A base unit is one H or a double of two H's at distance two.
The base price in half contacts is \(2+|g||t|\) for units \(g,t\).
The first reversed pair in a block earns four and its successors two
each. Retain the single-pair exception of S105.

We may **add one half contact** at any or all base matches satisfying
these requirements.

1. It immediately follows a base match. It has a single X against a
   Y double. From the preceding units' last sites the advances to
   the first sites are even, at least four on X and at least six on Y.
   The third step of that Y advance lands on an H.
2. If there is another match it is a base match whose X entry is
   at least four. The match may also be last.

The resulting rule gives the floor of half the total price less
the unit cap costs as in S105. We first specify the new physical
moves, then give the induction that permits the extra charge.
The charge can be justified by different moves in different plans.

Place the X arm on the left. The following moves use an even X
advance \(d\ge4\), an even advance \(e\ge6\) on Y with an H at
step three, then two further steps to a second Y. Call these H's
\(h,y_1,y_2\) on the Y arm and \(x\) at the new X end. Fill each
segment between successive waypoints by unit steps. Coincident
consecutive waypoints need no step. All three moves earn **three
contacts**. See [three_gap.routes](three_gap.py).

* **Horizontal to horizontal.** Start at \((0,0),(1,0)\), with
  higher rows empty. Put \(a=(d-2)/2,\ b=e/2\).
  \[
  \begin{aligned}
  X:\ & (0,0),(0,1),(1-a,1),(1-a,2),(0,2),(0,3),(1,3),\\
  Y:\ & (1,0),(1,2),(2,2),(2,1),(b,1),(b,2),(3,2),(3,3),(2,3).
  \end{aligned}
  \]
  The lengths are \(d,e+2\). The site \(h=(2,2)\) touches both
  \(y_1=(3,2)\) and \(y_2=(2,3)\), and \(x=(1,3)\) touches \(y_2\).
  Both exterior rays may be spent.
* **Horizontal to vertical.** From the same start put
  \(a=(d-4)/2,\ b=(e-2)/2\).
  \[
  \begin{aligned}
  X:\ & (0,0),(0,1),(-a,1),(-a,2),(0,2),(0,4),\\
  Y:\ & (1,0),(1,3),(b,3),(b,4),(1,4),(1,5),(0,5).
  \end{aligned}
  \]
  Here \(h=(1,3)\) touches \(y_1=(1,4)\). Both \(y_1,y_2\)
  touch \(x=(0,4)\).
* **Vertical to vertical.** Start at \((0,0),(0,1)\) with the
  negative rays on both rows and all rows above empty. Put
  \(a=d/2,\ b=(e-4)/2\).
  \[
  \begin{aligned}
  X:\ & (0,0),(-a,0),(-a,1),(-2,1),(-2,2),\\
  Y:\ & (0,1),(-1,1),(-1,2),(b,2),(b,3),(-2,3).
  \end{aligned}
  \]
  Here \(h=(0,2)\) touches the starting Y and \(y_1=(0,3)\).
  The site \(x=(-2,2)\) touches \(y_2=(-2,3)\).

For both vertical outputs the higher rows and both negative rays
are empty. In the two horizontal starts the arms use separate
columns below their last common row, except at the first path's
last horizontal segment. There the X arm ends at column one and
Y stays at or beyond two. At the vertical start the new X path
stays at or left of column minus two after going left, and Y can
only enter that column at the final height. These observations also
verify disjointness at the minimum parameters. The detours increase
lengths by even amounts. Every new same-arm contact spans at least
three steps and uses an interior site from a newly drawn interval.
The cross-arm contacts can be covalent only at a cap as in S105.

## 2. Verification for arbitrary lists

Use the S83 closure with at most two pending advances per arm after
each feed. Its labels 2 and 4 mean a literal two and any even length
at least four. At a switch the first advances become odd with the
S83 lower bounds. Introduce a marked 6 on Y, meaning any even gap
at least six whose third site is H. It enters only with a base
singleton X, Y advances \((6,2)\), and price five. Use a bit to
require the continuation in condition 2. The preceding base need
not have any special form.

Ordinary moves may treat a marked advance as an even lower bound
of six. For a new move require the **first pending** Y advance to
be marked. Consume one or more pending Y advances up to \(y_1\)
and then a literal two. On X consume any nonempty prefix with even
total at least four. Thus the third site remains in the correct
place even when several advances are combined. Unused pending
advances at switches or the closing cap can be skipped, as in S83.
The opening has the S105 choices and cannot itself be marked.

[The forward check](check_three_gap.py) uses the ordinary S83
moves and the new solver labels. It deducts the price, closes under
moves in decreasing order of the shorter remaining list, then drops
records below balance \(-16\) and caps above at \(2+(v\bmod 2)\)
for balance \(v\). The [replay](replay_three_gap.py) uses the
independent even and odd moves, a negative label for the mark, and
recursive closure with explicit ray weakenings. It discards below
\(-12\), caps above at 1, and checks closure again on the final
family. Each truncation only weakens witnesses. The S83 covering
test applies with equal orientation and equal obligations on the
next X. A record with at least the same balance, the same pending
lists and stronger ray promises can make all the same continuations.

| Check | States including root | Transitions | Marked feeds |
|---|---:|---:|---:|
| Forward | 472 | 4,452 | 337 |
| Replay, final family | 300 | 2,780 | 189 |

Every nonempty prefix admits balance at least \(-1\), with \(-2\)
allowed for a lone opening reversal as in S105. This is precisely the
desired floor, retaining the S105 convention for that lone pair.
The [solver](three_gap.py) takes the original cuts of both parities
on the word and its reversal. It adds all permitted charges and uses
[swing.schedule](swing.py) with the new paths to realize a best list.
Using an actual H on a third step is allowed even without isolation.
The counting proof below only needs isolated ones. The number of
cuts is linear, scanning each list is linear, and the scheduling
and drawing take polynomial time. The new candidate retains at
least the S105 guarantees.

## 3. Counting simultaneous marks

It suffices here to consider \(m\ge64\). As in S105, add four or
five P's at the end to obtain an even cycle. Let \(N,L\) be the H
counts on X,Y. Group X forward and Y backward with a singleton
**first** in each odd cluster of sites at spacing two. Write
\(x,y\) for the double counts and \(a=N-x,\ b=L-y\) for the unit
counts. Name the parities so \(a\ge b\). Reversing a reading does
not affect the number of units. If necessary reverse the linear word,
tracking the two colors, so that the \(S\) chosen transitions go from
X to Y. There are \(k=2b-L\) Y singleton units.

Let \(p,q\) count the eligible runs of X,Y, with \(e_i,f_j\)
isolated sites respectively in those runs. Set
\[
 Z=\sum_{i,j}\min(e_i,f_j),\qquad u=\#\{\text{backbone HH edges}\},
 \qquad j_0=1+[u>0].
\]
Use \(t_+=\max(0,t)\). Let \(V\) be the largest certified integer
score over the cuts, and put \(V_*=\max(2,V)\). We claim
\[
\begin{aligned}
 (2V_*+1)(a+b)\ \ge\ &NL+2ab-2u+2pq+2Z\\
 &+(S-k)_+(N-3x-2q)_+-j_0(a+b).                         \tag{2}
\end{aligned}
\]

The first line on the right is [the S105 product](INSERTS.md#2-an-extra-product-of-runs).
Before deleting overlaps, its \(a+b\) cuts use each X,Y pair
of base units exactly once. Call the isolated Y sites assigned to
an X unit its outgoing list. Exactly \(q\) of these lists are
nonempty. An insertion between consecutive base matches requires a
nonempty outgoing list on each arm.

* Choose an X unit \(g\) whose successor \(g'\) is a singleton.
  There are \(N-2x\) choices. Its entry is long, since a singleton
  starts its cluster. Exclude those for which the entry after \(g'\)
  has length two. There are at most \(x\) such choices since the
  next unit in that case is a double. Require both \(g\) and \(g'\)
  to have empty outgoing lists, excluding at most \(2q\) more.
* For each chosen transition \(h\) to \(h+3\) let \(t\) be the Y
  unit containing \(h+3\). This is its **last** site in the backward
  reading, since \(h+1\) is P. Thus these \(t\)'s are distinct.
  Backwards from \(h+3\) the next Y site is at least six steps away,
  since \(h+1,h-1\) are P, with padding if necessary. The third
  step visits H at \(h\). Exclude the at most \(k\) units \(t\)
  whose successor \(t'\) is a singleton.

For each resulting product pair \((g,t)\) we may mark the next
pair \((g',t')\) if it exists and is retained. No insertion can
intervene or follow it immediately, since the two X lists are
empty. The opening insertions of S105 precede every base pair.
The required long X continuation holds when there is a continuation.
Different product pairs give different marked occurrences, including
when consecutive marks are used. In each cut we can lose the last
base pair as a source and, if that pair is deleted for overlap, its
predecessor too. An overlap requires an HH edge. This accounts for
the deduction \(j_0(a+b)\). Cap costs and the lone reversed pair
are covered as in S105, proving (2).

## 4. Converting the product into a ratio

Put \(r=R,\ s=S,\ \tau=(\sqrt{65}-1)/32\). From (1) and \(s\le r\)
we get \(r\ge\tau m+c\). Whenever \(r\ge m/4+c-2\), S105 already
gives three eighths. This includes all \(m\le64\) satisfying (1),
since \(64(1/4-\tau)<2\). Hence suppose
\[
 m\ge64,\qquad \tau m+c\le r<m/4+c-2,\qquad
 \rho=r/m,\quad \sigma=s/m .
\]
We have \(s>c\) by (1) and \(0<\sigma\le\rho\le2/7\). In particular,
expanding (1) gives
\[
 4r^2+ms/4-m^2/4
 \ \ge\ 8c(r-c)+4c^2+mc/4
 \ \ge\ (8\tau+1/4)cm+4c^2>2cm .                          \tag{3}
\]

The degree bound is \(\mathrm{OPT}\le 2m+2\). If the algorithm
falls short of three eighths, the insertion candidate was tried
and \(V_*<\lceil3(2m+2)/8\rceil\). Thus \(2V_*+1\le1.5m+2\),
by the four residues of \(m\) modulo four. Put
\[
 D=NL+2ab-1.5m(a+b).
\]
By (2) failure requires
\[
 D+2pq+2Z+(s-k)_+(N-3x-2q)_+
                  \le (2+j_0)(a+b)+2u .                     \tag{4}
\]

**Simplifying the run terms.** Write \(I=[u=0]\). Always
\(Z\ge pq\). When \(I=1\) we have \(p=q=r\) and
\(Z\ge r^2+m-r\) by subtracting one site from every run as in
[S105 Section 3](INSERTS.md#3-from-the-product-to-three-eighths).
Consequently the left side of (4) is at least
\[
 D+4r^2+(s-k)_+(N-3x-2r)_++2I(m-r).
\]
Indeed reducing \(q\) to \(r\) in the positive part can increase
that term by at most \(2s(q-r)\), covered by
\(4pq-4r^2\ge4r(q-r)\).

If \(b>m\), then \(a\ge b>m\). Reducing both unit counts to \(m\)
only decreases \(D\), so \(D\ge m(N+L-2m)\). The right side of
(4) is at most \(6(N+L)\) since \(u\le N+L\). But
\(4r^2\ge4\tau^2m^2>12m\) for \(m\ge64\), a contradiction.

**Removing surplus sites.** Take \(b\le m\). Set
\[
 A=N-m,\quad B=L-m,\quad \lambda=(a-m)_+,\quad
 a_0=a-\lambda=m-X_0,\quad K=2b-m.
\]
We have \(\lambda\le A,\ 0\le X_0\le m/2,\ 0\le K\le m-2X_0\)
since \(m/2\le b\le a_0\le m\). Also \(x=X_0+A-\lambda\)
and \(k=K-B\). Put \(D_0=m^2+2a_0 b-1.5m(a_0+b)\). Directly,
\[
\begin{aligned}
 D&\ge D_0+m(A+B)-m\lambda/2,\\
 (s-k)_+(N-3x-2r)_+
 &\ge(s-K)_+(m-3X_0-2r)_+-2s(A-\lambda).
\end{aligned}
\]
The first uses \(2b-1.5m\ge-m/2\). The second uses
\(N-3x=m-3X_0-2(A-\lambda)+\lambda\). Thus the excess on
the left is at least \(mB+(m-2s)(A-\lambda)+m\lambda/2\).

With HH, choose every other X site from the start of each
spacing-two cluster. The chosen \(a\) sites have mutual spacing
at least four. Every nonisolated Y touches at most one of them
along the word, and at least \(q\) Y sites are isolated. The
remaining \(x\) X sites have at most two neighbors each. Hence
\(u\le L-q+2x\). The right side of (4) is then at most
\[
 4(a_0+b)+2(m-r)+4X_0 + 4\lambda+2B+4(A-\lambda).
\]
The excess just established pays all three final terms since
\(m-2s\ge3m/7>4\). The remaining expression is \(8m+2(K-r)\).

Without HH the excess covers \(3\lambda\). Subtract \(2(m-r)\)
from the right to obtain at most
\[
 3(a_0+b)-2(m-r)\le 2.5m+2r+1.5K\le4m+2(K-s)_+,
\]
using \(2r+1.5s\le m\). In both cases (4) requires
\[
 D_0+4r^2+(s-K)_+(m-3X_0-2r)_+
                      \le 2cm+2(K-s)_+ .                    \tag{5}
\]

**The remaining two variables.** Write \(z=X_0/m,\ \ell=K/m\).
Then \(0\le z\le1/2,\ 0\le\ell\le1-2z\), and
\(D_0/m^2=-1/4+z/2+\ell/4-z\ell\). We claim
\[
 z/2+\ell/4-z\ell+(\sigma-\ell)_+(1-3z-2\rho)_+
       \ \ge\ \sigma/4+(2/m)(\ell-\sigma)_+.                \tag{6}
\]

* If \(z\ge7/32\), omit the nonnegative product. The remaining
  affine function of \(\ell\) takes endpoint values \(z/2\ge7/64\)
  and \(1/4-z+2z^2\ge1/8\). The right side is at most
  \(1/14+1/32<7/64\).
* If \(z\le7/32\) and \(\ell\ge\sigma\), the left slope is
  \(1/4-z\ge1/32\ge2/m\). At \(\ell=\sigma\) its value is
  \(\sigma/4+z(1/2-\sigma)\ge\sigma/4\).
* For \(z\le7/32,\ \ell\le\sigma\), the left side is affine in
  \(\ell\) on \([0,\sigma]\). The endpoint at \(\sigma\) just
  passed. At zero its value is
  \[
     z/2+\sigma(1-3z-2\rho)_+
       \ \ge\ \min\{\sigma(1-2\rho),(1-2\rho)/6\}
       \ \ge\ \sigma/4 .
  \]
  The minimum bound follows by testing \(z=0\) and the bend
  \(z=(1-2\rho)/3\), then using \(\sigma\le\rho\le2/7\).

Multiplying (6) by \(m^2\) in (5) gives
\(4r^2+ms/4-m^2/4\le2cm\), contradicting (3). This proves (1).

## 5. Reproduction

Run in SquareFold with assertions enabled.

~~~sh
python3 check_three_gap.py
python3 replay_three_gap.py
python3 audit_three_gap.py
python3 audit_inserts.py
~~~

[The coordinate audit](audit_three_gap.py) checks 1,200 local paths
and compares 133,806 lists on 16,107 words with H's on both parities.
These include all such words through length 13. It counts 7,033
additional half contacts and 37 strict improvements of a best
certified score for a fixed word and orientation. It checks the
product lower bound, including 22 comparisons where the added
term after losses is strictly positive. It reconstructs claimed
edges by their original indices on sampled lists, distinguishing
covalent cap edges. The new moves occur 2,279 times horizontally
and 338 times with a vertical output in those drawings.

Eight further tests use \(m=192,256\), tied counts or a one-site
surplus, with and without HH. Each has \(R\) below the S105
threshold and the least integer \(S\) satisfying (1) for that
\(R\). The full audit checks 581 physical walks with 19,174
contacts, including these eight. The S105 regression checks a
further 9,132 walks. The coordinate tests supplement the induction
and counting proof. External review and formal verification are
pending.

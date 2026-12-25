# Counting contacts with unmarked doubles

**S111 theorem.** For any finite linear HP string on the ordinary
four-neighbor square lattice, [solve.best](solve.py) achieves
\[
                 V\ge 0.34813\,\mathrm{OPT}-1.60.
\]
The algorithm is deterministic and polynomial. Its fold is an injective
unit-step walk with free ends. The score counts adjacent H pairs at
nonconsecutive indices. Write \(m\le M\) for the counts of H's on the two
index parities. With **no subtraction** the ratio is at least 34.3%
for m≥143, 34.4% for m≥189, 34.5% for m≥245 and 34.55% for m≥290.
The following table gives further thresholds without subtraction.

| Minimum \(m\) | Ratio | Minimum \(m\) | Ratio |
|---:|---:|---:|---:|
| 369 | 34.60% | 5,630 | 34.799% |
| 403 | 34.62% | 6,137 | 34.800% |
| 482 | 34.65% | 6,632 | 34.801% |
| 550 | 34.67% | 7,207 | 34.802% |
| 696 | 34.70% | 7,916 | 34.803% |
| 843 | 34.72% | 8,851 | 34.804% |
| 1,067 | 34.74% | 9,921 | 34.805% |
| 1,259 | 34.75% | 11,352 | 34.806% |
| 1,485 | 34.76% | 13,289 | 34.807% |
| 1,845 | 34.77% | 15,936 | 34.808% |
| 2,059 | 34.775% | 19,935 | 34.809% |
| 2,408 | 34.78% | 26,592 | 34.810% |
| 3,411 | 34.79% | 39,894 | 34.811% |
| 4,413 | 34.795% | 79,813 | 34.812% |

This strengthens [S104](JOINT.md) with the same drawings. The earlier
uniform and three-eighths results are retained. The unrestricted
three-eighths question remains open.

## 1. The extra contacts

Use the ordinary selection of [S100](OPEN_PAIRS.md). Write
\(e=[M>m]\) and \(U=2m+1+e\). Every contact uses both index parities
and every internal H has at most two available sides, with one extra
per H end. Thus \(\mathrm{OPT}\le U\). Early three-eighths successes
and sufficient surplus selections already imply the conclusion.
For \(m\le24\) use [S103](TARGET_COUNTS.md). Otherwise we prove the
bound against \(U\) for the ordinary selection when it is used.

On the even padded circle select the first \(m\) H's on the smaller
parity and \(m+e\) on the other. Group each spacing-two cluster into
doubles, leaving one singleton **first** for an odd cluster. Write
\(N,L\) for the X and Y counts, \(x,y\) for their numbers of doubles,
and \(a=N-x,\ b=L-y\) for the unit counts. Name X so \(a\ge b\).
Write \(k=L-2y\), the number of Y singletons, and \(u\) for the number
of backbone edges between selected sites.

In symmetric direction \(d\) read X along \(d\) and Y along \(-d\).
Mark the endpoints of each of the \(q_d\) selected edges going from
Y to X along \(d\). Thus \(q_++q_-=u\). Write \(R_X,R_Y\) for counts
of marked **doubles**, with each unit counted once even if both sites
are marked. Among those doubles let \(L_X,L_Y\) count ones with a
marked first site and long entry, types 4 and 8 in [S91](MATCHED_EDGES.md).
An entry is long if the preceding selected site on that arm is at
least four steps away. All four counts are specific to the reading.

Let \(P_d\) be the S100 sum of bonuses over all pairs of marked units,
one from each arm. For \((\alpha,\beta)=(1,3)\) or \((3/2,4)\) define
\[
 W_d=P_d+L_X(\beta q_d-R_Y)+L_Y(\alpha q_d-R_X).
\]
The following implication is the key change. Let \(q\) bound both
directed counts. With \(G_d\) the net symmetric credit from
[S94](INNER_TURN.md), we have
\[
  x\ge\alpha q,\quad y\ge\beta q
  \quad\Longrightarrow\quad W_d\le G_d+o q_d,\qquad
  o=\begin{cases}8&(\alpha,\beta)=(1,3),\\10&(\alpha,\beta)=(3/2,4).\end{cases}       \tag{1}
\]

Indeed choose \(\lceil\alpha q_d\rceil-R_X\) unmarked X doubles and
\(\beta q_d-R_Y\) unmarked Y doubles. These numbers are nonnegative
and available. Each type 4 or 8 earns one half-contact unit against
any unmarked double, by the [S91 table](matched_edges.py). These two
rectangles of pairs are disjoint from each other and from the
marked product. Rounding the first count up only increases the sum.

Every pair occurs once. A noninitial overlap earns at least the
ordinary bonus by S94. By the cyclic opening count of S91 at most
\(r+s\) pairs of a rectangle of sizes \(r,s\) can be openings.
Discarding the opening bonuses on the marked product costs at most
\(4q_d\). For the two new rectangles together it costs at most
\[
 L_X+\beta q_d-R_Y+L_Y+\lceil\alpha q_d\rceil-R_X
 \le \beta q_d+\lceil\alpha q_d\rceil .
\]
Here \(L_X\le R_X,\ L_Y\le R_Y\). This proves (1), including
\(q_d=0\). We have ignored any positive opening credit.

## 2. Product certificates for the directed construction

In a **directed** reading both arms go along \(d\). An X center is
the last site of an X unit. Count centers with an incoming selected
neighbor by \(J_d\), and those among them without an outgoing selected
neighbor by \(B_d\). Sum each over the two readings to obtain \(J,B\).
An X double is excluded if its center has an incoming selected neighbor
or is immediately followed by a Y singleton in the directed reading.
Write \(\gamma_d\) for this count and \(\gamma=\max_d\gamma_d\).

For either direction the following bounds hold on the same selection.
The letters \(G,F\) in the table are numerical coefficients.
\[
 \begin{aligned}
 (10\gamma_d)^2 &\le G(3W_d+17W_{-d})/20,\\
 (10\gamma_d+2J+2B)^2 &\le F(W_d+3W_{-d})/4 .                 \tag{2}
 \end{aligned}
\]

| \(\alpha,\beta\) | \(G\) | \(F\) | Subdivision nodes, first and second | Stationary supports, first and second |
|---|---:|---:|---:|---:|
| \(1,3\) | 61 | 173 | 381, 71 | 1,023, 383 |
| \(3/2,4\) | 59 | 165 | 127, 267 | 1,023, 671 |

To prove (2) use [the S100 run generators](OPEN_PAIRS.md#2-bounding-three-counts-from-the-same-runs).
The four marked type histograms and the center counts add over maximal
runs of consecutive selected sites, retaining the spacing-two flank
information. The finite list through 12 edges and the common four-edge
increment suffice. In each arm histogram \(q_d\) is the number of units
plus the number of fully marked units. The counts \(R,L\) on that arm
are sums over types 4 through 9 and types 4 and 8 respectively.
In particular the new terms are products of additive functions, all
nonnegative on every generator. The check for (2) does not itself
require the inventory hypotheses in (1).

For each row let \(w_i\) be the linear count being squared on generator
\(i\). Omit zero counts, since doing so can only decrease the right
side. Polarize the right side by putting generator \(i\) in the first
factor of every product and \(j\) in the second, then averaging with
the transposed entry. Divide by \(w_iw_j\). On weighting multiplicities
by \(w_i\) and normalizing, the required lower bound on this quadratic
form on the probability simplex is one.

[The first check](check_inventory.py) constructs literal runs. It uses
150 and 166 active generators and midpoint subdivision. The independent
[replay](replay_inventory.py) derives the histograms by offsets, retaining
145 and 160 active profiles. It computes all candidate minimum values by
solving the stationary equations on supports after dominance and curvature
tests. [S100's exact quadratic checks](OPEN_PAIRS.md#exact-quadratic-checks)
justify each reduction. Both use exact fractions. The listed counts
are for completed certificates. In particular we may use (2) for
the direction attaining \(\gamma\).

## 3. Finite counts

We give the numerical details so the inequalities can also be checked
without reconstructing a drawing. Use the following comparisons from
[S94](INNER_TURN.md), [S98](ONE_SPONSOR.md), [S100](OPEN_PAIRS.md)
and [S104](JOINT.md). For an assumed upper score \(v\), put
\[
 P=(2v+1)(a+b)-NL-2ab .
\]
Then \(G_d\le P+2u\), \(P\ge-11\) and \(P+2u\ge0\). Use
\[
 7u^2\le64(P+3u),\qquad 7q_d^2\le16(P+2u+2q_d).
\]
Let \(u_1\) be an upper bound on \(u\) from the first inequality, and
\(q\le u_1\) a common upper bound on the two \(q_d\)'s from the second.
Put \(D=P+2u_1+4q\). We have
\[
 \gamma^2\le6D/7,\quad J\le u_1,\quad J^2\le13D/4,\quad
 B_d^2\le4D/7,\quad 0\le B\le J .
\]
The per-direction bound for \(B_d\) follows from S98 (5). If
\(x^2>2(2P+9u_1)\), then \(B^2\le2P+9u_1\) by S98 (10).
Indeed neither \(B_d\) can reach \(x/2\), so the sum there equals
\(2\sum_d B_d^2\ge B^2\). Apply all seven S104 rows against \(D\).
Whenever (1) applies we can use (2) against \(P+2u_1+o q\).

For \(25\le m<512\) try both possible \(U\)'s and set
\[
 v=\lceil(34813U-160000)/100000\rceil-1.
\]
This is the largest failing integer score. Discard a failure if it
contradicts [S99](SHORT_RUNS.md)'s bounds
\(26(v+1)\ge9U,\ 100000v\ge34622U-105332\). Try both assignments of
\(N,L\) and all unit counts \(\lceil N/2\rceil\le a\le N\),
\(\lceil L/2\rceil\le b\le\min(a,L)\). The \(P\ge-11\) test leaves
only \(a>b\). Set \(t=\lfloor(x-\gamma)/2\rfloor,\ A=a+t\).
By S100 (1) a failure requires
\[
 2A(2L+k)-(L+k)^2+k^2-5tk-4A(v+1)-8u_1
              \le Bk+(J-B)t.                                   \tag{3}
\]
Using upper bounds \(J_1,B_1\), the right side is at most
\(J_1 t+B_1(k-t)_+\). Subtract this from the left to get a concave
function of \(t\), so testing the two extreme values suffices for
an initial exclusion.

The first check solves for \(u_1,q\) with integer square roots. On
the remaining cases it enumerates \(\gamma,J\) and the interval of
permitted \(B\)'s, testing both endpoints. The replay uses successive
quadratic substitutions. It bounds \(\gamma\) using (2) before the
initial exclusion, then enumerates \(t,B\). For given \(t\), take the
least possible \(\gamma=\max(0,x-2t-1)\). This relaxes all the linear
bounds and hence allows an upper bound on \(J\) by taking the smallest
of their upper bounds on \(J\), rounded down. The right side of (3) is
nondecreasing in \(J\).

Both checks reach 478 capacity values after S99 and 2,045,379 tuples
after the symmetric test. The first refines 47 tuples and the replay
22. All are excluded.

## 4. Arbitrarily large counts

For \(m\ge512\) put \(z=1/m\) and normalize linear counts and scores
by \(m\) and products by \(m^2\). Keep their names. We exclude the
upper score \(T-cz\) for
\[
 T=0.69626,\qquad c=\begin{cases}1.25&e=0,\\0.90&e=1.\end{cases}
\]
The case \(a=b\) follows directly from S95's unnormalized lower bound
\(\sqrt{(m^2-11)/2}-1/2\) by squaring. Suppose \(a>b\).
Unlike S104, retain a lower bound on \(z\) in each finite band
\(Z_0\le z\le Z\). In addition, the extra selected H when \(e=1\)
has a benefit whichever arm contains it.

Write \(a_0=1-x,\ b_0=(1+k)/2,\ H=4-4T\). Define
\[
 \begin{aligned}
 P_0&=2T(a_0+b_0)-1-2a_0b_0,\\
 \Delta&=e\min(2+k-2T,1+a_0-T),\\
 C(w)&=P_0+\max_{\zeta\in\{Z_0,Z\}}
       \zeta\big(w-\Delta-(2c-1)(a_0+b_0)\big).
 \end{aligned}
\]
The normalized \(P+z w\), where \(P\) here denotes the normalized
constant term from Section 3, is bounded by \(C(w)\). Indeed the main
part \(2T(a+b)-NL-2ab\) drops by \(z(2+k-2T)\) when X gets the extra
site, and by \(z(1+a_0-T)\) when Y does. The remaining correction is
bounded using \(2c-1>0\) and \(a+b\ge a_0+b_0\).

Use S100 (3) with this allowance, so
\[
 0\le C(2u),\quad 7u^2/64\le C(3u),\quad
 7q_d^2/16\le C(2u+2q_d).
\]
With common upper bounds \(u_1,q\) as before take
\(D=C(2u_1+4q)\). In the conditional bound on \(B^2\) replace
\(2P+9u_1\) by \(2C(4.5u_1)\). For (1) it suffices that
\(x\ge\alpha q,\ 1-k\ge2\beta q\), since \(y=(L-k)/2\).
Then apply (2) against \(C(2u_1+o q)\).

For the directed test put
\[
 \begin{aligned}
 E&=a_0H-1-2xk,\\
 K&=e\min(H+2k,4a_0-2-2k-Z),\\
 Q&=8u_1-K+
    \begin{cases}-a_0&e=0,\\
                 0.4(1+Z-x/2)&e=1.
    \end{cases}
 \end{aligned}
\]
When \(H\ge3k+J\) a failure requires
\[
 2(E-Bk)+(x-\gamma)(H-3k-J+B)
       \le\max_{\zeta\in\{Z_0,Z\}}\zeta(2Q+H-3k).              \tag{4}
\]
To see this, in the normalized directed estimate the main expression
before subtracting \(Bk+(5k+J-B)t\) is
\[
 (a+t)(4L+2k-4T)-L^2-2Lk .
\]
At \(N=L=1\) this is \(E+t(H+2k)\). Adding \(z\) to \(N\)
increases it by \(z(H+2k)\). Adding \(z\) to \(L\) increases it by
\(z(4(a_0+t)-2-2k-z)\). Thus the increase is at least \(zK\).
The extra correction on the right is \((4-4c)zA\).
For \(e=0\) use \(A\ge a_0\) and for \(e=1\) use
\(A\le1+Z-x/2\), since \(t\le x/2\). Finally substitute
\(2t\ge x-\gamma-z\). Its coefficient is nonnegative and the
rounding loss is at most \(z(H-3k)\) after doubling, by \(J\ge B\).
This gives (4).

### Checking the bands

The two programs follow the [S100 interval proof](OPEN_PAIRS.md#3-combining-the-bounds-at-every-size).
Start with \([0,1]\times[0,2]\) for \(x,k\). Discard a box only on
a contradiction. The simple range tests use \(2x\le1+Z,\ k\le1+Z\)
and \(2x+k\le1+2Z\), since \(a\ge b\). Use the maximum of \(P_0\)
over corners by separate affinity, and lower endpoints on the
subtracted terms in \(C\). In (4) use a lower bound on \(E\)
and an upper bound on \(Q\) throughout the box.

The first check quarters boxes. It starts at \(u_1=2+Z\), tightens
by five substitutions into \(7u^2/64\le C(3u)\), then uses four
for \(q\), starting with \(q=u_1\). The replay bisects a longer
axis and solves the quadratic on each endpoint branch of \(C\),
taking the larger upper root. An impossible branch may enlarge
the bound harmlessly. Both use exact integers with outward rounding,
at scales \(300000\cdot2^{29}\) and \(375000\cdot2^{28}\).

Use [S104 Section 2](JOINT.md#2-using-a-signed-coefficient) on (4).
For (2), take the smaller of the old upper bound on \(\gamma\)
and \(\sqrt{G C(2u_1+o q)}/10\). Use weights \(10,2,2\) with
right side \(\sqrt{F C(2u_1+o q)}\) in that same calculation.
Each deduction is independent and we take the best. For clarity,
with lower endpoint \(l\) of \(x\), upper endpoint \(k_1\) of \(k\)
and upper bounds \(R,J_1,B_1\) on \(\gamma,J,B\), write
\(h=H-3k_1-J_1,\ g=(l-R)_+,\ w=(2k_1-g)_+\). When \(h\ge0\)
the first check uses the lower bound
\[
 2E_0+gh-w B_1+
 s\big(10R+2J_1+2B_1-\sqrt{F C(2u_1+o q)}\big)_+
\]
for \(E_0\le E,\ 0\le s\le\min(h/10,g/2,w/2)\).
The replay adds the weighted constraint before minimizing over
the endpoints of the \(J,B\) intervals separately. A positive
multiplier implies \(g>0\), so \(10s(R-\gamma)\) is available
from the coefficient of \(x-\gamma\). Both methods are justified
by S104.

| \(m\) band | First, tied | First, extra | Replay, tied | Replay, extra |
|---|---:|---:|---:|---:|
| 512–768 | 3,389 | 10,701 | 3,815 | 11,879 |
| 768–1,536 | 6,197 | 30,061 | 7,277 | 35,463 |
| 1,536–3,072 | 7,729 | 14,437 | 8,877 | 17,045 |
| 3,072–6,144 | 10,573 | 15,309 | 11,691 | 18,617 |
| 6,144–12,288 | 13,797 | 19,937 | 15,953 | 22,129 |
| 12,288–24,576 | 18,617 | 22,385 | 20,003 | 25,525 |
| 24,576 and above | 35,353 | 37,017 | 39,019 | 41,533 |

Both endpoints are included, with \(Z_0=0\) on the final band.
All boxes are excluded. In unnormalized units we obtain
\(V>0.69626m-c\) on the ordinary comparison. Since
\(c+0.34813(1+e)\le1.59813<1.60\), the theorem follows.

## 5. Integer thresholds and audit

For an integer rate \(r<34813\) in units of \(10^{-5}\), consider
the ordinary comparison against \(U\). It suffices to check
\(U\le160000/(34813-r)\). Above this cutoff the additive inequality
directly implies the ratio against \(U\). For the finite range
test \(100000\lceil(34813U-160000)/100000\rceil\ge rU\).
If \(u_*\) is the last failing integer, \(m\ge\lfloor(u_*+1)/2\rfloor\)
suffices since \(U\ge2m+1\). This gives the opening table. Every
alternative early success gives at least three eighths against
optimum.

The [physical audit](audit_inventory.py) includes all binary words
through length 12 with both parities represented and 400 additional
clustered inputs. In 8,161 tested words it reconstructs both readings
for each naming, 32,644 products with 380,532 pairs. It checks 16,788
gross credits involving unmarked doubles and both (1) and (2) on the
applicable inputs. It also checks 872 physical walks with 7,502
contacts by distinct vertices, unit steps and a recount on the
original indices. These are regression tests. The universal proof
uses the two exact computations and the earlier drawing lemmas.
External review and formal verification remain pending.

Run from SquareFold with assertions enabled.

~~~sh
python3 check_inventory.py
python3 replay_inventory.py
python3 audit_inventory.py
~~~

# A three-eighths guarantee for all mixtures of parity runs through size ten

**S81 theorem.** Use the ordinary four-neighbor square HP lattice, a
finite linear word, and two free ends. Only nonconsecutive adjacent
H pairs score. Let \(m_0\) count the less frequent index parity among
H's. If \(m_0=0\), the optimum is zero. Otherwise let
\[
 U=2m_0+1+\epsilon,\qquad g=\lceil3U/8\rceil,
\]
where \(\epsilon=1\) only in the case of unequal counts with both
endpoints H's on the minority parity, and is zero in all other
cases. Each H supplies at most two contacts plus one per free end.
Counting at the minority parity, or at the parity with fewer H
endpoints in a tie, gives \(\mathrm{OPT}\le U\).

Select any H's, no two consecutive in the original word. Read their
index parities in circular order. Suppose both occur and **every
maximal single-parity run contains at most ten selected sites**.
Let \(r\) count runs of each color, \(m\) the smaller selected count,
and \(L=4(g-1)-3m\). The polynomial-time [construction](ten.py)
gives at least \(g\) contacts if
\[
     \boxed{r\ \ge\ 144+133(L+2)}
     \qquad\Longleftrightarrow\qquad
     r+399m\ \ge\ 410+532(g-1).                                   \tag{1}
\]
All original residues are drawn. The algorithm finds a qualifying
selection if one exists. There is no restriction on P spacings or
on the number or placement of two-site and three-site runs.

For a word without HH take the whole H list. The sufficient cutoffs
on \(r\) are then as follows.

| \(m_0\bmod 4\) | \(\epsilon=0\) | \(\epsilon=1\) |
|---|---:|---:|
| 0 | 410 | 410 |
| 1 | 543 | 543 |
| 2 | 144 | 676 |
| 3 | 277 | 277 |

Thus **676** always suffices for these full lists. The table follows
by substitution. Omitting a minority site at fixed \(g\) raises the
required run count by 399 if it decreases \(m\) by one.
[S15](NINE.md) covers size at most nine even for smaller \(r\).
[S80](RUN_SLIDES.md) supplies some further cases with ten.
The general three-eighths problem is open.

Two ingredients make the small runs possible. First, a loss for
short lists in one reflection is offset by a gain for longer lists
paired with the same X run. Second, even when a marked run starts
and ends at a single paired partner, the remaining longer runs
force extra matches. We prove the latter estimate first.

## Counting extra matches from both ends of a marked run

This section works with **arbitrary** run lengths. Choose a parity
X as centers. Greedily pair the Y's two steps apart, in linear order,
leaving the others single. The resulting partner units are S and L
respectively. Write \(x,y\) for the selected H counts and \(B\)
for the number of partners. Assume \(x>B>0\).
Use the two opposite readings and parenthesis cancellation of
[S77](BETWEEN_CENTERS.md). Each uncanceled center has a plain slot.
Every partner ends a marked slot that also contains the centers
since the previous slot. Consecutive marked slots form marked runs.
In each such run the numbers of centers and partners agree, and each
prefix has at least as many centers as partners.

A marked run of length \(v\) has the form
\[
 X^{c_1}Y^{p_1}\cdots X^{c_{d+1}}Y^{p_{d+1}},\qquad
 \sum c_i=\sum p_i=v,\qquad c_i,p_i\ge1 .
\]
Here Y's are counted in **units**. The \(d\) internal gaps after the
first \(d\) center groups have cumulative counts
\(A_i=\sum_{k\le i}c_k,\ P_i=\sum_{k\le i}p_k\).
The next center has ordinal \(A_i+1\). The next marked slot containing
centers has rank \(P_i+1\).
Let the excesses of this run be
\[
     \xi=\sum_i(c_i-10)_+,\qquad \eta=\sum_i(p_i-5)_+ .
\]
Use primes for the other marked run of length \(u\), with \(e\)
internal gaps. Count ordered comparisons by
\[
 J=\#\{(i,j):A_i\le P'_j\}+\#\{(j,i):A'_j\le P_i\}.
\]
For each comparison the [S77 insertion](BETWEEN_CENTERS.md#the-matching-inside-one-overlap)
has at least one available partner and one available center. It earns
at least three units of weight. We use the average of the two
assignments of priority to the rows. This gives at least \(3J/2\)
in the sum over shifts. S77 also pays \(2\min(v,u)\) after the
possible cost of one exceptional center per recovery. Reserve two
of these units for comparing the starts.

**Lemma.** With \(d\le e\), the remainder satisfies
\[
 2(\min(v,u)-1)+\frac32J\ \ge\
 \frac{39}{98}de-\frac{d}{98}
       \big[12(\xi+\xi')+27(\eta+\eta')\big].                     \tag{2}
\]

**Proof.** The case \(d=0\) is immediate. First suppose that the
shorter marked run has length at most \(d+3\). Let it have \(b\)
internal gaps, so the other run has \(d+e-b\). Its first \(d\)
ordinals satisfy \(A_i\le i+d+2-b\), interchanging the rows if
needed. The opposite prefix counts are at least their indices.
This gives at least \(e-1-i\) comparisons at \(i\), allowing a
negative lower bound. Thus \(J\ge de-d(d-1)/2-2d\). As
\(\min(v,u)-1\ge d\), the left side is at least
\(3de/4-d/4\ge de/2\).

Otherwise \(\min(v,u)-1\ge d+3\). For any integer \(0\le a\le d\)
use the following two counts in both directions.

* For the first \(a\) gaps use \(A_i\le10i+\xi\) and \(P'_j\ge j\).
  These give at least \(e+1-10i-\xi\) comparisons from gap \(i\).
* For \(a<i\le d\) use the other end. At least \(d+1-i\) centers
  remain, so \(A_i\le v-d-1+i\). At most \(5(e+1-j)+\eta'\)
  partner units remain after group \(j\) in the opposite run.
  This gives at least
  \(\lfloor(u-v+d+1-i-\eta')/5\rfloor\) comparisons. Indeed
  \(e+1-j\) takes the values \(1,\ldots,e\), and the displayed
  floor cannot exceed \(e\) because \(u\le5(e+1)+\eta'\) and
  \(v-d-1+i\ge1\).

Use only the first \(d\) gaps as suppliers in either run. The
terms \(u-v\) and \(v-u\) cancel. Over \(k\) successive integers
the sum of remainders modulo five is at most \(2k+3\), by removing
complete periods and checking the four possible remaining lengths.
This applies also to negative integers with remainders in \(0,\ldots,4\).
With \(\Xi=\xi+\xi'\) and \(Y_*=\eta+\eta'\), addition gives
\[
\begin{aligned}
 J&\ge a(d+e)-10a^2-8a-a\Xi
       +\frac{(d-a)(e-a-3-Y_*)-6}{5}\\
  &=\frac{de+4a(d+e)-49a^2-37a-3d-6}{5}
       -a\Xi-\frac{d-a}{5}Y_* .
\end{aligned}
\]
Interpolate between the two neighboring integers at \(a=4d/49\).
The mean of their squares exceeds the square of the mean by at
most \(1/4\). The result is
\[
 J\ge\frac{(65/49)de-(295/49)d-6-49/4}{5}
       -\frac{4d}{49}\Xi-\frac{9d}{49}Y_* .
\]
Multiplying by \(3/2\) and adding \(2d+6\) proves (2). Both the
remaining linear and constant terms are positive. \(\square\)

### A bound for every nonconsecutive selection

In the notation of [S77](BETWEEN_CENTERS.md) put
\[
 H=\frac{M+2C+(E_V+E_U+G_V+G_U)/2}{r^2}.
\]
This uses only the reserved plans in the two orientations.
For each reading let \(n r,n'r\) count its marked runs, and let
\(\ell r,\ell'r\) count those starting with L. Put \(sr=y-B\),
the number of S units. Let \(X_*,Y_0\) denote respectively the
sum of X run excesses over ten and the sum of Y **unit** run
excesses over five in the original selection, each divided by \(r\).

In each reading every X run gives exactly one nonempty center
group in a marked slot. Its last center must cancel against the first
following partner. Any plain centers of this run precede that group.
Thus the internal gap counts sum to \((1-n)r\) and \((1-n')r\).
In either reading the sums of \(\xi,\eta\) are bounded above by
\(r X_*,rY_0\) respectively. When summing the loss in (2) at a
fixed run, bound the sum of the smaller gap counts by the total
gap count of the opposite reading, at most \(r\).

Each rank-one S contributes once to \(E\) per opposite marked run.
Each rank-one L contributes to \(M\) against every higher S in the
other row. For \(t=n-\ell,\ t'=n'-\ell'\) we obtain
\[
 H\ge 2nn'+\tfrac12(tn'+t'n)+\ell(s-t')+\ell'(s-t)
 +\frac{39}{98}(1-n)(1-n')-\frac{12X_*+27Y_0}{49}.                \tag{3}
\]
This also applies to longer runs and words with HH. For later use let
\[
 \kappa=39/98,\qquad f(t)=3t^2+\kappa(1-t)^2 .
\]
Whenever \(s\ge1\) and \(n,n'\ge\lambda\) for
\(11/75\le\lambda\le19/90\), we have
\[
             H\ge f(\lambda)-(12X_*+27Y_0)/49.                   \tag{4}
\]
Indeed for \(n,n'\le2/3\) the starting terms in (3) give \(3nn'\),
since \(s-t'\ge n'/2\) and \(s-t\ge n/2\). If both are above \(2/3\)
then \(2nn'>8/9>f(\lambda)\). Otherwise say \(n\le2/3<n'\).
The starting terms give at least \(5nn'/2\), retaining the payment
for \(\ell'\). For either \(b=3\) or \(b=5/2\) the expression
\(bnn'+\kappa(1-n)(1-n')\) increases in each variable on this
domain, since \(b(11/75)>\kappa(1-11/75)\).
In the mixed case take \(n=\lambda,n'=2/3\). The difference from
\(f(\lambda)\) is
\[
    \lambda(5/3-3\lambda)-\kappa(1-\lambda)(2/3-\lambda)>0
\]
by concavity and substitution at both endpoints. This proves (4).

### Using only one of the two run distributions

There is also a version of (3) with a free integer \(k\ge1\).
Let \(Z_k\) be the smaller of the total excess over \(k\) of
the X runs and the total excess over \(k\) of the Y **unit** runs,
divided by \(r\). Replace the last two terms of (3) by
\[
                 \frac{3}{2k}\big[(1-n)(1-n')-2Z_k\big].        \tag{3a}
\]
Every \(k\) works on the same selection. This can be useful when
only one run distribution has a substantial tail.

To prove this, fix a pair as in (2). Put \(z=\min(v,u)-1-d\ge0\).
Let \(\rho\) be the sum over the two marked runs of the excess
over \(k\) in the chosen groups, either the \(c_i\)'s throughout
or the \(p_i\)'s throughout. We will show
\[
           2(d+z)+3J/2\ge \frac{3d}{2k}(e-\rho).
\]
As in the short case of (2), the first \(d\) prefixes of the
shorter run give
\(J\ge de-d(d-1)/2-dz\). If \(z\le(1/2-1/k)d\) this alone gives
\(J\ge de/k\). Otherwise \(2(d+z)\ge(3-2/k)d\).

For partner groups, use the end count in (2) with threshold \(k\)
for all \(d\) indices on both sides. Bounding each remainder by
\(k-1\) gives \(kJ\ge d(e+1)-d\rho-2(k-1)d\). This suffices.

For center groups, use the first \(a\) gaps as suppliers from the
beginning in both directions. They give
\[
              J\ge a(d+e)-ka^2-(k-2)a-a\rho .
\]
Interpolate at \(a=d/k\). The variance of the two neighboring
integers with this mean is at most \(d/k\), since the fractional
part times one minus itself is at most the mean. Hence
\(kJ\ge de-(2k-2)d-d\rho\). This also suffices. Summing as
for (3) and choosing the smaller loss proves (3a).

For example, on a balanced selection of \(m\) sites of each parity
with \(0<sr<r\), there are just \(sr\) plain slots in each reading,
so \(n,n'\le s\). If either the X runs or the Y unit runs have
size at most \(k\), the reserved S77 construction guarantees
\[
 2mK\ge 3m^2+\frac{3}{2k}(r-sr)^2-(m-sr)rD,
\]
where \(rD\) is the directed short-gap cost defined below. This
follows from (3a) by dropping the nonnegative start terms and using
the physical cost bound in (8)–(9) below. It allows arbitrarily
large runs on the other side.

## How the reflection pays for short center gaps

Return to the selection in (1). Name the parity with fewer short
gaps X, breaking ties arbitrarily. As in [S80](RUN_SLIDES.md) a short
gap is an advance of two between successive selected sites of the
same run. The seam over the P padding is always long. We can use
S80 on this selection even with HH elsewhere. Every pair of
opposite selected sites has odd separation at least three on both
arcs. All transitions and caps draw the skipped residues at their
actual indices. Equivalently, temporarily label the unselected
sites P. Restoring H labels cannot delete a paid contact.

For a pair of runs let \(p,q\) be their numbers of X and Y gaps,
\(a,b\) their short counts, and \(D_x\) the number of short X
gaps counted once per side on which their run extends past them.
For example, a short gap in a two-site run costs zero. Let \(F\)
be the sum of the two jointly optimal payments inside this pair
after their starting rungs in the S80 reflection, with
\(E=9F-2pq\).

**New local inequality.** For every \(0\le p,q\le9\),
\[
 4E\ \ge\ 3D_xq+6(D_x-12)_+(q-3)+(2p-18a)(q-b).                 \tag{5}
\]
This is a finite lemma. Use the exact [S80 recurrence](RUN_SLIDES.md#finite-proof-of-1-and-2)
with free starting rungs and with one of the two drawings ending
clear. [check_run_slides.cpp](check_run_slides.cpp) and
[audit_slide_bounds.py](audit_slide_bounds.py) check (5) on all
1,046,529 ordered pairs of bit strings by independent suffix and
prefix calculations. No sampled lengths or contact estimates enter
this check. The correction is negative for one or two gaps when
\(D_x>12\), but the same X run faces every Y run once. The sum
of the corrections for that X run is nonnegative when the mean
Y gap count is at least three.

Use the following normalized quantities, with \(d\) now denoting
the count imbalance per run.
\[
\begin{aligned}
 w&=m/r-1,& d&=|x-y|/r,& N&=L+2,\\
 P&=(x-r)/r,& Q&=(y-r)/r,& D&=\sum D_x/r,\\
 A&=\sum a/r,& B_s&=\sum b/r,& T&=Q-B_s .
\end{aligned}
\]
The sums for individual colors are over their own runs. Here \(N\ge0\)
by \(m\le m_0\) and the four possible residues of \(m_0\).
We have \(A\le B_s\), \(\min(P,Q)=w\) and \(\max(P,Q)=w+d\).

Suppose every reflected drawing scores at most
\(g-1=(3m+L)/4\). Apply [S80 equation (3)](RUN_SLIDES.md#the-reflection-bound)
before its last relaxation and sum S80 inequality (1). We obtain
\[
 \frac9{14}\big[AB_s+(P-A)T\big]
 \ \le\ \sum E/r^2\ \le\ \theta-2wd,\qquad
 \theta=\frac9{32}+\frac{9+9N/2}{r}-2(w-27/8)^2 .                 \tag{6}
\]
By \(r\ge144+133N\), the middle fraction in \(\theta\) is at most
\(1/16\). Thus \(2.96<w<3.79,\ d<0.06,\ 0\le\theta\le11/32\).
First \(A^2\le14\theta/9\), so \(2A<P\). Then
\(AB_s+(P-A)T=AQ+(P-2A)T\ge Aw\), giving
\(A\le14\theta/(9w)<w/16\). Also \((P-A)T\le14\theta/9\)
implies \(T<1/5\).

Sum (5) over opposite runs. The long-gap term after division by
\(4r^2\) is at least \(7wT/32\) since \(P/2-9A/2\ge7w/32\).
For \(w\ge3\) the correction is nonnegative. For \(w<3\) use
\((D_x-12)_+\le D_x/4\) since \(D_x\le16\). The coefficient of
\(D\) is then at least \(3w/4+3(w-3)/8\ge0.74w\).
Consequently
\[
 \begin{array}{ll}
  w<3: & D\le\theta/(0.74w)\le 1/(16\cdot0.74 w),\\[2pt]
  w\ge3: & 0\le D\le D_*=\dfrac{4\theta}{3w}
                            -\dfrac7{24}T-\dfrac83d<0.16 .
 \end{array}                                                     \tag{7}
\]

## Closing the gap with compressed matching

Each cluster of \(k\) consecutive two-step Y sites gives
\(\lfloor k/2\rfloor\) pairs. Thus \(2s\ge Q-T\ge w-T\),
in particular \(s>1\) and \(x>B\).
Put \(z=w-T-2d>2.64\). There are \(x-B\ge r(s-d)\ge rz/2\)
plain slots. At most nine consecutive plain slots can precede a
marked run. Indeed they are in the same X run as its first canceled
center. Thus \(n,n'\ge z/18\). Each Y run of size \(b\le10\)
with \(t\) long gaps yields at most \(\lfloor(b+1+t)/2\rfloor\)
units by the cluster count, hence at most \(5+t\). We have
\(X_*=0,\ Y_0\le T\). Apply (4) with \(\lambda=z/18\).
\[
                     H\ge f(z/18)-27T/49 .                        \tag{8}
\]

Let \(K\) be the best adjusted half-weight from the reserved
[S77 plans](BETWEEN_CENTERS.md#paying-for-physical-short-gaps).
Averaging the two orientations gives
\[
       2xK\ \ge\ 2x(2B+y)-4B^2+(2B-y)^2+r^2H-BrD .
\]
The first three terms sum to at least \(3xm\). Their excess is
\((x-m)(4B-m)\) if \(x\ge y\), and \(dr^2(4s-3d)\) otherwise.
[S71](DISCOUNT.md) realizes at least \(\lfloor K/2\rfloor\).
If this too is below \(g\), then \(2K\le4g-2=3m+N\), so
\[
    f(z/18)-27T/49
      \ \le\ (1+w/2+T/2+d)D+(1+w+d)N/r.                          \tag{9}
\]
Here \(B/r=y/r-s\le 1+w/2+T/2+d\).

When \(w<3\), the left side exceeds \(0.23\) by
\(f(t)\ge3\kappa/(3+\kappa)>0.35\). The right side is below
\(0.11\) by (7), \(N/r\le1/133\) and \(d<0.06\).

For \(w\ge3\) substitute \(D_*\) on the right and subtract the
right side from the left. The difference increases with both
\(T,d\). Indeed \(f'(z/18)<0.65\) and the partial derivatives
are bounded below respectively by
\[
 -0.65/18-27/49-0.08+(5/2)(7/24)>0,
 \qquad -0.65/9-0.16+(5/2)(8/3)-1/133>0 .
\]
Moving toward \(T=d=0\) preserves \(0\le D_*<0.16\).
There it suffices to prove
\[
 r\,V(w)>\tfrac43(1+w/2)(9+9N/2)+Nw(1+w),\qquad
 V(w)=w f(w/18)-\tfrac43(1+w/2)\big[9/32-2(w-27/8)^2\big].
\]
The two cubics
\[
       aV(w)-\tfrac43 b(1+w/2)-c w(1+w),
 \qquad (a,b,c)=(144,9,0),\ (133,9/2,1)
\]
are positive. To check this, expand in \(v=w-84/25\). Both constants
exceed \(0.17\), the linear coefficients have absolute value below
four, the quadratic coefficients exceed 950, and both cubic
coefficients lie between zero and 200. Since \(|v|<1/2\),
\(0.17-4|v|+850v^2>0\) is a lower bound. Exact coefficients are
reproduced by [audit_ten.py](audit_ten.py). In particular \(V>0\).
Add the first inequality to \(N\) times the second and use (1).
This contradicts (9), completing the score proof.

## Algorithm and verification

[ten.select](ten.py) maximizes \(r+399m\) over the selections in
the theorem. Scan the H sites, remembering the signed count difference,
the first and last colors, the length of the first run once completed
(zero until then), the current run length, and whether the preceding
H was selected. Skip or take the next site, enforcing distance at least
two and refusing to extend a run past ten. Pay 399 per selected site
and one per color change. Keep a maximum and predecessor per state.
At exit require a change. If the end colors agree, require the sum
of the two end lengths at most ten. If they differ, pay one final
change. Subtract 399 times the absolute count difference and halve
the result. This is the required objective. The optional pruning
uses \(r\le m\) and the upper bound on each final color count from
the prefix value and remaining sites. There are linearly many states
per site because only the count difference can grow arbitrarily.

[ten.construct](ten.py) returns a walk or reports that (1) does
not apply. It interleaves the S80 reflections with S77 shifts in
both directions. For the latter use [surplus.plan](surplus.py),
insert between successive centers in the priority row, and cut
into two nested lists by [S33](JUNCTIONS.md#from-two-readings-to-one-circle).
The inserted centers are restricted to slots facing marks as in S77.
In the cut search, between successive pairs \((a,b),(x,y)\), a
common seam before a token must belong to \((a,x]\) and \((y,b]\)
in clockwise order. S33 gives such a seam. In an intersection
one closed end works, so checking both ends at each step suffices.
From this seam the first positions increase and the second decrease.
Split by which is earlier. Each part is nested on the original circle.

Regroup Y within the resulting blocks and use the S71 charge.
Reversing the reading of an S unit preserves its two-step spacing.
Every retained odd cluster has one single, and an even cluster has
none, since the original units were greedy and omitted sites break
two-step clusters. Thus regrouping preserves weight. As soon as a
list pays \(2g\) in adjusted weight, [discount.fold](discount.py)
realizes it. Alternatively a reflection paying \(g\) suffices.
There are linearly many shifts, each with linear work in the word
length. The reflection blocks have bounded size. With the selector
this takes at most quadratic time and space, without computing OPT.
[solve.best](solve.py) also covers both alternatives by its S71
search and by running the selected reflection when needed. Any early
return meeting the original degree target or achieving OPT suffices
for the approximation ratio.

The following checks use the commands in [STATUS.md](STATUS.md).

* [audit_ten.py](audit_ten.py) compares selection optima with 639,978
  leaves of exhaustive subset searches on 8,233 inputs. It checks
  26,144 marked-run pairs including 5,373 with a nonzero excess.
  For each pair it also tests the local estimate in (3a) at ten
  thresholds.
  It compares the weighted insertion counts with the rank computation,
  replays 51,816 nested plans and draws 1,813 short or random folds.
* At the exact cutoffs the direct construction gives the following
  scores after an independent check of unit steps, injectivity and
  original-index contacts. Two further inputs add an adjacent H at
  the 144 and 410 thresholds and give the same scores.

| \(r\) | Residues | Target | Contacts |
|---:|---:|---:|---:|
| 144 | 3,752 | 473 | 596 |
| 277 | 7,222 | 909 | 1,109 |
| 410 | 10,678 | 1,342 | 1,645 |
| 543 | 14,138 | 1,778 | 2,139 |
| 676 | 17,607 | 2,214 | 2,698 |
| 809 | 21,048 | 2,647 | 3,200 |

The last example adds one H of each parity in adjacent positions
to existing H's, forcing a loss of at least one from the original
smaller count in every nonconsecutive selection. The table uses
the run count of the planted selection. The selector can also
choose a different witness.

These are tests of the construction. The proof uses exhaustive
computation for the local inequalities and the earlier drawing
lemmas. It has not been externally reviewed or formally verified.

# A quadratic gain from consecutive H's

**S91.** Work on the ordinary square lattice with four neighbors.
A fold of a finite linear HP word visits distinct vertices in unit
steps, with both ends free. Its score counts adjacent pairs of H's
whose indices differ by more than one. Let \(m\le M\) count H's
on the two index parities, and let \(V\) be the score constructed
by [solve.best](solve.py).

**Theorem.** There is no spacing assumption. In polynomial time we get

\[
 V\ \ge\ \frac{34601}{100000}\,\mathrm{OPT}-
 \begin{cases}
  1.5 & m<25,\\
  1.25 & 25\le m<84,\\
  1.1 & m\ge84.
 \end{cases}
\]

In particular the leading coefficient is **34.601 percent**. The
following multiplicative guarantees have **no additive loss**.

| Sufficient condition | Fraction of OPT |
|---|---:|
| \(m\ge45\) | \(47/140\) |
| \(m\ge84\) | \(17/50=34\%\) |
| \(m\ge159\) | \(343/1000=34.3\%\) |
| \(m\ge545\) | \(69/200=34.5\%\) |
| \(m\ge5000\) | \(3459/10000=34.59\%\) |
| \(m\ge55000\) | \(173/500=34.6\%\) |
| \(M\ge\lceil1227m/1000\rceil+8\) | \(3/8\) |
| \(m\ge67,\ M\ge\lceil1227m/1000\rceil+7\) | \(3/8\) |

[S16](UNIVERSAL.md) gives three eighths up to \(m=16\), and
[S83](SWING.md) gives 34.5 percent on every word without HH.
Thus for a **uniform** improvement over one third the remaining
range is confined to words with HH and \(17\le m\le44\).
Three eighths remains open even for balanced inputs of unbounded size.

The main new estimate is (1) below. A backbone HH edge can cost a
contact at an end of a drawing. It also identifies an H inside an
advance on each arm. Almost every pair of marked units can earn a
bonus. We control the one incompatible combination by following
the same backbone edge across to the other arm's unit list.

## 1. The symmetric estimate

Select \(N,L>0\) H sites of opposite parities X and Y, retaining
every original residue for the drawing. Append four P's at even
length or five at odd length to form an even circle. In each parity
separately, make maximal clusters with successive index distances
two. In a specified reading, group each cluster into doubles,
leaving one singleton **first** if the size is odd. Write \(a,b\)
for the unit counts and \(x=N-a,\ y=L-b\) for the double counts.
They do not change with the reading direction. Let \(u\) count
backbone edges between the two selections.

In the two orientations read X forward and Y backward, then X
backward and Y forward. In a given orientation mark a selected
site if the immediately preceding site in its own reading belongs
to the other selection. Every edge counted by \(u\) marks both
endpoints in exactly one orientation. Write \(q_1,q_2\) for
the numbers of edges so oriented. Then \(q_1+q_2=u\).

**Symmetric estimate.** The best score among the cuts below satisfies

\[
\boxed{\displaystyle
 2(a+b)V\ \ge\ NL+2ab-(a+b)-2u+
 \max\left(0,\frac{7u^2}{64}-\frac{3u}{2}\right).}               \tag{1}
\]

In particular the total penalty beyond the \(a+b\) rounding term
is at most **28 half contacts**, independently of all counts.
Indeed \((7/64)u^2-(7/2)u=(7/64)(u-16)^2-28\).

### Drawing lemma

Use a nested list of matches with X units on one arm and Y units
on the other, proceeding inward. An arm advances from the last
site of its preceding unit to the first of the new one, then two
steps inside a double. A 2 denotes exact distance, a 4 an even
distance at least four. A bar requests an H immediately before
the site reached. These are lower bounds on H availability.

| Type | Advances | Marks used |
|---:|---|---|
| 0 | \((4)\) | none |
| 1 | \((4,2)\) | none |
| 2 | \((2,2)\) | none |
| 3 | \((\bar4)\) | singleton |
| 4 | \((\bar4,2)\) | first |
| 5 | \((\bar2,2)\) | first |
| 6 | \((4,\bar2)\) | second |
| 7 | \((2,\bar2)\) | second |
| 8 | \((\bar4,\bar2)\) | both |
| 9 | \((\bar2,\bar2)\) | both |

Charge \(2+|g|\,|h|\) half contacts on each match of units \(g,h\).
At the opening ignore all marks and incoming distances. On later
matches allow the following simultaneous rule.

* Two marked units earn at least **one** extra half contact except
  for the unordered pair of types 5 and 6.
* Two units with both sites marked earn **two** extra in total.
  So does any marked singleton facing any marked unit.

For precision the primitive certificate also allows two extra for
type 4 against 4, 5 or 7 and one extra for type 4 against any
unmarked double. For 4 against 6 ignore the mark of 6. If only one
mark is needed from type 8 use type 4, and from type 9 use type 7.
All these rules are implemented in [matched_edges.py](matched_edges.py).

For total charge \(H\) and \(c\) closing arcs of length one, the
drawing has score at least \(\lfloor H/2\rfloor-c\).

**Proof of the drawing lemma.** Use the
[S88 physical rules](COUPLED_MARKS.md) with the enlarged input
alphabet. A state stores attainable records for the prefix read.
Each record has a rung, either horizontal with two free-ray bits
or vertical with a specified low arm, a pending list per arm, and
a lower bound on twice the gain so far minus the charges read.
Open on the first sites with one contact and both rays free, or
use a double on either side in the horizontal or vertical opening
for two contacts. Unused second sites are pending.

Subtract each new charge, append the advances and close under
consumption of nonempty prefixes on both arms. Use the last site
of one prefix against the last of the other and optionally an
earlier site there. For a single against a single on a horizontal
rung use the [marked paths](MARKED.md#moves). A combined gap of
two uses its middle H flag. In a longer gap the first interior site
is known marked if the first advance is a barred two, and the last
if the last advance is barred. Otherwise use the even moves of
[S82](BILATERAL.md#drawing-lemma-for-two-grouped-arms). Reflect
the roles as needed, adding twice the actual guaranteed gain. Each
move shortens both lists. The moves survive increasing any long
gap by an even amount.

At a label boundary keep at most two pending advances per side.
Take the greatest balance at each key. A successor supplying every
record of a previously certified state with at least its balance
and ray promises can use all that state's continuations. This
reduces induction on arbitrary finite lists to the closure test
below. There are four openings and 38 possible continuations per
noninitial state, using the primitive labels before weakening marks.

| Certificate | States including root | Closed transitions |
|---|---:|---:|
| [Forward](check_matched_edges.py) | 850 | 32,266 |
| [Independent replay](replay_matched_edges.py) | 588 | 22,310 |

The forward check clips each balance \(v\) above at \(2+(v\bmod2)\)
and discards below −10. The replay works recursively in signed gap
coordinates, includes the weaker masks, clips above 1 and discards
below −12. It rechecks all transitions on its final family. Every
noninitial successor has some balance at least −1, which suffices
since scores are integers. Close with any pending sites in the inner
arc as in S88. No counted edge is reused between moves. Only a
contact across a unit cap can be covalent. Delete the padding.
This proves the lemma.

### Counting compatible pairs of marked units

Fix one orientation and abbreviate \(q=q_i\). Use the actual types
before any mark is ignored. Let \(r,s\) count marked units on X and
Y. There are \(v=2r-q,\ w=2s-q\) units with **one** mark, and
\(q-r,q-s\) with **two** marks. Let \(c,d\) be the counts of type
5 on X and Y, and \(e,h\) the counts of type 6 on X and Y.
Thus \(c+e\le v,\ d+h\le w\).

There is an additional restriction
\[
                         c+d+h\le s,\qquad d+c+e\le r.              \tag{2}
\]
To see the first, write forward coordinates for the X reading.
An X of type 5 starts at \(j\) with selected Y at \(j-1\).
There is **no** selected Y at \(j+1\), since that would mark
the second X at \(j+2\). Hence \(j-1\) is first in its backward
Y cluster and its incoming gap is long. Its mark comes from \(j\).
Different such X units give different marked Y units, all of type
3, 4 or 8. None is counted by \(d+h\). Interchange X and Y
for the other inequality.

Over the full product of units the extra charge available before
openings and drops is at least
\[
 rs+(q-r)(q-s)-ch-de = (q^2+vw)/2-ch-de .
\]
We show this is at least \(7q^2/16\).

* If \(c\le v/2,\ d\le w/2\), the loss is at most
  \(c(w-d)+d(v-c)\le vw/2\). The last expression before the
  inequality is nondecreasing in both variables in this rectangle.
* If \(c\ge v/2\), use (2) and \(e\le v-c\). Then
  \[
  \begin{aligned}
  ch+de &\le c((q+w)/2-c-d)+d(v-c)\\
        &=c(q/2-c)+cw/2+d(v-2c)\\
        &\le q^2/16+vw/2.
  \end{aligned}
  \]
  The case \(d\ge w/2\) follows by interchanging arms.

This proves the claimed bound even at \(q=0\).

### Removing openings and overlaps

Take the first site of each unit in its reading as representative.
Use the [product cuts](BILATERAL.md#units-cuts-and-weights) of the
\(a+b\) representatives. At each cut match all X units of the next
\(b\) representatives to all Y units of the complementary arc in
reverse order. The numbers agree. Every X and Y pair occurs once.
On each arm we take consecutive units, hence all noninitial gaps
are the ones in the table.

As in [S85](UNIT_SWITCH.md#symmetric-cuts-with-endpoint-charges),
drop the last match if its inward distance between representatives
is at most the sum of extensions. Only that match can overlap.
We do not claim the extra charge at any opening or dropped pair.

For **any** subsets of \(R,S\) units respectively at most \(R+S\)
of their product pairs are openings. Indeed a nonempty cut opens
at the next X and the last preceding Y. As the cut goes around,
these coordinates advance once through their respective lists in
cyclic order. Keep only openings in the specified product. Between
successive retained pairs at least one coordinate changes since
no pair occurs twice. There are at most \(R\) changes of the first
and \(S\) of the second, with a single retained pair immediate.

At most \(\min(R,S)\) product pairs are dropped. At distance one
the Y representative is one step ahead of the X representative.
At distance three a drop needs both doubles and the Y double again
contains the site one step ahead of the X representative. Thus at
most one Y unit can overlap a given X. Likewise at most one X can
overlap a given Y.

Apply these two bounds first to all marked units and then to units
with two marks. Each application loses at most \(3(R+S)/2\).
Their sum is at most \(3q\), since \(r+(q-r)=s+(q-s)=q\).
Hence the total extra charge on retained nonopening matches is at
least \(7q^2/16-3q\), and also nonnegative.

The basic price sums to \(NL+2ab\). A dropped pair with one double
has two backbone adjacencies and costs four half contacts. With
two doubles it has three and costs six. A remaining unit cap costs
two and uses an edge of its own pair. These deductions total at
most \(2u\) by uniqueness in the product. Rounding costs at most
\(a+b\). Average the two orientations and use
\(q_1^2+q_2^2\ge u^2/2\) to prove (1).

## 2. Earlier comparisons on the same selection

For either naming order the symmetric construction retains all
[S88](COUPLED_MARKS.md) and [S90](FLAG_PAIRS.md) symmetric
bonuses separately. A marked singleton against any marked unit
earns two. At an S90 flag the Y entry is long and marked, so
it is of type 3, 4 or 8. The marked X unit it faces therefore
always qualifies for at least one. We take the maximum of these
lower bounds, without adding their bonuses.

For \(a\ge b\) set \(k=2b-L\). Take every other X of each
cluster starting at the first in the original forward order.
This fixed set \(K\) has \(a\) spaced centers. Let \(p\) count
backbone edges from \(K\) to selected Y. Then
\[
 p\le\min(u,L),\qquad u\le\min(p+2x,N+2y).
\]
For the two S90 readings let \(f_i\) count marked runs whose
final Y is immediately before a following plain X center. Use
\(f_i=0\) at \(a=b\). Each such event identifies a distinct
oriented HH edge. Thus \(f_1+f_2\le u\) and
\(0\le f_i\le\min(a-b,b)\). Set
\[
\begin{aligned}
 r_i&=(\min(x,b)-k-f_i)_+,\qquad l_i=(k-f_i)_+,\\
 R&=r_1r_2+l_1l_2+f_1 f_2,\qquad h(t)=(t-x)_+(t-3)_+,\\
 B(p)&=h(\lfloor p/2\rfloor)+h(\lceil p/2\rceil),\\
 H&=NL+2ab-(a+b),\qquad D_0=2a(L+2b)-4b^2-2a .
\end{aligned}
\]
The inequalities from [S85](UNIT_SWITCH.md), S88,
[S89](SWITCH_ENDS.md) and S90 used below are
\[
 \begin{aligned}
 2aV &\ge 2aL-2b^2+k^2-2p,\\
 4aV &\ge D_0-4p,\\
 4aV &\ge D_0+R-4u-2x,\\
 2(a+b)V &\ge H-2u+\max\{B(p),\tfrac12\sum f_i(f_i-3)_+\}.
                                                               \tag{3}
 \end{aligned}
\]
For the first line the end edge count in S85 is exactly bounded
by \(p\) per supplying direction, as noted in S88.

## 3. Finite arithmetic

Every contact uses both index parities. An H has at most two
available lattice edges besides the backbone, plus a third at a
free end. Thus \(\mathrm{OPT}\le U=2m+1+[M>m]\). For \(m\le16\)
apply S16. For the ordinary comparison take the first \(m\)
minority sites and \(n=m+[M>m]\) majority sites. For the surplus
comparison instead take \(n=\lceil1227m/1000\rceil+8-[m\ge67]\).
The surplus conclusion implies every ordinary claim against OPT.

Test ordinary \(17\le m<256\) and surplus \(17\le m<320\).
Let \(t\) be one less than the ceiling of the largest required
ordinary score using \(U\), considering the additive bound and
the first three rows of the table when applicable. For surplus
put \(t=\lfloor(3m+2)/4\rfloor=\lceil3(m+1)/4\rceil-1\).
Choose names giving \(a\ge b\), preferring smaller \(N\) at equality.

Suppose \(V\le t\). For each inventory define
\[
 J=H-2(a+b)t,\quad D=D_0-4at,\quad Q=2aL-2b^2+k^2-2at.
\]
By (1) and (3) we must have
\[
\begin{aligned}
 7u^2-224u+64J&\le0,\\
 \max(0,\lceil D/4\rceil,\lceil Q/2\rceil)&\le p\le\min(u,L),\\
 J+B(p)&\le2u,\\
 2J+\sum f_i(f_i-3)_+&\le4u,\qquad D+R\le4u+2x .                 \tag{4}
\end{aligned}
\]

The [first check](check_matched_counts.py) enumerates all unit
counts in the two naming orders where allowed. The quadratic
excludes \(J>28\) and otherwise gives
\[
 u\le\left\lfloor\frac{112+\sqrt{112^2-448J}}7\right\rfloor.
\]
Intersect with the incidence bounds. Decrease \(p\) from its upper
bound until the first three comparisons permit it, allowing the
largest \(u\) still possible under \(u\le p+2x\). A smaller \(p\)
cannot increase this allowance. Check the flag inequalities for
every unordered pair at the resulting upper bound on \(u\).

The [second check](replay_matched_counts.py) starts from the two
double counts and loops directly over \(u\) in descending order.
It evaluates the quadratic without roots. At fixed \(u\) use the
smallest permitted \(p\) since \(B(p)\) is nondecreasing. For the
largest \(u\) surviving, try every ordered flag pair. A smaller
\(u\) can only tighten the flag inequalities and the flag sum cap.

| Check | Inventories | Flag pairs tested |
|---|---:|---:|
| First | 5,646,474 | 926,006 |
| Second | 6,310,226 | 1,805,701 |

No tuple satisfies (4). This proves the finite claims.

## 4. Arbitrarily large inputs

Normalize all counts and scores by \(m\), keeping the same symbols.
Write \(z=1/m\). Seek a normalized score strictly exceeding \(R_0\).

| Case | Selections | \(R_0\) |
|---|---|---|
| Ordinary, \(m\ge256\) | \(N=1+iz,\ L=1+jz,\ (i,j)=(0,0),(1,0),(0,1)\) | \(34601(N+L+z)/100000-11z/10\) |
| Surplus, \(m\ge320\) | \(L=1,\ 1.227+7z\le N\le1.227+8z\) | \(3/4+z/2\) |

Use \(a\ge b\) for ordinary inputs. For the surplus calculation
name the majority X, using just (1) when \(a<b\). The solver also
tries both directions of the symmetric product, so interchanging
the names has no effect on this bound. An integer score strictly
above \(3m/4+1/2\) is at least \(3(m+1)/4\).

### Elementary cases

Put \(s=2b=L+k,\ t=2R_0+z,\ P=2NL-ts,\ D=t-s\).
By the constant bound in Section 1 the symmetric comparison,
doubled and with its target subtracted, is at least
\[
                         P-2Da-56z^2 .
\]
Here \(t\le1.385\) in the ordinary case and \(t=1.5+2z\) for
surplus. Then
\[
 P-sD-56z^2=(s-t)^2+2NL-t^2-56z^2>0
\]
using \(NL\ge1\) or \(NL\ge1.227\) respectively. This settles
\(D\le0,\ a\ge b\) and \(D\ge0,\ a\le b\). In the surplus case
\(a<b,\ D<0\), use \(2a\ge N\) and \(N<t,\ s\le2\), giving
\[
 P-2Da-56z^2\ge N(2-t+s)-ts-56z^2
 \ge1.227(2.5-2z)-3-4z-56z^2>0 .
\]
For \(D>0,\ a\ge b,\ x>b\), use \(2a<2N-s\). The bound
\(P-D(2N-s)-56z^2=2N(L-t+s)-s^2-56z^2\) is concave in
\(L\le s\le t\). At \(s=t\) use the preceding square.
At \(s=L\) it is positive by \(N\ge1,\ 1\le L\le257/256\)
in the ordinary case and \(N\ge1.227,\ L=1\) for surplus,
with the corresponding upper bounds on \(t,z\).

### Combining a directional and a symmetric score

There remain \(D>0,\ a\ge b,\ x\le b\). Set
\(f=(f_1+f_2)/2,\ g=(f_1-f_2)/2\), so \(|g|\le f\).
Choose the following rational constants.

| Case | \(h\) | \(w\) | \(c\) | \(J'\) |
|---|---:|---:|---:|---:|
| Ordinary | 0.075 | 0.047 | 76 | 3 |
| Surplus | 0.15 | 0 | 48 | 2 |

With \(\lambda=cz\in[0,1]\), weight the bonus of (1) by
\(\lambda\) and the flag bonus of (3) by \(1-\lambda\). This is
valid because the score is at least each lower bound. Dropping
positive-part truncations only decreases the resulting estimate.
The doubled symmetric difference is at least
\[
 P-2Da-4uz+2\lambda(7u^2/64-3uz/2)
            +2(1-\lambda)(f^2+g^2-3fz).
\]
For any real \(r\) and \(h\ge0\),
\((r-g)_+(r+g)_+\ge2hr-h^2-g^2\) by completing the square if
\(r\ge|g|\), and by nonpositivity of the right side otherwise.
Apply it to \(r=x-k-f\) with \(h\), then \(r=k-f\) with \(w\).
When \(w=0\) omit the second product entirely. Include the last
term \(f_1f_2=f^2-g^2\) of \(R\). In the restored directed
inequality of (3) the difference from its target is at least
\[
 2Ea-F-4uz-2(h+w)f+f^2-J'g^2,
 \quad
 \begin{aligned}
 E&=L+s-t+z-h>0,\\
 F&=s^2+2Nz-2h(N-k)+h^2-2wk+w^2 .
 \end{aligned}
\]
Multiply the symmetric difference by \(E\) and the directed one
by \(D\). The \(a\) terms cancel. The expression is affine in
\(g^2\in[0,f^2]\), so consider the two endpoints. In each case
the lower bound takes the form
\[
 T+A f^2-2B f+ z\left(\frac{7cE}{32}u^2-U' u\right)
\]
where
\[
 \begin{aligned}
 T&=PE-DF,\quad B=3z(1-\lambda)E+(h+w)D,\\
 U'&=(4+3\lambda)E+4D,\\
 A&\in\{2(1-\lambda)E+D,\quad 4(1-\lambda)E+(1-J')D\}.
 \end{aligned}
\]
For surplus, \(T\) is increasing in \(N\), with slope
\(2LE-(2z-2h)D>0\), and the other coefficients are independent
of \(N\). Use the lower endpoint there. Completing the two squares
gives strict positivity provided
\[
 A>0,\qquad 7cE(AT-B^2)-8zA(U')^2>0 .                           \tag{5}
\]
Thus at least one of the original scores beats the target.

### Exact sign certificates

Check (5) on \(0\le k\le9/16\), \(0\le z\le1/256\) in the
three ordinary cases and \(0\le z\le1/320\) for surplus. This
covers \(D>0\) since \(k<t-L\). The degree in each variable
is at most seven, including the term \(zA(U')^2\).

* [The forward check](check_matched_counts.py) interpolates at
  eight equally spaced points including endpoints along each
  axis. Convert each Lagrange polynomial to the degree-seven
  Bernstein basis on the interval, using
  \(\binom ji/\binom7i\) as the coefficient of basis element
  \(j\) for the monomial of degree \(i\) in local coordinates.
  Each row may be scaled by a positive integer. Strict positivity
  of every tensor coefficient implies positivity on the box
  because the basis is nonnegative and sums to one. Otherwise
  bisect both axes. The four cases visit 17, 21, 13 and 9 boxes.
* [The replay](replay_matched_counts.py) reconstructs the two
  score differences before eliminating \(a\). Use the determinant
  of their values at \(a=0,1\) to cancel \(a\). Indeed if the
  undoubled symmetric score difference is \(S_0-Da\) and the
  directed one \(T_0+2Ea\), the determinant is \(2ES_0+DT_0\).
  Evaluate at zero and at positive and negative unit values of
  each variable \(f,u\) in turn, with \(g=0\) or \(g=f\). This
  recovers the quadratic coefficients without the formulas for
  \(A,B,U'\). Divide the two \(u\) coefficients by their common
  factor \(z\) and check positivity of both quadratic coefficients
  and the cleared minimum. For interpolation use nodes
  \(\pm1/8,\pm3/8,\pm5/8,\pm7/8\) in coordinates centered at the
  box midpoint in units of half-width. The nodes have \(z>0\).
  The expressions after exact cancellation are polynomials that
  also extend to zero. Accept when the central constant exceeds
  the sum of absolute values of the other power coefficients,
  bisecting otherwise. The box counts are 161, 217, 149 and 149.

Both checks use scaled integers with exact rational basis
conversions. This completes the continuous comparison. For
\(m\ge256\), divide the ordinary score guarantee using \(U\) by
\(U\ge2m+1\). The resulting coefficient
\(0.34601-1.1/(2m+1)\) exceeds 0.343, and reaches 0.345, 0.3459
and 0.346 at the stated sufficient thresholds. A prior early return
at three eighths of a valid upper bound already proves every claim
against OPT.

## 5. Construction and validation

[matched_edges.py](matched_edges.py) tries both symmetric readings
and draws the best certified cuts with the S88 scheduler. It also
tries S90's directed restoration on the same selection. In the
finite ranges it includes S89 on the fixed spaced centers and
invokes S85's interval optimizer if the scores have not reached
the requested lower bound. Every site remains in the word, and
the actual score counts only nonconsecutive H pairs. The shifts,
cuts and interval optimization take quadratic time, with a
bounded number of drawing states per feed. The combined solver
retains the previous candidates.

[The audit](audit_matched_edges.py) checks all 100 literal label
pairs against the primitive alphabet and recomputes incidences
and types from the indices. It checks the forced opposite long
entries, the product and exception counts, and matches the scores
to physical walks. It covers 4,580 ordered selections, 32,320 cuts,
17,373 oriented incidences and 1,290 incompatible product pairs.
It sees 105,503 matches earning a bonus and 183,483 extra half
contacts over all the cuts. Across 10,353 explicitly checked walks
including threshold examples it counts 67,238 actual contacts.
The full solver passed all 65,520 words of lengths 4 through 15
against exact optima. The smallest observed positive-optimum
ratio was one half. These tests supplement the general proof.
Formal verification and external review remain pending.

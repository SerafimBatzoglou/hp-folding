# Earning a contact at any odd position inside a gap

**S114 theorem.** On the ordinary four-neighbor square lattice, fold a
finite linear HP word by an injective unit-step walk with both ends
free. Count nonconsecutive adjacent H pairs. Write \(m\) for the
smaller H count by index parity. The following input tests guarantee
**three eighths of optimum with no subtraction** by the deterministic
polynomial algorithm [solve.best](solve.py).

* Read the H sites circularly, retaining their original index parities.
  A run of one parity is eligible if it contains an H with no immediate
  H neighbor in the linear word. Let \(R\) be the smaller of the two
  counts of eligible runs.
* Within each parity, group the sites at spacing two into disjoint
  doubles, leaving a singleton first in each odd cluster. Each double
  or singleton is one unit. Let X be the parity with **more units**.
  Ties may use either. Let \(F\) count the gaps of exactly four steps
  between successive X sites in their linear list, before grouping.
* Put \(c=5\) without consecutive H's and \(c=10\) otherwise.

Either of these tests suffices.
\[
\begin{aligned}
 &R\ge m/5+F/7+c,                                                 \tag{1}\\
 &F\le3m/10,\qquad R\ge(\sqrt{65}-1)m/32+c .                     \tag{2}
\end{aligned}
\]
In particular if \(F=0\) the coefficient is **one fifth**. There may
be any number of two-step gaps on either parity. No HPPH occurrences
are required. For example with \(m=420\), no HH and \(F=0\), 89 runs
per parity suffice. [S105](INSERTS.md) required 105 in its run test.
All earlier sufficient conditions, including [S112](THREE_GAP.md),
remain available. The universal three-eighths problem remains open.

Here is a more general test for \(m>0\). Take
\(\rho=(R-c)/m,\ \phi=F/m,\ v_+=\max(0,v)\).
It suffices that \(\rho\ge1/4\), or that \(1/5\le\rho<1/4\) and
\[
\begin{aligned}
 4\rho^2+\rho(1-2\rho-\phi)_+&\ge1/4,\\
 4\rho^2+\rho/4+(1/2-\rho)(1-3\rho-2\phi)_+/3&\ge1/4.             \tag{3}
\end{aligned}
\]
When \(m=0\), the optimum vanishes by checkerboard parity.

## 1. Drawing rule

Use the base matches and reversed insertions of
[S105](INSERTS.md#1-a-rule-for-repeated-changes-of-orientation),
padding by four or five P's to even length. A base match pairs a
forward X unit \(g\) and a backward Y unit \(t\). Its price is
\(2+|g||t|\) half contacts. Reversed matches use one site per arm
and cost four half contacts at the start of a reversed block and
two thereafter. A lone reversed match as the entire list costs
three. At changes both advances are odd and at least three.
In the same base orientation entries are even, at least four into
a singleton and at least two into a double.

**New mark.** At a base match immediately following another base match,
let \(d,e\) be the advances from the old last sites to the new first
sites on X,Y respectively. Require \(d\ge6\) and an H at an odd
step \(z\) into the Y advance with \(3\le z\le e-3\). The next match
if present must be a base match. Add one half contact in either case.

1. Y is a double. X can be either size.
2. Y is a singleton. X is also a singleton. The preceding base
   match itself immediately followed another base match, used an
   X singleton, and had X entry at least six or Y entry exactly two.

Retain the [S112 mark](THREE_GAP.md#1-three-paths) elsewhere, using
at most one mark per match. Give priority to the new mark. Its next
entry condition is weaker. In particular an old mark with \(d\ge6\)
can always be treated as new. The total price \(W\) is drawable for
at least \(\lfloor W/2\rfloor\) contacts less the two unit-cap costs.

### Paths for the new mark

Use the S83 interface with X on the left. Write \(h\) for the H at
step \(z\), \(x\) for the last site reached on X, and \(y_1\) and
optionally \(y_2\) for the partners on Y. We describe the actual
moves used by the scheduling induction. They can span several pending
advances. In the moves \(d\) is the entire X advance and \(e\) the
advance to \(y_1\). Both are even and \(d\ge6\). A second partner
is exactly two steps farther. See [spaced_gap.routes](spaced_gap.py).

For a vertical rise of four on the right arm starting at \((1,0)\)
use the following path, filling segments by unit steps. Set
\(a=(z-1)/2,\ b=(e-z-3)/2\).
\[
 (1,0),(1+a,0),(1+a,1),(1,1),(1,2),
           (1+b,2),(1+b,3),(1,3),(1,4).
\]
It needs the right ray on row zero. The site at step \(z\) is
\((1,1)\) and touches the old Y. For the **backward** version
substitute \(e-z\) for \(z\), reverse traversal and reflect heights
by \(j\mapsto4-j\). It avoids the starting ray, may spend the
final right ray, and places \(h\) at \((1,3)\) touching \(y_1\).

* **One partner.** From horizontal ends \((0,0),(1,0)\) use
  the forward rise if the right ray is free, otherwise the backward
  rise. X follows
  \[
    (0,0),(0,1),(-t,1),(-t,2),(0,2),(0,4),\qquad t=(d-4)/2 .
  \]
  From vertical ends \((0,0),(0,1)\) use the backward rise translated
  by \((-1,1)\) and take X along
  \[
    (0,0),(-t,0),(-t,1),(-1,1),(-1,5).
  \]
  In either case \(x\) touches \(y_1\), giving two contacts with
  the one at \(h\). The output is horizontal, the left ray clear,
  and the right ray clear in the forward case.
* **Two partners, vertical output.** In either starting position use
  the backward rise with the same X path. From \(y_1\) take one step
  up and one left to \(y_2\). Count \(h,y_1\) and both partners
  against \(x\), giving three contacts. The two negative rays at
  the top are free.
* **Two partners, horizontal output.** Start horizontally. For
  \(z=3\) use the S112 flat path. Otherwise put
  \(t=(d-6)/2,\ a=1+(z-5)/2,\ b=(e-z+3)/2\). Use
  \[
  \begin{aligned}
   X:\ & (0,0),(0,1),(-t,1),(-t,2),(0,2),(0,5),(1,5),\\
   Y:\ & (1,0),(1,1),(a,1),(a,2),(1,2),(1,4),(2,4),\\
       & (2,3),(b,3),(b,4),(3,4),(3,5),(2,5).
  \end{aligned}
  \]
  Now \(h=(2,4)\) touches \(y_1=(3,4)\) and \(y_2=(2,5)\).
  The site \(x=(1,5)\) touches \(y_2\). Both rays may be spent.

These paths are simple. The two detours in a rise occupy separate
pairs of rows, including when one has length zero. In the flat
construction \(a\ge1,b\ge3\), and the final Y loop lies to the right
of the ascent at column one. X stays strictly to the left of Y on
each common row. At a vertical start the only new vertices on the
two occupied levels are on the free left rays. The formulas give
lengths \(d,e\) or \(d,e+2\). Every same-arm contact spans at least
three steps. As in S105, cross-arm contacts can be covalent only
at unit caps. Every new contact contains a newly traversed site.

### Finite induction for all lists

Use [S112 Section 2](THREE_GAP.md#2-verification-for-arbitrary-lists).
The X alphabet now also distinguishes an advance of at least six.
On Y distinguish two marks, the S112 mark with an H three steps
in, and the general mark with an H at some allowed odd offset.
Both encode a lower bound of six. Only an actual advance marked
as the **first pending advance** on Y enables the corresponding
moves. One can aggregate further Y advances before reaching the
first partner. This leaves \(z\) unchanged and can only increase
\(e-z\). The X advance may be any nonempty pending prefix of even
total at least six for the new moves. The second partner if used
must be at a literal two. The old marked move still needs just four
on X and uses two partners.

The extra finite memory records the next-match restriction and
whether a new singleton mark would be allowed. At continuation,
subtract the price, append the advances, close under moves and
retain at most two pending advances on each arm. At a switch require
that a physical move occurred in the previous block, absorbing
pending advances into the new odd gaps. The opening choices are
unchanged. In the balance, each realized contact counts twice.
The ordinary price of the first reversed match remains four in
the induction, allowing a balance of \(-2\) only for a lone
reversed opening. Every other nonempty prefix has a balance of
at least \(-1\) in some record. This proves the stated floor after
the adjustment of the lone reversed match.

[The forward check](check_spaced_gap.py) uses the S112 closure
with the extra moves. It discards balances below \(-16\) and caps
above at \(2+(v\bmod2)\) for balance \(v\). The general mark is
encoded as 8 and converted to 6 for length calculations. The tests
on the smallest split \(3+3\) suffice by the explicit paths for
all permitted \(z\). [The independent replay](replay_spaced_gap.py)
uses seven modes, negative Y labels, a separate table for ordinary
moves, recursive closure and explicit ray weakenings. It drops below
\(-12\) and caps above at 1. Both checks use the S83 covering order
with equal memory. Discarding witnesses and reducing their balances
can only weaken a guarantee. The replay rechecks closure of the final
family.

| Check | States including root | Transitions | General marked feeds |
|---|---:|---:|---:|
| Forward | 1,645 | 25,256 | 3,993 |
| Replay, final family | 883 | 13,244 | 2,038 |

[The solver](spaced_gap.py) tests both parities and both readings.
It tabulates the first H at odd distance at least three, which
suffices since every later choice leaves a smaller final distance.
The scans and the number of cuts are linear apiece. It realizes the
best certified list by [swing.schedule](swing.py) with the extra
moves. Its ordinary moves and marks include all earlier S112 choices.
The procedure is polynomial and needs no stored certificate.

## 2. A product over outgoing gaps

Use the forward X and backward Y readings. Write \(N,L\) for the site
counts, \(a,b\) for their unit counts, \(a\ge b\), \(x=N-a\)
for the X double count and \(k=2b-L\) for the Y singleton count.
Write \(p,q\) for the eligible X,Y run counts and \(Z\) for the sum
of the pairwise minima of their positive isolated-site totals. Let
\(u\) count backbone HH edges, \(j=2+[u>0]\) and set
\[
 \begin{aligned}
 A(q)&=(N-2x-F-2q)_+,\qquad B(q)=(N-3x-2F-3q)_+,\\
 G(p,q)&=(p-k)_+A(q)+\min(p,k)B(q).
 \end{aligned}
\]
We only need \(m>100\). Let \(V_*\) be the larger of two and the
highest certified integer score of a cut. Then
\[
 (2V_*+1)(a+b)\ge NL+2ab-2u+2pq+2Z+G(p,q)-j(a+b).               \tag{4}
\]

Apply [the S105 product](INSERTS.md#2-an-extra-product-of-runs).
Before deleting overlaps, every base pair \((g,t)\) of X and Y
units occurs once. Each unit has an outgoing list of isolated sites
of the opposite parity. Exactly \(q\) X lists and \(p\) Y lists
are nonempty. A nonempty outgoing list on \(t\) supplies an H at
an odd distance at least three from its last site and at least
three from the first site of the next Y unit \(t'\). Isolation
gives both distances, even when a double extends from its first
site. The new mark is placed at the **successor** of \((g,t)\).

* Write \(g_0,g,g'\) for consecutive X units. If \(t'\) is a double,
  require the entry to \(g'\) to be at least six and the outgoing
  X lists at \(g,g'\) empty. There are at most \(x\) entries of
  length two, since each enters a double, and at most \(F\)
  entries of length four. Padding introduces no such gaps.
  Thus at least \(a-x-F-2q=A(q)\) choices remain when positive.
  The empty lists rule out insertions before and immediately after
  the marked pair.
* If \(t'\) is single, require both \(g,g'\) single, both entries
  at least six, and all three X lists at \(g_0,g,g'\) empty.
  Singleton entries are automatically at least four. We exclude
  at most \(2x\) choices for the two sizes, \(2F\) for the two
  distances and \(3q\) for the three lists. This gives \(B(q)\).
  The empty list at \(g_0\) also makes the preceding X entry usable
  under the singleton rule.

At most \(k\) of these \(p\) Y gaps have a singleton successor.
Since \(A(q)\ge B(q)\), the number before end losses is at least
\(G(p,q)\). Lose at most the first and last base pairs as sources
in each cut, allowing for the preceding and following matches.
An overlap can delete the last base pair and thus cost one more
source, its predecessor. This requires an HH edge. Moving a reversed
block to the opening of another cut as in S105 affects no interior
requirement. Distinct retained sources give distinct marks. The
ordinary prices, the reversed blocks, and the losses from unit caps
and deleted overlaps are already accounted for by S105. This proves
(4).

## 3. From the product to three eighths

If \(R\ge m/4+2[u>0]\), S105 applies. This includes \(\rho\ge1/4\)
and all cases with \(m\le100,\ \rho\ge1/5\). Suppose now that
\(m>100,\ R<m/4+2[u>0]\) and (3) holds with
\(1/5\le\rho<1/4\). Put \(r=\rho m=R-c\).

Assume failure. The insertion candidate was tried, since earlier
exits already give three eighths. The degree bound is \(2m+2\),
so \(V_*<\lceil 3(2m+2)/8\rceil\), whence \(2V_*+1\le1.5m+2\)
by the four residues of \(m\). Define
\(D=NL+2ab-1.5m(a+b)\). By (4),
\[
 D+2pq+2Z+G(p,q)\le(2+j)(a+b)+2u.                              \tag{5}
\]

Always \(Z\ge pq\). Without HH, \(p=q=R\) and
\(Z\ge pq+m-R\), by the residual run argument of
[S105 Section 3](INSERTS.md#3-from-the-product-to-three-eighths).
We have
\[
 4pq+G(p,q)\ \ge\ 4r^2+G(r,r)+5rc+c^2.                        \tag{6}
\]
Indeed, at fixed \(p\) increasing \(q\) by one costs at most
\(3p\) in \(G\). At fixed \(q\) increasing \(p\) cannot decrease
\(G\). Start at \(r,r\), raise \(p\) to \(p\ge r+c\), then raise
\(q\) to \(q\ge r+c\). The gain is at least \(4rc+(r+c)c\).

### Reducing the counts to a triangle

Since \(a\ge b\) and \(m=\min(N,L)\), we have \(b\le m\).
Write
\[
 A_0=N-m,\quad B_0=L-m,\quad \lambda=(a-m)_+,\quad
 a_0=a-\lambda=m-X,\quad K=2b-m .
\]
Thus \(0\le\lambda\le A_0,\ m/2\le b\le a_0\le m\).
We have \(x=X+A_0-\lambda,\ k=K-B_0\). Define \(D_0\) by
substituting \(m,m,a_0,b\) for \(N,L,a,b\) in \(D\), and use the
same substitution in \(G\) to give \(G_0\), keeping \(F\) fixed.
Then
\[
 \begin{aligned}
 D&\ge D_0+m(A_0+B_0)-m\lambda/2,\\
 G(r,r)&\ge G_0(r,r)-2r(A_0-\lambda).
 \end{aligned}
\]
For the first, \(2b-1.5m\ge-m/2\). For the second, increasing
\(k\) to \(K\) can only decrease the bonus as \(A(r)\ge B(r)\).
The expressions \(N-2x\) and \(N-3x\) are at least
\(m-2X-(A_0-\lambda)\) and \(m-3X-2(A_0-\lambda)\).
This proves the bounds. The combined surplus
\(mB_0+(m-2r)(A_0-\lambda)+m\lambda/2\) pays at least
\(2B_0+4(A_0-\lambda)+5\lambda\).

When \(u>0\), the spaced X centers in
[S105](INSERTS.md#3-from-the-product-to-three-eighths) give
\(u\le L-q+2x\). Each nonisolated Y can meet at most one
of these centers, and the omitted \(x\) X sites have at most two
neighbors each. Thus the surplus covers all the extra terms in
\(5(a+b)+2u\) beyond \(5(a_0+b)+2(m-R)+4X\).
Without HH it covers the extra \(4\lambda\) and we can subtract
\(2(m-R)\) for the residual run term.

Put \(z=X/m,\ \ell=K/m\), so \(0\le z\le1/2,\ 0\le\ell\le1-2z\).
On dividing the reduced right side by \(m\), we obtain upper bounds
\[
 T(\ell)=
 \begin{cases}
     4.5+2\ell & (u=0),\\
     9.1+2.5\ell & (u>0).
 \end{cases}
\]
Indeed without HH we have \(4+2\ell-4z+2R/m\) and \(R/m<1/4\).
With HH we have \(9.5+2.5\ell-z-2R/m\) and \(R/m\ge1/5\).

Expanding \(D_0/m^2=-1/4+z/2+\ell/4-z\ell\), let
\[
 \begin{aligned}
 f(z,\ell)={}&4\rho^2-1/4+z/2+\ell(1/4-z)\\
    &+(\rho-\ell)_+(1-2z-\phi-2\rho)_+\\
    &+\min(\rho,\ell)(1-3z-2\phi-3\rho)_+ .
 \end{aligned}
\]
Equations (5) and (6) now require
\[
             m f(z,\ell)+5\rho c+c^2/m\le T(\ell).             \tag{7}
\]

### Excluding the triangle

For \(z\ge1/4\), the affine part \(z/2+\ell(1/4-z)\) is
minimized at \(1-2z\) with value \(1/4-z+2z^2\ge1/8\).
For \(1/4-2.5/m\le z\le1/4\) it is at least \(1/8-1.25/m\).
Thus throughout these ranges
\[
 m f(z,\ell)\ge (4/25-1/4+1/8)m-1.25=0.035m-1.25>2.25 .
\]
Since \(5\rho c\ge c\) and \(T(1)-c\le1.6\), (7) is impossible.

For smaller \(z\) it suffices to consider \(\ell\le\rho\).
Indeed for \(\ell\ge\rho\) the slope of \(m f\) in \(\ell\)
is \(m(1/4-z)>2.5\), at least the slope of \(T\). On
\([0,\rho]\), \(T(\ell)\le c\), so \(f\ge0\) suffices because
\(c^2/m>0\). The function is affine in \(\ell\) there.

* At \(\ell=0\), \(z/2+\rho(1-2z-\phi-2\rho)_+\) is
  nondecreasing in \(z\), since \(1/2-2\rho\ge0\).
  The value at zero gives exactly the first test in (3).
* At \(\ell=\rho\) the variable part is
  \(z(1/2-\rho)+\rho(1-3z-2\phi-3\rho)_+\). Its slope before
  the bend is \(1/2-4\rho<0\), and afterwards positive. The
  minimum on the nonnegative half-line is at
  \(z=(1-3\rho-2\phi)_+/3\). This gives the second test in (3).

Both endpoints therefore exclude (7). This proves the general test.

### The two simpler thresholds

For (1), \(\phi\le7(\rho-1/5)\). For \(1/5\le\rho\le1/4\)
the first left side of (3) is at least \(2.4\rho-5\rho^2\),
greater than \(1/4\) at both endpoints and concave. The second
left side minus \(1/4\) is at least
\[
           (29/3)\rho^2-(77/20)\rho+23/60 .
\]
This vanishes at \(1/5\) and its derivative there is \(1/60>0\).
For (2) put \(\tau=(\sqrt{65}-1)/32>0.22\). The first left side
is at least \(2\rho^2+0.7\rho\), greater than \(1/4\) already at
0.22. The second is at least \(4\rho^2+\rho/4\), equal to \(1/4\)
at \(\tau\) and increasing. This proves both corollaries.

## 4. Reproduction

Run from SquareFold with assertions enabled.

~~~sh
python3 check_spaced_gap.py
python3 replay_spaced_gap.py
python3 check_spaced_counts.py
python3 audit_spaced_gap.py
python3 check_three_gap.py
python3 audit_three_gap.py
~~~

[The coordinate audit](audit_spaced_gap.py) checks 4,116 local
paths. It tests 8,054 words with both parities represented, including
all such words through length 12. Over 66,076 lists it finds 1,467
marks against Y doubles and 11,364 against Y singles under the new
rule, including 270 X doubles. It finds 61 strict improvements of a
best certified score for a fixed word and orientation over S112.
It checks the bonus and product lower bounds by independent counts.
For sampled lists it identifies every claimed contact by its indices,
checks for duplication and unit caps, and compares to the physical walk.
The new moves use offsets greater than three 1,254 times.

Sixteen further examples have \(m=300,420\), \(F=0,14\), equal
counts or a one-site surplus, with or without HH. All are exactly
at (1), have no HPPH, and are below the S105 run threshold.
The audit checks 510 literal walks and 15,519 contacts including
these examples. [The arithmetic stress test](check_spaced_counts.py)
checks 248,400 parameter pairs for the simple thresholds and 118,779
profiles against the integer comparison before reduction. These
tests supplement the algebraic proof. The S112 regression retains
its 581 walks and 19,174 contacts.

External review and formal verification remain pending.

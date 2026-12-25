# Splitting double centers and paying for adjacent H's

**S95.** Consider a finite linear HP word on the four-neighbor square
grid. The walk is injective with unit steps and both ends free. Only
nonconsecutive H pairs at grid distance one score. Write \(m\le M\)
for the two H counts by index parity, \(V\) for the score of
[solve.best](solve.py), and \(U=2m+1+[M>m]\). Each contact uses both
parities. Each H has capacity two plus one at an end. Taking the
smaller capacity gives \(\mathrm{OPT}\le U\) (the one-site word is
immediate).

**Theorem.** For every word the polynomial algorithm achieves
\[
 V\ge\max\{0.34627\,\mathrm{OPT}-1.5,\quad
           0.34622\,\mathrm{OPT}-1.081\}.
\]
The second estimate is [S94](INNER_TURN.md). Without consecutive H's
we obtain \(V\ge0.349975\,\mathrm{OPT}-1.5\).
If the larger parity has at least \(\lceil1.176m\rceil+5\) H's
with no immediate H neighbor, then \(V\ge3\,\mathrm{OPT}/8\).
This last assertion allows arbitrary consecutive H's elsewhere.

Some consequences **without subtraction**, in addition to earlier
guarantees, are as follows.

| Minimum \(m\) | All words | Words without HH |
|---:|---:|---:|
| 745 | | 34.9% |
| 9,497 | | 34.99% |
| 10,390 | 34.62% | |
| 28,997 | | 34.995% |
| 37,213 | 34.625% | |
| 74,304 | 34.626% | |

The unrestricted three-eighths conjecture remains open. The new
construction lets two positions of a matching request the same
double. We keep only one request and use an unsplit double at a
different shift to pay for the loss. A second argument relates
the cost of removing adjacent H's to the number of contacts available
when we keep them.

## 1. Matching units in two readings

As in [S83](SWING.md#1-the-drawing-theorem), pad by four or five
P's to an even circle. Select H sites with **no consecutive selected
sites**. Other sites of the word may be H and all sites are folded.
Call the parities X and Y. In forward order group the sites of each
parity into units. Inside each maximal cluster spaced two apart use
disjoint pairs, leaving a singleton first if the size is odd. Let
\(N,L\) be the X and Y site counts, \(a,b\) the unit counts,
\(x=N-a,\ y=L-b\) the double counts and \(k=2b-L\) the Y singleton
count. Use precisely these physical units in both readings, reversing
the order inside each double in the backward reading.

A nested list has its units in order \(g_1,\ldots,g_s,h_s,\ldots,h_1\)
from some cut. Use each selected site at most once and match opposite
parities \(g_i,h_i\). Charge \(2+|g_i||h_i|\) half contacts. Write \(H\)
for the largest charge allowed by the S83 interval search. It suffices
that within an arm and a constant orientation block each cluster at
spacing two contains at most one singleton. Taking whole units from one
reading on each arm has this property. Skipping whole units cannot
create a new spacing of two across them. A singleton last in a reversed cluster
is allowed by the same drawing lemma.

S83 realizes \(\lfloor H/2\rfloor\) or more contacts. The solver
can stop earlier once it has three eighths against an upper bound.
Throughout, assume such an early success has not occurred. We will
use the [product estimate of S83](SWING.md#2-two-lower-bounds-on-the-optimum-charge)
\[
                    (a+b)H\ \ge\ NL+2ab.                    \tag{1}
\]

Here is the new directed estimate. For \(a>b>0\), put
\(t=\lfloor x/2\rfloor\) and \(A=a+t\). Then
\[
\begin{aligned}
2AH &\ge 2A(L+2b)-4b^2+k^2-2tk\\
    &=4AL-L^2+2(a-L)k .                                     \tag{2}
\end{aligned}
\]

### Assigning ranks and choosing the doubles to split

In one reading take the units in physical order. A double has no
other selected site between its members. Temporarily replace each of
\(t\) chosen X doubles by **two successive X tokens**. Both refer to
the same physical unit. Other units each give one token.

Each row has \(A\) slots, one per X token. A plain X slot has rank
zero. The other slots come from balanced blocks with as many X as
Y tokens and at least as many X as Y in every prefix. Slot \(j\) in a
block has rank \(j\) starting at one, and carries its \(j\)-th X and
\(j\)-th Y. Thus the X precedes the Y in the token list. Adjacent
balanced blocks are allowed to restart their ranks.

**Splitting lemma.** We can choose the splits and the blocks so that
each split double has a distinct unsplit X double of rank at most
the rank of its second token.

**Proof.** First work without splitting. Rotate after a minimum
partial sum of X minus Y, then cancel each Y against the most recent
available X. There is a surviving X since \(a>b\). Start the row at
such a survivor. Equivalently scan backwards with a pending count
\(e\), initially zero. Each Y adds one, each X removes one if possible,
and otherwise is plain. The first X is plain and stays plain under
any splits since they can only lower the pending count at original
boundaries. A zero count at a boundary permits a cut there. Indeed
no cancellation crosses that boundary. Between plain tokens the
remaining blocks are balanced with nonnegative forward prefixes.

Make choices from right to left. Outside a double process single
tokens by the pending rule. At a double D do the following.

* If \(e=0\) or \(1\), leave D free to be split or kept. Cut
  immediately before it. In either choice the count exits at zero
  and the rank of D if kept, or its second token if split, is \(e\).
  For \(e=1\) the first token of a split is plain.
* For \(e\ge2\), tentatively split D. Continue left over Y and
  nonplain single X tokens up to the first other X double or the
  first single X that would be plain. Such a stop exists by the
  initial survivor.
  * If a double comes first, keep that earlier double whole and
    pair it with D, which stays split. Process the earlier double
    as one X. Either it is plain or it is earlier in the same
    block as D. No cut or plain token intervenes.
  * Otherwise let the stopping single be S and let \(p\) single
    X tokens lie strictly between S and D. Cut just before S.
    Leave D free with key \(p+2\). With D split, S is plain and
    the second copy of D has rank \(p+2\). If D is kept, one
    extra pending Y reaches S because no intervening X was plain.
    Now S takes rank one and D again has rank \(p+2\). The count
    exits at zero in both choices.

For the first case take \(e\) as the key. Each free choice leaves the
same pending count to its left, and the indicated cuts fix its key
independently of all other choices. Sort the free doubles by key and
pair smallest with largest, next smallest with next largest, and so
on. Split the larger member of each pair. Leave any unpaired middle
one whole. Together with the forced pairs this splits exactly
\(\lfloor x/2\rfloor\) doubles with the required distinct partners.
We call the unsplit member of a pair its sponsor. \(\square\)

### Alignments and accounting

Use the lemma independently on the two opposite readings. Align
their slots at all \(A\) cyclic shifts. In a column with at least
one positive rank, take the X of the smaller rank against the Y of
the larger. Resolve equal positive ranks by fixed row priority.
Ignore two plain slots.

In each positive block the X choices are an initial segment and
the Y choices a final segment. Indeed, once the row gives Y, its
next rank increases by one and the opposite rank increases by at
most one. The fixed tie rule preserves the comparison. Since the
\(j\)-th X precedes the \(j\)-th Y, these choices occur in physical
cyclic order on each row. If both copies of a split X are used,
retain the match with the larger Y, resolving ties arbitrarily.
Every retained X gives the entire physical unit. The order on each
row is preserved since the two tokens were adjacent in the original
token list.

Each resulting cyclic matching splits into at most two nested lists
on the original circle. For completeness, place one point per
physical unit in cyclic order, the same point in both readings.
Interpolate the correspondence by a decreasing homeomorphism of the
circle. Its lift minus the identity decreases by two turns per turn
and gives two fixed points. Neither is a matched point since partners
have opposite parity. The two open arcs are exchanged. For matches
starting on one arc, the ends lie on the other in reverse order. Each
list thus uses disjoint whole units and has charge at most \(H\).

Before resolving duplicate X uses, provisionally count \(2+|Y|\)
per match. Each of the two Y rows offers total charge \(L+2b\)
per shift. At a doubly positive column we lose one offer worth at
most four, or at most three with two singleton partners. As every
opposing pair of slots meets once, the provisional total is at least
\[
                    2A(L+2b)-4b^2+k^2 .
\]
An unsplit X double earns \(|Y|\) more than the provisional charge.
A split double used once earns at least its provisional charge.
If used twice, keeping the larger partner and restoring the entire
double costs two when the Y sizes agree and one when they differ.
Charge this cost to the second X token and the opposing Y slot.
At the shift where its sponsor meets that very slot, the sponsor
also supplies X by the rank inequality and tie rule. Its bonus pays
the cost in full for a Y double and leaves at most one unpaid for
a singleton. These payments are distinct since the sponsors are
distinct and each sponsor meets each opposing slot just once.
There are at most \(2tk\) unpaid units across both rows. With at
most \(2H\) charge per shift this proves (2).

## 2. Nonconsecutive selections

First take equal selected counts \(m\) on the two sides, trimming
either side if necessary. In this paragraph \(m\) may refer to the
smaller count of a selection. Assume \(m>0\), divide all counts by
\(m\), and put \(z=1/m\). Thus \(N=L=1,\ 0\le x,y\le1/2\).
Exchange names so \(a\ge b\). For \(T=1.39990\) at least one holds
by the exact checks in Section 5.
\[
\begin{split}
 &NL+2ab-T(a+b)\ge0,\\
 &a>b,\quad (2a+x)(2L-T)-L^2+2(a-L)k\ge0.                   \tag{3}
\end{split}
\]
The first gives \(H/m\ge T\) by (1), writing \(H\) here in original
half contacts. For the second the normalized \(2A\) is at least
\(2a+x-z\), so (2) gives \(H/m\ge T-z(2-T)/(2A)\).
Using \(A\ge1/2\) and losing at most half a contact in rounding,
\[
                        V\ge0.69995m-0.80005 .              \tag{4}
\]
This applies unless the solver already succeeded at three eighths.
For a whole word without HH use \(U\le2m+2\) to get the stated
additive result. Zero minority count gives optimum zero.

Now take \(m\) to be the original minority count. For \(m<64\)
the isolated majority hypothesis implies that of S83, since
\(1.176m+5\ge1.2m+3\). Otherwise select all minority H's and
\(\lceil1.176m\rceil+5\) isolated majority H's. These are mutually
nonconsecutive. In normalized units take
\[
  L=1,\qquad N_0=1.176+5z\le N\le N_0+z,\qquad
  0\le z\le1/64,\quad T=3/2+2z .
\]
The checks show that the product test in (3) is strictly positive
or, with the larger unit count first in one of the two orders,
\[
                 (2a+x-z)(2L-T)-L^2+2(a-L)k>0.              \tag{5}
\]
When exchanging sides take \(k\) on the new partner side. Both
values of \(2L-T\) are positive. At equality of the unit counts the
product test follows also from \(2NL>T^2\), by completing a square.
Hence the unnormalized \(H>1.5m+2\). This is sufficient since
\(2\lceil3(m+1)/4\rceil-1\le1.5m+2\) by the four residues of \(m\)
modulo four. Thus the integer score is at least \(3U/8\).

## 3. The cost of removing adjacent H's

Return to integer counts. Allow selected X,Y sites to be adjacent.
Use [S94's symmetric readings](INNER_TURN.md#1-one-extra-terminal-move),
with each arm now grouped singleton first **in its own direction**
as required by that construction. In the first reading X is forward
and Y backward, and in the second both reverse. Use coordinates in
the X direction. Mark both endpoints of each selected directed
backbone edge Y at \(p-1\) to X at \(p\). Write \(q\) for their
number, \(u\) for the total over both readings, \(G\) for the
S94 additional credit in a reading, \(\bar G\) for the mean.
By S94 (1)–(3), for \(V_*=\max(2,V)\),
\[
\begin{split}
  2(a+b)V_* &\ge NL+2ab-(a+b)-2u+\bar G,\\
  \bar G &\ge \max\{0,\ 7u^2/64-u,\ 2u-11\}.                \tag{6}
\end{split}
\]

Delete every selected X adjacent to a selected Y. Write \(h\) for
the number deleted, \(x'\) for the remaining X double count after
regrouping, and
\[
                       \Delta=x-x',\qquad E=h-\Delta/2 .
\]
The double count is a maximum number of disjoint spacing-two pairs,
so \(0\le\Delta\le h\). The new X unit count is
\(a'=a-h+\Delta\ge a-E\). The number of X slots in (2) becomes
\[
            A'=a'+\lfloor x'/2\rfloor\ge N-x/2-E-1/2.         \tag{7}
\]
At a fixed deletion count, each double lost in regrouping recovers
half a slot in this lower bound.

**Credit lemma.** The original selected sites satisfy
\[
            \bar G\ \ge\ \tfrac38\min\{E^2,9x^2/32\}
                           -\tfrac52 u .                    \tag{8}
\]

**Proof.** In one reading let \(r\) be the number of marked X units,
\(f=q-r\) the fully marked X doubles, and \(\lambda\) the number
of Y units with a marked first site and long incoming gap (types
3, 4, 8 of [S91](MATCHED_EDGES.md)). These Y sites are the first
sites of their backward clusters, hence spaced at least four apart.
Their marked X neighbors are in distinct units, so \(\lambda\le r\).
An edge from \(p-1\) to \(p\) contributes to \(\lambda\) exactly
when \(p+1\) is not a selected Y. A deleted X with one neighbor
therefore contributes one to the two \(q\)'s and one to the two
\(\lambda\)'s. One with two neighbors contributes two to the
\(q\)'s only. Moreover \(f\le\Delta\) in each reading, as we
can add the \(f\) disjoint deleted pairs to the remaining pairs.
Consequently for \(w=(q+r)/2+\lambda\),
\[
             \sum(q+\lambda)=2h,\qquad \sum w\ge2E.           \tag{9}
\]

Over the full product of X and Y units count one bonus for each
compatible marked pair and another for each pair of fully marked
doubles. [S91's compatible pair bound](MATCHED_EDGES.md#counting-compatible-pairs-of-marked-units)
gives at least \(7q^2/16\). These same credits include at least
\(\lambda r\), since a marked long Y entry is compatible with
every marked X. Set \(d_0=\min(r,(x-r)_+)\), with subscript plus
denoting positive part. There are at least \(d_0\) unmarked X doubles.
Use the [bonus table](matched_edges.py) for two further disjoint
products.

* Each type 3 Y receives a second credit on any \(d_0\) marked X's.
* Each type 4 or 8 Y receives one credit on any \(d_0\) unmarked
  X doubles.

S94 covers all these credits at overlaps. By the cyclic opening
count of [S91](MATCHED_EDGES.md#removing-openings-and-overlaps),
at most the sum of the subset sizes can be openings in any one
product. The first two products (marked and fully marked) thus lose
at most \(2q\) in total. The two further products lose at most
\(\lambda+2d_0\le3q\). Hence
\[
 G+5q\ \ge\ \max\{7q^2/16,\lambda r\}+\lambda d_0
                   \ \ge\ \tfrac38\min(w,3x/4)^2.             \tag{10}
\]

For the second inequality assume \(q>0\) and scale \(q\) to one,
scaling the other counts with it. Put \(d=\min(w,3x/4)\).
If \(d\le1\) the inequality is immediate. When \(x<2r\) and
\(d>1\), use \(\lambda\ge d-1\) and \(x-r\ge4d/3-1>0\).
Then \(7/16+(d-1)(4d/3-1)-3d^2/8\) is a positive quadratic
with negative discriminant.

When \(x\ge2r\), put \(p=\lambda r\). We have
\(\sqrt p\le r\le1\), and convexity in \(r\) gives
\[
  w=(1+r)/2+p/r\le\max\{1+p,\ (1+3\sqrt p)/2\}.
\]
The case \(p=0\) is direct. For the first endpoint,
\(\max(7/16,p)+p-3(1+p)^2/8\) is concave on each side of
\(7/16\) and positive at \(0,7/16,1\). For the second endpoint,
when \(p\le7/16\) the difference is
\((11-18\sqrt p+5p)/32\), decreasing in \(\sqrt p\) and still
positive at \(\sqrt p=2/3\). Above \(7/16\) the ratio
\(2p/(1+3\sqrt p)^2\) increases. This proves (10).

If either reading clips \(w\) at \(3x/4\), the mean of the two
squared truncated values is at least \(9x^2/32\). Otherwise it
is at least \(E^2\) by (9). Average (10) to get (8). \(\square\)

## 4. Combining the estimates on general words

For \(m\le4095\) the S94 bound suffices since
\(0.00005\,U\le0.4096<1.5-1.081\). Take \(m\ge4096\).
Skip the surplus range already proved at three eighths by
[S93](PRIOR_DOUBLE.md) or S94. Use the [ordinary solver selection](matched_edges.py)
of the first \(m\) minority and the first \(m+[M>m]\) majority
H's. Name the side with at least as many units X, so \(a\ge b\).
If \(a=b\), (6) gives
\[
 V_*\ge\frac{NL+2a^2-11}{4a}-\frac12
     \ge\sqrt{(m^2-11)/2}-\frac12>0.69254m-0.8 .
\]

For \(a>b\) use the [two directed rows of S93](PRIOR_DOUBLE.md#1-directed-score)
on the **original** selection. These order units by last site, with
no splitting, and flag a run when its final Y is one step before
the next plain X center. The two flag counts \(i,j\) are each at
most \(\min(b,a-b)\) and sum to at most \(u\), since flags use
distinct directed edges. Define
\[
\begin{split}
 R(s)={}&(k-i)_+(k-j)_++ij\\
 &+\min\{2(x-k-i)_+(x-k-j)_+,\,
          (s-k)_+\min((x-k-i)_+,(x-k-j)_+)/4\}.
\end{split}
\]
By S93 (1) and (3), since S94 retains the earlier credits,
\[
\begin{split}
 4aV_* &\ge 2a(2L+k)-(L+k)^2-2a-4u-2x+R(L),\\
 2\bar G &\ge\sum_{v=i,j} v\min(2v,x)-8(i+j).                \tag{11}
\end{split}
\]
Here \(R\) also depends on the fixed \(x,k,i,j\). Both readings
contribute even if \(i=j\).

Normalize all counts by \(m\), product credits by \(m^2\), keeping
the same symbols. Let
\[
 z=1/m,\quad Z=1/4096,\quad T=0.69254,\qquad
 a_0=1-x,\quad b_0=(1+k)/2 .
\]
Now \(1\le N,L\le1+z,\ a=N-x,\ b=(L+k)/2\). Suppose for a
contradiction that the normalized score \(V_*\le T-0.8z\).
Put
\[
 P=2T(a_0+b_0)-1-2a_0b_0,\quad
 C(t)=P+Z\big(t-0.6(a_0+b_0)\big)_+ .
\]
Then (6), (8), (11) imply all of
\[
\begin{aligned}
 0&\le C(2u),\\
 7u^2/64&\le C(3u),\\
 (3/8)\min(E^2,9x^2/32)&\le C(4.5u),\\
 \tfrac12\sum_{v=i,j}v\min(2v,x)&\le C(2u+4(i+j)),\\
 2a_0(2+k-2T)-(1+k)^2+R(1)&\le Z(2+4u-3.2a_0)_+.             \tag{12}
\end{aligned}
\]
Indeed \(2T(a+b)-NL-2ab\) increases when reducing \(N,L\)
to one at fixed \(x,k\). Its partial derivatives are
\(2T-L-2b\) and \(T-N-a\), both negative. The residual coefficient
of \(a+b\) is \(1-1.6=-0.6\) after rounding. For the last line,
first reduce \(L\) to one, decreasing the left side since
\(4a-2(L+k)\ge0\) and \(R\) is nondecreasing. Then reduce \(N\)
to one. On the right \(2a+2x-3.2a=2N-3.2a\le2-3.2a_0\).

Apply the clean construction after deletion. Necessarily
\[
 \begin{split}
 E&\ge a_0-b_0-Z/2,\qquad\text{or}\\
 4(1-T)(1-x/2-E-Z/2)&\le1+2(x+E)k .                         \tag{13}
 \end{split}
\]
Indeed if \(a'\le b\), (7) and \(a'\ge a-E\) give the first.
Otherwise the normalized clean charge is at most
\(2V_*+z\le2T\) by the S83 floor guarantee. By (2),
\(4A'(L-T)-L^2+2(a'-L)k\le0\). Reduce \(L\) to one first,
using \(4A'-2L-2k\ge0\) since \(A'\ge b\). Then bound \(a',A'\)
from below by \(1-x-E,\ 1-x/2-E-Z/2\) to obtain the second line.

Section 5 excludes (12) and (13) together. Hence in original units
\(V>0.69254m-0.8\) (the right side exceeds two).
The claimed additive loss follows from \(U\le2m+2\), since
\(0.8+0.69254<1.5\).

## 5. Exact checks and reproducibility

All decimal constants in the argument are terminating rationals.
The [first check](check_split_counts.py) and [independent arithmetic
replay](replay_split_counts.py) use integer arithmetic throughout.
A box can be discarded only by a sufficient test on its **whole**
closed extent. An unresolved box must subdivide or fail an assertion.
Run with Python assertions enabled.

### Selection sizes

In (3) the test polynomials are affine separately in \(x,y\), so
corner minima suffice. For (5) the first check substitutes \(N_0\)
at fixed \(x,y,z\). The product and forward tests increase with \(N\).
For the reverse directed test the derivative in \(N\) is
\(2(1-N-z)+4(b-a)\). When the reverse direction applies, \(b>a\)
throughout the increase to the actual \(N\). Thus one may subtract
\(2z(N_0+2z-1)\) from the reverse test at \(N_0\). A direction is
omitted only when the strict unit count comparison cannot hold in
the box. Equal counts were treated in Section 2.

The resulting polynomials have total degree at most two. For a box
of side \(w\), multilinear interpolation from the corners overstates
a pure square by at most \(w^2/4\). Subtract this times the sum of
positive square coefficients from each corner minimum. The script
extracts those coefficients by second differences. The replay instead
checks the same winning test at both endpoints of \(N\). The reverse
test is concave in \(N\) and the other tests are affine. It converts
samples at the two endpoints and midpoint of each box axis into
quadratic Bernstein coefficients, replacing the middle value by
\(2p(1/2)-(p(0)+p(1))/2\) in local coordinates. The polynomial is a
convex combination of the coefficients. All divisions in this
conversion are exact.

### General words

Subdivide \((x,k)\) in \([0,1]\times[0,2]\), restricting to
\(2x,k\le1+Z,\ b_0\le a_0+Z\). Use \(0\le u\le2+Z\) by counting
backbone edges. Bound \(P\) by its largest corner value and use the
smallest \(a_0+b_0\) in the correction. The first check tightens
the upper bound on \(u\) five times by the second line of (12).
The replay solves that quadratic separately with the positive part
active and inactive, taking the larger upper root. All square roots
used as upper bounds round outwards.

For (13) the first check bounds \(E\) from below by zero or the
smaller of the two necessary lower bounds. With \(Q=4(1-T)\) these
are \(a_0-b_0-Z/2\) and
\[
                \frac{Q(1-x/2-Z/2)-1-2xk}{Q+2k}.
\]
Use the largest \(x,k\), equivalently testing (13) at the easiest
corner for a given nonnegative \(E\). Substitute into the third
line of (12) using the smallest \(x\) in its truncation. The
replay instead bounds \(E\) **above** from this line whenever
the truncated value is too large. It then tests (13) directly.

The last left side in (12) without \(R(1)\) decreases in \(x,k\).
Its right side increases with \(x,u\). If still necessary, subdivide
the two flags in \([0,1]^2\), using symmetry, \(i+j\le u\) and
the bounds from Section 4. Use lower endpoints in the positive
terms and upper endpoints in subtractions when bounding \(R(1)\)
from below. In the fourth line of (12) take the smallest \(x,i,j\)
on the left and the largest \(i+j\) on the right. If these tests
cannot exclude a small flag box, subdivide the original size box.
The first check splits size boxes into four and flags along one
axis. The replay bisects size boxes and divides flag boxes into four.

| Boxes visited or generated | First check | Replay |
|---|---:|---:|
| Equal nonconsecutive counts | 1,681 | 3,369 |
| Isolated surplus | 785 | 4,737 |
| General sizes | 5,021 | 9,725 |
| Flag pairs | 1,111,429 | 2,519,869 |

The no-subtraction table uses (4) or Section 4 in original units.
For a bound \(tm-c\), check \(\lceil tm-c\rceil\ge 2r(m+1)\)
from the indicated threshold until \(m\ge(c+2r)/(t-2r)\), after
which no rounding is needed.

### Construction and audit

[split_centers.py](split_centers.py) constructs the two rows, all
alignments and the nested lists. The solver already optimizes over
these lists by [S83](swing.py) and evaluates both (6) and (11)
via [the S94 candidate](matched_edges.py). No changes to the solver
or new drawing moves are required. Sorting, scanning and evaluating
all shifts take polynomial time, as do the original searches.

[The audit](audit_split_centers.py) reconstructs the balanced blocks
from the emitted ranks and checks token order and sponsor inequalities.
It exhausts 226,250 symbolic rows of lengths one through eleven over
single X, double X and Y with more X units than Y units. Including
physical examples it checks 232,006 rows and 375,562 sponsor pairs.
It checks 52,424 alignments, 102,324 nested lists, 948 comparisons
against the interval optimum, and 5,748 actual drawings with 21,448
claimed contacts and 2,233 switches. It separately checks 16,122
deletions in both orientations, including all two-parity selections
through length twelve, against the literal S91 bonus table. These
are tests of the implementation and the lemmas. The universal
arithmetic is certified by the two box checks above.

```sh
python3 check_split_counts.py
python3 replay_split_counts.py
python3 audit_split_centers.py
```

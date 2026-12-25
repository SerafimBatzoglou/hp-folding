# A directed one-step switch for arbitrary square HP strings

**S85.** Let \(m\le M\) be the counts of H sites by index parity in
a finite linear word. Work in the ordinary four-neighbor square
lattice. A legal fold is an injective unit-step walk with both ends
free. Only nonconsecutive adjacent H pairs score.

**Theorem.** On every word the deterministic polynomial algorithm
[solve.best](solve.py) returns a fold with score \(V\) satisfying
\[
                    V\ \ge\ \frac{341}{1000}\mathrm{OPT}
                                   -\frac{17}{10}.                  \tag{1}
\]
It beats one third of optimum strictly for **\(m\ge99\)**. It
attains **three eighths** of optimum whenever
\[
                   M\ge\left\lceil283m/216\right\rceil+10 .         \tag{2}
\]
There is no isolation assumption, including in (2). HH and HHH
may occur anywhere. The unrestricted three-eighths goal remains
open. The proof is computer-assisted.

The new algorithm [unit_switch.py](unit_switch.py) uses two ways
of reading the H sites. One counts precisely which pairs of units
can cost contacts at the ends of a cut. The other uses the order
of parenthesis cancellation to make every dangerous **internal**
one-step advance go in the same direction, from a partner to a
center. A vertical turn accommodates this advance.

## 1. Two inequalities

Select \(N\) H sites of parity X and \(L\) of parity Y. They can be
consecutive. Keep all original residues in the drawing. As in
[S82](BILATERAL.md), append four or five P's to obtain an even
circle. On each parity, greedily group sites spaced two apart into
disjoint doubles, leaving one singleton per odd cluster. Let
\(x,y\) count doubles and \(a=N-x,\ b=L-y\) count units. These
counts are independent of reading direction. Write \(u\) for the
number of original backbone edges between selected sites.

For positive \(N,L\), the two bounds on the best score using
this selection are
\[
 \begin{aligned}
  2(a+b)V &\ge NL+2ab-(a+b)-2u,                                    \tag{3}\\
  2aV &\ge 2aL-2b^2+(2b-L)^2-2L
       \quad\text{if }a\ge b.                                     \tag{4}
 \end{aligned}
\]
One can interchange the colors. For (4) take every other X site
in each X cluster, starting at its first. These \(a\) centers
have mutual spacing at least four. In particular each Y can be
adjacent to at most one center. Each of the \(x\) omitted X's has
at most two neighbors. Thus for use in (3)
\[
                     u\le\min(L+2x,N+2y).                          \tag{5}
\]

### Symmetric cuts with endpoint charges

Use the [S82 product of cuts](BILATERAL.md#units-cuts-and-weights).
Read X forward and Y backward, placing a singleton first in every
odd cluster in the respective direction. Mark a unit by the first
site in its reading. Take every cut of the circular list of \(a+b\)
marks. Match the X's of the next \(b\) marks to the Y's of the
complementary arc in reverse. Each ordered X and Y unit pair
occurs exactly once. Charge 3, 4 or 6 half contacts when zero,
one or both units are doubles. The total is
\(3ab+xb+ya+xy=NL+2ab\).

Each mark extends inward by zero or two steps. The outer cap can
have length one. At the innermost match let \(D\) be the positive
forward distance between the two marks and \(t\) the sum of their
extensions. When \(D>t\), keep the match. Otherwise drop it.
The preceding inner endpoints, when present, then have at least
five steps between them. With one extension the only crossing is
\(D=1\), giving two adjacent backbone edges among the matched
sites. With two extensions and \(D=1,3\), there are three such
edges. In every crossing the dropped charge is exactly twice
that edge count.

The remaining arms obey the even, fixed-orientation part of
[the S83 drawing lemma](SWING.md#1-the-drawing-theorem). There is
at most one singleton per two-step cluster on each arm. The
lemma's induction uses the site gaps on the arms. It does not
require isolation from any sites in the intervening backbone.
It gets the floor of half the remaining charge before cap costs.
A cap of length one uses a single edge. Both horizontal and
vertical double openings still work at outer length one, by
setting the cap depth to zero. Only the contact across such a
cap may be covalent, costing at most one per cap. Every lost
edge belongs to its matched pair of units. The two caps cannot
coincide as edges because of the padding.

By uniqueness in the product, over all cuts the number of
adjacencies used to pay losses is at most \(u\). Flooring costs
at most one half contact per cut. Summing gives (3).

## 2. The directed drawing lemma

Use a nested list of matches in cyclic order
\(i_1,\ldots,i_f,j_f,\ldots,j_1\), with distinct disjoint units.
Read the first arm forward and the second backward, both inward.
Each match has a single center X on one arm and a Y unit of one
or two sites on the other. The internal distance of a double is
two. Require the following advances between matches.

* Between centers require at least four steps. Between partner
  units require at least two, measured from the last site used
  in the first unit to the first in the next.
* When the roles switch, require at least three from X to Y.
  **From Y to X allow one** or any larger odd length.

Let \(K\) be the number of partner sites and \(c\) the number
of caps of length one. We can draw the complete word with at
least \(K-c\) contacts.

### The new moves

Use the [S59 interfaces](HOOK_PAIRS.md#interfaces-and-drawing-rules).
Horizontal masks 0, 1, 2, 3 promise no outer ray, the X ray, the
Y ray, or both, respectively. V has X below Y, the two outer rays
on the X side free, and the upper half-plane above Y empty.
As usual a reflection interchanges the sides. Use the ordinary
[S83 moves](SWING.md#finite-induction) and these two switches.
In both, put the new X on the left. Its advance is one. On the
right the old X advances \(e=2t+1\ge3\) to a Y.

* **Horizontal.** Start with Y at \((0,0)\), X at \((1,0)\)
  and the right ray free. Step to \((0,1)\) on the left.
  On the right take the path
  \((1,0),(1+t,0),(1+t,1),(1,1)\).
  This gives two contacts, the new rung and the edge from the
  old X to that Y. The new X ray is clear. For a double continue
  the right path to \((1,2),(0,2)\) for a third contact, ending in V.
* **Vertical.** Start with X at \((0,0)\), Y at \((0,1)\) and
  both right rays free. Step from Y to \((0,2)\).
  From X take the path
  \((0,0),(t,0),(t,1),(1,1),(1,2)\).
  This gives one contact with both horizontal rays clear. The
  extension to \((1,3),(0,3)\) gives a second contact, ending in V.
  More generally a second partner at distance \(2s\) can be reached
  by visiting \((s,2),(s,3),(0,3)\) from \((1,2)\).

Interpolate straight unit steps, ignoring zero segments. Each
path has the indicated length and uses only the free regions.
The single-step backbone edge never scores. The same-arm bonus
in the horizontal case spans at least three steps. The optimizer
can also reflect the horizontal single and interchange the roles
when only the other advance is one.

### Six-state certificate

A record \(f_p^v\) promises interface \(f\), \(p=0,1\) pending
partners and score at least the number of partners fed so far
plus \(v\), before subtracting cap costs. A pending partner is
the last site of a double, two steps from the current partner.
Each state lists alternative complete drawings of the prefix.

| State | Records |
|---|---|
| A | \(3_0^0\) |
| B | \(2_0^0,\ 3_1^{-1},\ \mathrm V_0^0\) |
| C | \(2_1^0,\ 3_1^{-1}\) |
| D | \(1_0^1\) |
| E | \(1_1^0\) |
| F | \(0_1^0,\ 3_1^{-1}\) |

Open a single in A with a lower U. Open a double in B by
the ordinary horizontal or vertical double opening, or open
only its first site. The following table gives sufficient
successors. Columns are \((d,e,k)\), with \(d\) the advance to
X, \(e\) to the first Y, \(k\) the size of the new Y unit.
Values 3 and 4 for distances denote lower bounds of the given
parity, and 1 and 2 denote exact lengths.

| | 421 | 422 | 441 | 442 | 131 | 132 | 331 | 332 |
|---|---|---|---|---|---|---|---|---|
| A | A | C | A | B | D | E | A | A |
| B | A | B | A | B | A | F | A | B |
| C | A | B | A | B | A | F | A | B |
| D | A | A | A | A | D | D | A | A |
| E | A | C | A | F | A | A | A | A |
| F | A | C | A | F | A | F | A | B |

Here is the full rule for verifying an entry. At a switch increase
\(d\) by \(2p\), leaving no old pending partner. Otherwise put an
initial 2 in the partner advance list if \(p=1\). Append \(e\)
and, for \(k=2\), a final 2. Consume the entire list or, only
for \(k=2\), leave its last 2 pending. Use one move to the new
center and the last consumed partner, optionally taking any
earlier consumed partner as well. Sum the intervening advances.
A gain of \(s\) gives the new surplus \(v+s-k\). Any horizontal
ray promise or surplus can be weakened.

For example B at 132 must supply F. From \(3_1^{-1}\) the old
pending partner makes the actual center advance at least three.
Take a square to the first partner, scoring three and leaving
\(0_1^0\). From \(\mathrm V_0^0\) take the new vertical single,
giving \(3_1^{-1}\). Each state has a nonnegative stopping record.
Close as in S83, incorporating pending sites in the cap. As above,
only a unit cap can lose its edge. Removing the padding leaves
the full free-ended walk.

[check_unit_switch.py](check_unit_switch.py) verifies all 72 output
promises in the 48 entries. [Independent replay](replay_unit_switch.py)
uses its own restricted move table and finds 38 reachable states
with 304 transitions, without using the six states above.
The solver's [scheduler](swing.py) includes every certified
continuation. The larger search can skip additional sites and
use either arm as the next center. The same move conditions hold
at the actual distances, including any increase by even amounts
in a long advance.

## 3. Why the dangerous advance has only one direction

Now prove (4). Use the \(a\) spaced X centers and the \(b\) Y
units, all singletons or short doubles. Count a unit by its size.
Make two copies of the circular list, read in opposite directions.
In each reading, put a center **inside** a Y double immediately
**before** that double. This convention can give different token
orders in the two readings. The only possible intersection of
distinct token intervals is a center between the two sites of a
double. We show that the construction never uses both of those
tokens in one row.

If \(a=b\), align the X list of the first row against the Y units
of the second at all \(a\) shifts. No row uses both colors.
Otherwise apply [the S77 prefix rule](BETWEEN_CENTERS.md#the-matching-inside-one-overlap)
without extra insertions. In each row use X as opening and a Y
unit as closing parenthesis. Start just after a minimum partial
sum, canceling each Y unit against the last uncanceled X. Give
each remaining X its own plain slot. Between plain slots, end a
marked slot at each Y unit, including all X's since the previous
slot. There are \(a\) slots including \(b\) marks. No canceled
pair straddles a remaining X. Thus every run of \(v\) marked
slots has \(v\) centers, at least \(i\) of them in its first \(i\)
slots for every \(1\le i\le v\).

Align the circular rows at each of the \(a\) relative shifts.

* Match a mark opposite a plain slot to that slot's center.
* In an interval of \(h\) consecutive double marks, maximal at
  both ends, choose a row whose marked run starts at the beginning
  of this interval, with ties going to the first row. Supply the
  first \(h\) centers of this run against the opposite \(h\)
  partners, in order. There are enough by the prefix property.

Each overlap uses only tokens in its own interval, so the pairs
are cyclically ordered in both readings. Every marked run supplies
centers only in an initial overlap. If its \(i\)-th center is
used, the first \(i\) marks of that run are all **unused in this
row**. This center lies in a slot of rank at most \(i\).
Consequently a used X in a marked slot cannot be used together
with the Y of that slot.

A center inside a double is in exactly that double's slot. Also,
if a center immediately precedes the first site of a Y unit by
one backbone step, the two tokens are consecutive in this order.
In particular another center cannot occur inside that Y unit,
since centers are spaced by four or more. The X immediately
before a Y token is canceled with it and belongs to its marked
slot. Both sorts of conflicts are therefore excluded. The physical
units used in either row are disjoint, and a selected X followed
by a selected Y unit along that row has advance at least three.
The other direction may still have a one-step gap. This is exactly
the asymmetry needed in Section 2.

### Splitting and paying for the ends

Represent a center by its site and a Y unit by its first site in
the **original forward direction**, in both rows. This common
representation preserves order on the used tokens of each row,
since no unit and its interior center are used together there.
The paired representatives are always distinct. By the
[two-copy cut](SWING.md#2-two-lower-bounds-on-the-optimum-charge)
the cyclic matching splits into two nested matchings. More
explicitly, interpolate the correspondence by a decreasing
homeomorphism on the circle of representatives. Its two fixed
points are unmatched. It exchanges the two open arcs between
them. For each arc take the pairs starting there in the first
row, in forward order. Their opposite ends run backward along
the other arc. The two inward orders therefore preserve the row
conditions above.

On expansion to whole units, an interior center and its double in
different arms of one nested matching can occur only at an end.
Indeed their representatives would be consecutive in the used
cyclic list, since the center is just one step after the first
site of that double. Consecutive representatives on different
arms must be paired at the outside or inside. Delete any such
end pair, losing two partner sites. Pay with the two backbone
adjacencies of the center to this double. Any remaining unit
cap costs at most one, again paid by an adjacency of that matched
center and partner. Removing end pairs creates no internal switch.
If both arms are empty, take score zero.

For a fixed choice of which row supplies X, a given center and
partner can be matched at most once over the shifts. For a plain
center use its own slot. For the \(i\)-th center of a marked run
use the slot of **rank \(i\)** in that run. In either case this
specified slot must be aligned with the partner's slot. This
also holds trivially in the equal-count construction. Consequently
the total loss over both rows and all shifts is at most twice the
number of adjacencies of centers to Y sites, at most \(2L\).

Before end losses the \(a\) shifts start with \(2aL\) partner sites
in the two copies. Each double mark costs at most two sites, or
one if both units are singletons. Over all shifts there are
\(b^2\) double marks, including \((2b-L)^2\) singleton pairs.
This accounting also works for \(a=b\), keeping the second row's
partner in every column. The resulting \(2a\) nested matchings
give (4) by the directed drawing lemma and averaging.

## 4. The unrestricted bound

It suffices to consider \(m\ge17\) by [S16](UNIVERSAL.md).
Keep \(m\) sites of the smaller parity and \(m+j\) of the other,
where \(j=0\) for equal counts and 1 otherwise. For (2) we will
take a larger selection separately. Every possible contact uses
both parities and each H has two available edges plus one per
free end there. Thus \(U=2m+1+j\) bounds the **original** optimum.
We show the two inequalities imply
\[
        1000V\ge341U-1700,\qquad 3V>U\text{ if }m\ge99.             \tag{6}
\]

For \(17\le m<128\) test all choices of the two double counts.
Round each bound up to an integer, using (5) in (3) and both
orders when (4) is available in both. The largest value of
\(341U-1000V\) allowed by these estimates is 1686, at counts
22 and 23 with 11 and 6 doubles respectively. The last \(m\)
where the estimates permit \(3V\le U\) is 98. This is a bound
on what the estimates prove, without any assertion that these
values are attained by a word.

Here is a finite certificate for **all** larger sizes.
Name the colors so \(a\ge b\). In this paragraph normalize all
site, unit and double counts by \(m\). Write \(z=1/m\),
\(N=1+iz,\ L=1+j'z\), with \((i,j')=(0,0),(1,0),(0,1)\).
Set \(a=N-x,\ b=L-y\) and
\[
 T=341(N+L+z)-1700z.
\]
It suffices that at least one of the two polynomials is nonnegative:
\[
\begin{aligned}
 P&=1000[NL+2ab-z(a+b+2L+4x)]-2(a+b)T,\\
 Q&=1000[2aL-2b^2+(2b-L)^2-2Lz]-2aT .
\end{aligned}
\]
This follows by substituting (5) into (3), or using (4).
The first bound in (6) already implies the second for \(m\ge128\)
since \(23U>5100\).

Two multiplicative consequences apply without subtracting contacts.
For \(99\le m<128\), integrality gives \(V\ge (U+1)/3\) and
\(U\le256\). For \(m\ge128\), the coefficient
\(341/1000-1.7/U\) is at least \(341/1000-1.7/257\).
Both cases give at least \((1/3+1/1000)\mathrm{OPT}\).
At \(m\ge850\), the same comparison gives at least
\(34\,\%\) of optimum. A prior exact or three-eighths
return preserves both ratio conclusions. A positive optimum is
automatic here, since two opposite H indices separated by at
least three can be joined by a rung between two U caps on the
padded circle.

[First arithmetic check](check_unit_counts.py) bisects the unit
cube in \(x,y,128z\). Discard boxes violating one of
\(a\ge b,\ a\ge x,\ b\ge y\) everywhere. Bound a quadratic below
by its smallest vertex value minus the squared half-width times
the sum of positive pure-square coefficients. Indeed multilinear
interpolation preserves the mixed terms and each interpolated
square exceeds its true value by at most the squared half-width.
[Separate arithmetic replay](replay_unit_counts.py) instead works
in \(a,b,z\). It uses \(NL+2ab\) for the product and
\(L^2-2(L-b)^2\) for \(2b^2-(2b-L)^2\). It bounds each polynomial
on a box by the smallest coefficient in its tensor quadratic
Bernstein basis. In one variable the three coefficients are the
two endpoint values with twice the midpoint value minus half the
sum of the endpoints between them. The basis functions are
nonnegative and sum to one. Both checks use exact integers.

| Check | Small inventories | Boxes for the three choices of counts |
|---|---:|---:|
| Vertex interpolation | 358,826 | 21,521 / 31,521 / 15,617 |
| Bernstein | 358,826 | 13,817 / 19,833 / 10,665 |

## 5. Three eighths with a surplus of either parity

Take \(N=\lceil cm\rceil+10\) majority sites and \(L=m\) minority
sites, where \(c=283/216\). Assume (2). The target
\(\lceil3(m+1)/4\rceil\) suffices for the original optimum.
Let \(g\) be one below this target. The check at \(17\le m<54\)
tries all 20,905 possible inventories with (3), using \(u\le m+2x\),
and (4) when \(a\ge b\). The second program checks independently
through \(m=150\).

For \(m\ge54\), suppose \(V\le g\). We have
\(2g\le3m/2+1\) by integrality. Put
\(C=3m/2+2\) and \(D=3m/2-2-2b\).
Equations (3) and (5) give
\[
                      (m-4)N\le Cb+Da+2m .                        \tag{7}
\]
If \(D<0\), use \(a\ge N/2\). When \(N\le C\) the resulting
right side increases with \(b\), so set \(b=m\), obtaining
\((5m/4-3)N\le3m^2/2+4m\). This fails already at \(N=cm+10\).
When \(N>C\) use \(b\ge3m/4-1\), obtaining
\((m-4)N\le9m^2/8-2+2m\), impossible at \(N>C\).

Suppose \(D\ge0\) and write \(\beta=b/m\in[1/2,3/4]\).
Set \(h=2-4(1-\beta)^2\) and \(a_0=mh\).
If \(a\ge b\), (4) gives
\[
            (m/2-1)a\le m^2-2(m-b)^2+2m,\qquad
            a-a_0\le(2m+a_0)/(m/2-1).
\]
The last inequality also holds if \(a<b\), since \(h\ge1\).
On this interval \(h-\beta\ge1/2\) and
\((3/2-2\beta)(2+h)\le3/2\). The first difference is increasing,
and the latter product is decreasing by differentiation.
Since \(D\le(m-4)(3/2-2\beta)\), we obtain \(D(a-a_0)\le3m\).
In (7) this yields
\[
 \begin{aligned}
 (m-4)N &\le m^2\big[3\beta/2+(3/2-2\beta)h\big]
                 +2(b-a_0)+3m+2m\\
         &\le cm^2+4m .
 \end{aligned}
\]
The cubic in brackets has derivative
\(24(\beta-7/12)(\beta-5/4)\), so its maximum is \(c\) at \(7/12\).
But \((m-4)(cm+10)>cm^2+4m\) for \(m\ge54\), a contradiction.
This proves (2).

## 6. Reconstruction and validation

For (3) use the best explicit product cut. For (4) the solver
optimizes all legal directed plans, so it needs neither the
parenthesis construction nor a fixed-point calculation. Fix the
center parity and search cyclic intervals in order of increasing
width. Skip either endpoint or match the endpoints of opposite
parity, using a second partner two positions inward when desired.
After the center leave at least three steps, and after the last
partner at least one. Parity gives exactly the drawing lemma's
minimum lengths for both orientations. Charge one per partner
and deduct one for a unit closing cap or a unit opening cap.
Only a full-width match can have the latter. Tracing the maximizing
choices gives the actual plan. The S71 compression of P runs
preserves parity and the tests for lengths one and two. Restore
original indices before scheduling. Time and space are quadratic,
plus linear input and output time. If (2) holds, the solver can
use Section 5 in place of Section 4. A previous candidate meeting
the degree target, or an exact return, suffices independently.

[Physical and combinatorial audit](audit_unit_switch.py) compares
7,584 optima to direct searches without P compression. It constructs
the two rows by literal cancellation, checks 14,254 alignments
and tests the split, incoming advances, uniqueness and costs
directly. The equal-count branch always uses centers from just
one row. The audit checks 61,346 noncovalent contact claims in
16,076 drawings, including 3,627 horizontal and 1,042 vertical
unit switches. It also exercises 80 larger inputs around the
thresholds. The full solver passed all 65,520 words of lengths
4 through 15 against the exact tables, with worst observed ratio
1/2 for positive optima. This last check is finite.

Run the S85 checks from this directory with
```sh
python3 check_unit_switch.py
python3 replay_unit_switch.py
python3 check_unit_counts.py
python3 replay_unit_counts.py
python3 audit_unit_switch.py
```

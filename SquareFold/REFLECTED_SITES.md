# Reflecting individual H sites and filling the skipped columns

**Theorem.** Take a finite linear HP word without consecutive H's.
Use the ordinary four-neighbor square lattice, both ends free, and
count only nonconsecutive adjacent H pairs. Let \(a\ge m\) be the
two H counts by index parity. In the cyclic list of H's retain the
original parities X and Y. Write \(r\) for the number of maximal
runs **of each parity**. For \(m>0\) the polynomial algorithm in
[solve.py](solve.py) gives at least \(3/8\) of optimum whenever
\[
       r\ \ge\ \frac{\sqrt{22}-4}{3}\,m+\frac{11}{10}.              \tag{1}
\]
The leading coefficient is \(0.23013858\ldots\). The sizes of the
runs and the distances between H's are otherwise arbitrary.
For \(m=0\) the optimum is zero.

For example, at \(m=1000\) the new criterion requires 232 runs per
parity. The [previous no-HH threshold](BUNDLES.md) required 310.
Both are sufficient tests. The result below also gives a bound on
**every** word, including words with consecutive H's. The general
three-eighths assertion remains open.

## The estimate on an arbitrary selection

Choose any subset of H sites with no two at consecutive original
indices. For the remainder of this section count only selected
sites. Write \(a,m,r\) as above with \(m>0\), and \(h=a+m\).
Use the following statistics separately for X and Y.

* A gap inside a run is short for actual backbone distance two,
  long otherwise. Write \(A,B\) for the X and Y short counts.
* Let \(z_X,z_Y\) count singleton runs.
* Count the ends of runs at which the first internal gap from
  that end is short. A run of two with a short gap contributes
  two. A singleton contributes zero. Write \(f_X,f_Y\) for the
  two sums.

Put \(N=AB+(a-r-A)(m-r-B)\). The [extended nested-rung search](chain.py)
constructs a fold of the full word of score \(V\) satisfying
\[
 \boxed{2hV\ \ge\ 2am+2rh+2r^2-2h+N-f_Xz_X-f_Yz_Y .}              \tag{2}
\]
The search needs no selection as input. In particular (2) holds
simultaneously as a lower bound on its best score for every such
selection. Compare the resulting integer score with the degree
bound of the **original** word. A separate, direct implementation
of the construction for any given selection is in
[reflected_sites.py](reflected_sites.py).

The right side of (2) is at least
\[
               2am+2rh-2h+
               \begin{cases}
               3r^2/2 & 3r\le m,\\
               r^2    & \text{always}.
               \end{cases}                                       \tag{3}
\]

## Geometry for two drawings

Pad the word by two P's for even length and three for odd length.
The circle now has even length. Both circular distances between
opposite selected parities are odd and at least three. No short
gap crosses the seam. A nested list of opposite pairs has its
selected ends in cyclic order
\(i_1,\ldots,i_b,j_b,\ldots,j_1\), the rungs being \(i_l,j_l\).
The first arm reads forward and the other backward. Each rung
will be a horizontal contact. Between successive rungs the two
physical advances have the same parity.

Make two [strip drawings](STRIP.md) of a fixed nested list. Count
all rungs twice. Keep one drawing clear and one spent, with the
entire half-plane above the current rung empty in each. Clear
means both outer rays in the current row are free. Spent gives no
promise. Starting with a U cap, drop the promise in one drawing.
Use the following bonuses **summed over the two drawings**.

1. When the left parity switches, both advances are odd and at
   least three. Use the [one-row square](CHAIN.md) from clear and
   the height-three switch from spent. Earn two and exchange roles.
2. For even advances of the same type, both short or both long,
   one may earn one and exchange roles by sliding from clear and
   taking the straight or height-four link from spent.
3. When both advances are long and at least one skips a selected
   H of the parity opposite its own ends, earn at least two and
   preserve roles. The skipped H is an [S74 hook](RUN_DENSITY.md#local-paths)
   at odd distances at least three from both ends. In the clear
   drawing bring it next to the starting H with the near path,
   and in the spent drawing next to the ending H with the far
   path. One hook suffices, and using two can only improve the sum.
4. Any even advances may instead take a link in both drawings
   for zero bonus, preserving the roles.

The cited paths are simple, use only the promised rays and the
empty rows above, and draw every skipped residue at unit steps.
The cap on the other end uses only the two top sites and higher
rows. Each same-arm bonus spans at least three steps. The diagonal
of a slide spans an even advance and at least one further step on
either route around the circle. The new rung, the old rung and the
bonus edges are distinct, and each bonus uses a new site. Erase
the padding to obtain the original chain. Unselected H's can
be treated as P throughout this lower bound.

## One reflection

Number the selected sites modulo \(h\) in forward order. For
\(s=0,\ldots,h-1\) reflect rank \(i\) to \(s-i\). Write the
resulting columns in order as
\[
  \left(\left\lceil s/2\right\rceil+k,\;
        \left\lfloor s/2\right\rfloor-k\right)\pmod h,
  \qquad 0\le k\le\left\lfloor(h-(s\bmod2))/2\right\rfloor.
\]
Thus the first row reads forward, the second backward. A fixed
site is shown twice in just one column at an end. All other
sites occur once. Read the columns in three ways.

* Every opposite column, XY or YX, contributes a **base rung**.
* The remaining columns are XX or YY. Split them into stretches
  between base rungs, before the first and after the last.
  With no base rung take the whole list as one stretch.
* A **change** is a consecutive XX, YY or YY, XX inside a
  stretch. Insert one additional rung per change. Either take
  the first-row site of the earlier column and the second-row site
  of the later one for every change of the stretch, or take
  the first-row site of the later column and the second-row site
  of the earlier one throughout that stretch.

The choice is local to the stretch. Adjacent changes share a
column but use its two **different** sites. The fixed site at
either end is used at most once since it belongs to at most one
change. The order of every chosen pair is increasing in the
column numbers of each row. Hence the resulting list uses
distinct sites and is nested, including when a fixed site is
used on either arm. Successive inserted rungs within a stretch
alternate orientation.

### Payment between base rungs

Start with two per base rung and allow two bonus units between
each two successive base rungs. We explain the exact deductions
and additional credits needed to obtain a lower bound.

If the base rungs are consecutive columns with the same
orientation, deduct both units and restore one if the two actual
gaps are both short or both long. These are steps of type 2 or 4.
For consecutive columns of opposite orientation take the full two
by step 1.

A nonempty stretch with no changes consists of a single column
type repeated. For opposite orientations of the base rungs use
step 1. For the same orientation both advances skip at least one
site, so are long, and one skips an opposite H. Use step 3.
In either case keep the two.

If the stretch has \(t\ge1\) changes, the inserted rungs give
\(2t\) and their internal switches give \(2(t-1)\). At the
two joins to base rungs try both choices of the insertion order.

* A switch earns two.
* At a same-orientation join, one arm skips a site of the
  opposite parity in the neighboring equal column. For instance,
  at an incoming join to the insertion from columns XX, YY,
  with X on the first row of the new rung, its second row
  advances from Y to Y over an X. This advance is long and
  contains a hook. Hence both bonuses are available unless
  the **other** arm is short. The outgoing join is identical
  in reverse.

Each join switches under exactly one of the two choices. If
both bonuses can be earned at both joins, the total is
\(4t+2\), an increase of \(4t\) over the allowance of two.
Otherwise call this a failure. Each choice then has one switch
and one same-orientation join blocked by a short gap. Earn at
least \(4t\), an increase of \(4t-2\).

At a stretch at the beginning or end choose the orientation
giving a switch at the only join. The increase is \(4t\).
If there are no base rungs, take \(4t-2\) in total, consistent
with the initial expression \(2b+2(b-1)\) at \(b=0\).
With both colors present some change then exists.

## Count across all axes

For a reflection write \(b\) for the number of base rungs,
\(l\) for the number of pairs of consecutive columns with base
rungs of the same orientation, \(n\) for the number among those
\(l\) having the same type of advance, \(c\) for the number of
changes, and \(e\) for the failures. The two drawings score at
least
\[
                          4b-2-2l+n+4c-2e.                        \tag{4}
\]
Use oriented H-list edges, from rank \(i\) to \(i+1\), including
the seam. These edges need not have physical length one.

Each opposite pair of sites is a base rung on exactly one axis,
given by the sum of its two ranks. Similarly an unordered pair of
**different** edges starting at \(i,j\) is exchanged with order
reversed by exactly one reflection, \(s=i+j+1\bmod h\). It occurs
as the two row advances at one pair of neighboring columns.
Indeed the columns traverse from one end of the reflection to the
other, pairing the edges on opposite sides. Any unused edge at an
end lies across the axis and is mapped to itself. This includes
the case of edges sharing a vertex, where the common vertex lies
in a fixed column and the two edges are used at the first or last
advance.

Pairing an internal X edge and an internal Y edge gives exactly
the situations counted by \(l\). Pairing a forward XY edge with
a forward YX edge gives exactly a change between equal columns,
since the second row is read backward. Consequently
\[
 \sum b=am,\quad \sum l=(a-r)(m-r),\quad \sum n=N,\quad \sum c=r^2.
\]

### Two distinct charges per failure

Consider the first change of a failed stretch and the choice
whose incoming join is blocked. The short side must use the
**earlier** column of this change and it must be immediately
after the preceding base rung. Otherwise it would skip at least
one selected site and have length at least four. Name its color
X for this paragraph. The two local rows, read toward the change,
are therefore
\[
 \begin{array}{ccc}
       X&X&Y\\
       Y&X&Y
 \end{array}
\]
up to exchanging the rows. The first two top sites have an actual
gap of two. Thus on the top row the change uses an end of an X
run counted in \(f_X\). The X on the other row is a singleton.
For the last change use the same observation reading outward
from the following base rung.

A charge consists of one such run end, the singleton of the
same color, and no further choice. Indeed the run end fixes a
directed change edge in the original circular list. Exactly one
of the singleton's two incident edges changes in the opposite
direction in that list. Hence the charge determines both edges,
the reflection, and the place of the change. It also determines
the side of the change on which the specified color occurs.
No charge can therefore be repeated. When the first and last
change coincide, the two charges use opposite colors. We obtain
\[
                     2\sum e\le f_Xz_X+f_Yz_Y .                   \tag{5}
\]
Summing (4) and taking the best of the \(2h\) drawings proves
(2).

### Removing the detailed counts

We have \(f_X\le2(r-z_X)\), so \(f_Xz_X\le r^2/2\), and
the same for Y. This gives the unconditional line of (3).
Suppose now \(3r\le m\). Put \(L=m-r\ge2r\). We claim
\[
                       N\ge 2r\min(A,B,L/2).
\]
For the proof one may replace \(A\) by \(\min(A,L)\) and
the X long count by \(L-\min(A,L)\). Both counts can only
decrease, and this preserves the minimum on the right. For
two short counts \(b\le c\) in \([0,L]\) the resulting expression
is \(bc+(L-b)(L-c)\). At \(b\le L/2\) it is minimized at
\(c=L\), giving \(bL\). At \(b\ge L/2\) its minimum over
\(c\ge b\) is \(b^2+(L-b)^2\ge L^2/2\). This proves the claim.

The smaller short count pays at least one of the terms in
(5), since \(f_X\le2A,\ f_Y\le2B\) and \(z_X,z_Y\le r\).
When \(L/2\) is smallest, use \(N\ge rL\ge2r^2\) instead.
Only \(r^2/2\) can remain unpaid. This proves (3).

## The ratio including endpoint rounding

Use the whole H list, with no HH. For \(m\le16\) use
[S16](UNIVERSAL.md), so suppose \(m\ge17\). Every contact
uses one H of each parity. Each H can have two contacts plus
one if an endpoint. At equal counts at least one parity gets
at most one endpoint. Thus it suffices to reach
\(G=\lceil 3(2m+1+[a>m])/8\rceil\). Checking the four residues
of \(m\) gives
\[
                 G-1\le 3m/4+
                     \begin{cases}
                       1/4 & a=m,\\
                       1/2 & a>m .
                     \end{cases}
\]
A strict bound above \(G-1\) suffices by integrality.

For \(r>m/3\) use \(V\ge am/h+r+r^2/(2h)-1\) from (3).
At fixed \(m,r\) this increases with \(a\), since the derivative
is \((m^2-r^2/2)/h^2>0\). Hence
\(V>m/2+m/3+m/36-1>3m/4+1/2\).

For \(3r\le m\) use
\[
                         V\ge am/h+r+3r^2/(4h)-1 .                 \tag{6}
\]
Let \(\lambda=(\sqrt{22}-4)/3\), so
\(1/2+\lambda+3\lambda^2/8=3/4\). At \(a=m\), substitution
of (1) in (6) gives
\[
 V-3m/4\ge (1+3\lambda/4)\,11/10-1> 289/1000 ,
\]
using \(\lambda>23/100\). As \(a\) increases from \(m\) to
\(m+1\) the bound increases by
\[
       \frac{m^2-3r^2/4}{2m(2m+1)}
                 \ \ge\ \frac{11m}{24(2m+1)}>\frac{22}{100}.
\]
It stays increasing for every larger \(a\). These are strict
bounds above both rounding thresholds, proving (1).

## A second theorem allowing HH

Write \(m_0\) for the smaller H count of the **original** word and
\(m,r\) for the smaller count and the run count per parity **after**
choosing any nonconsecutive selection of H sites.

**Theorem.** The same algorithm achieves at least three eighths
of the original optimum provided
\[
                      2r+m\ge (1+2\lambda)m_0+3 .                  \tag{7}
\]
A simpler sufficient condition using only original counts is
\[
                    r_0\ge\lambda m_0+3(L+1)/2,                   \tag{8}
\]
where \(r_0\) is the original run count per parity and
\(L=\sum\lfloor b/2\rfloor\) over lengths \(b\) of maximal
linear H blocks. To see this, ignore the second, fourth and
subsequent even H's in each such block. Each of the \(L\)
omissions costs at most one in the smaller count and at most
one run per parity, since it removes at most two color changes.
This proves (7) from (8).

For (7), assume \(m_0>0\). Then \(m>0\) as well. We have
\(r\ge\lambda m_0+(m_0-m)/2+3/2\). Minimize the two bounds
from (3) at \(a=m\) as in (6). The common part
\(m/2+r-1\) is at least \(m_0/2+\lambda m_0+1/2\).
When \(3r\le m\) the remaining term
\(3r^2/(8m)>3\lambda^2m_0/8\), sufficient by the identity for
\(\lambda\). For \(3r>m\), we have \(r>m_0/4\). This follows
from \(r>m/3\) when \(m\ge3m_0/4\), and otherwise from
\(r>\lambda m_0+m_0/8\). The remaining term is now
\(r^2/(4m)>r/12>m_0/48>(1/4-\lambda)m_0\).
In either case \(V>3m_0/4+1/2\), which suffices even for two
minority H endpoints.

### Finding the best selection for (7)

[select](reflected_sites.py) maximizes \(2r+m\) exactly. Read the
H's in linear order. Track the signed difference \(d\) between
the selected counts, the first and last selected parities,
and whether the preceding H was selected. Use null parities
for the empty set. Retain the highest value of the selected size
plus twice the number of parity changes so far, with traceback.
Each new H may be passed over, or taken unless the preceding
H was taken and has original index one less. Both choices
update the state and value using just these data. Close the
parity list circularly at the end, giving two more for a final
change, then subtract \(|d|\). The result is \(4r+2m\).
Maximizing and dividing by two gives the assertion, including
the value zero on monochromatic selections. There are linearly
many states per H position. The optimizer is quadratic, and all
physical positions remain present. A test for (7) uses the
equivalent integer comparison
\(3(2r+m-3)+5m>\lfloor\sqrt{88m_0^2}\rfloor\).

## Implementation and checks

The direct construction scans all axes in quadratic time. For
a given selection it suffices to keep the better order for each
stretch as described above and draw both schedules. The code in
[reflected_sites.py](reflected_sites.py) uses the actual H's for
additional bonuses where available. The proof uses only selected
ones.

For the general solver use the [S14 search](CHAIN.md) in
[extended mode](chain.py). In addition to its original moves,
from spent allow the far hook with one or both sides, leaving
spent. It needs the same lower bounds on advances as the near
hook. The first possible hook on either side suffices. From spent
also allow the straight link with both advances exactly two to
restore clear. This exact pair must be checked separately because
the rectangle of **at least** two permits mixed advances. The
extra lookup is at the two actual positions two steps inward.
The old clear state can simulate a spent state, or use the
equally valuable near hook. Hence the search includes both
schedules for every selection. The physical score dominates
the search value, and the search remains quadratic in space
with \(O(n+h_0^2\log(h_0+1))\) time for \(h_0\) original H's.
As before the early exact return of solve.best suffices on its
own family.

An initial test with far hooks alone exposed a missing straight
reset on the 53-letter word below. A reflected drawing scored
nine when that search credited eight.

~~~
PHPPHPHPHPPPPHPHPHPHPHPPPPHPPPPPPPPPPPPHPPPHPHPPPHPPH
~~~

The [audit](audit_reflected_sites.py) keeps this regression.
It constructs the sets of all unordered pairs of relevant list
edges and removes each one when used. For every failure it
reconstructs the two charges from neighboring sites, removing
each from an independently generated set to check uniqueness.
It enumerates gaps 2, 3 and 4 through ten selected sites and
adds 260 longer examples, half with possible unselected H's.
The totals are 28,761 nontrivial selections, 281,430 axes,
127,479 changes and 1,846 failures charged. The audit checks
33,006 individual grid drawings and compares 1,226 best
reflection scores with the search. A separate all-successor
recursion agrees with all 11,936 extended optimizer values
tested, including 30 gains over the original optimization.
There are 899,856 arithmetic checks on (1). These finite
tests supplement the proof.

[audit_site_selection.py](audit_site_selection.py) compares
the selector with 293,866 explicitly enumerated independent
subsets on all words through length twelve. Among 300 longer
sampled words there are 91 with HH passing (7). Ninety of
those fail the simpler (8). Each of the 91 witnesses was
drawn and recounted on the original word. The revised solver
also passed all 65,520 exact comparisons on words of lengths
four through fifteen, with minimum observed ratio 1/2 on
the 64,080 positive optima. External review and formal
verification are pending.

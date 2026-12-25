# Three eighths for isolated single H's and HH pairs

**Theorem.** Suppose that no two H's are exactly two indices apart.
Equivalently the word contains neither HPH nor HHH. For every such finite
word the deterministic polynomial-time algorithm [dimers.py](dimers.py)
constructs a self-avoiding unit-step walk of score at least
\(3\,\mathrm{OPT}/8\) with both ends free. The alphabet, contacts and
square lattice are as in [the strip construction](STRIP.md).

This extends [the spacing theorem](SPARSE.md) to arbitrarily many HH
pairs. There are no tail restrictions. The proof below includes two
small finite lemmas with source for exhaustive verification.

## Bounds and the two smallest positive counts

Use the parity colors of the indices. Let \(m\le a\) be the two H counts,
\(h=m+a\), and \(T\) the number of consecutive HH edges. By the
[degree bound](SPARSE.md#parity-and-ends) we have
\[
  \mathrm{OPT}\le U=\min_i(2h_i+e_i)=2m+\delta,\qquad
  0\le\delta\le2,\qquad a=m\Rightarrow\delta\le1 .
\]
Here \(h_i,e_i\) count H's and H ends of color \(i\). Other upper
bounds are \(am-T\) and \(2h-\lceil2\sqrt h\rceil-T\). Indeed, in
\(r\) occupied rows and \(s\) occupied columns the H sites have at most
\(h-r\) horizontal and \(h-s\) vertical edges, and \(rs\ge h\).

**Lemma for unrestricted words.** The target holds for \(m\le2\) even
with HPH and HHH. For optimum at most five this follows from the
[three-H lemma](STRIP.md#three-h-sites). Otherwise \(m=2\), the
optimum is six, and both minority H's are endpoints with three
contacts each. In particular the initial H has three eligible partners.

For any three such partners with zero-based indices
\(j=2u+1,\ k=j+2v,\ l=k+2w\), where \(u,v,w\ge1\), draw the path
through the following points, interpolating by unit steps.
\[
 (0,0),(0,-u),(1,-u),(1,0),(v,0),(v,1),(0,1),
 (0,w),(-1,w),(-1,0).
\]
Extend the suffix straight left. The lower U, the right excursion and
the upper left excursion intersect only at their successive joins.
The partners end at \((1,0),(0,1),(-1,0)\) and all three contacts
score. [star.py](star.py) tries this at either end before the smaller
constructions. This proves the lemma, including the cases \(m=0,1\).

For the rest assume \(m\ge3\). If \(T=0\) apply the spacing theorem.
Every HH edge is now an isolated pair, called a dimer. Thus \(1\le T\le m\).

## Rungs and extra contacts

Close the word with two or three extra P's as in the
[spacing construction](SPARSE.md#geometry-of-a-list-of-pairs).
Use any nested list of opposite-color pairs in circular order
\(A_1,\ldots,A_q,B_q,\ldots,B_1\), with arbitrary intervening sites.
The two readings go inward from \(A_1,B_1\). Every residue is placed,
including all sites ignored in the selection. Both closing arcs use U's.
A one-step closure is simply a horizontal edge. Each horizontal rung
earns one except when its ends form a dimer. This can happen only at
the first or last rung and costs one per such rung.

Consider successive rungs \((i,j),(a',b')\), using original indices
on the forward and backward readings. If the left color stays constant,
the two spacings are even and at least four. Define indicators
\[
 u=[i+1\text{ is H}],\quad v=[j-1\text{ is H}],\quad
 w=[a'-1\text{ is H}],\quad x=[b'+1\text{ is H}].
\]
These record the four possible dimer mates inside the two gaps.
Out-of-range letters are P. In addition to the new rung we can count

| Move | Extra score |
|---|---|
| Rightward Z | \(1+w+v\) |
| Reflected Z | \(1+u+x\) |
| Height-four link L | \(uv+wx\) |

In the [Z coordinates](SPARSE.md#geometry-of-a-list-of-pairs) the new
left H touches the old right H. The site immediately before the new
left H is at \((0,1)\), touching the old left H. The first site out of
the old right H is \((2,0)\), touching the new right H. These last two
contacts are within arms and span at least three backbone steps.
Reflection gives the second line. For L the two arms touch across rows
one and three. The credited edges are distinct from one another and
from every rung. No other transition counts them.

Each Z needs both exterior rays on the old level clear and leaves both
blocked. L requires neither and clears both new rays. At a change of
color use the [odd switch](STRIP.md#geometric-transitions) P. When
both spacings are at least three it needs neither ray and clears both.
When either is one, rise one row with horizontal excursions on the two
levels for any longer side. A longer side needs its old ray and blocks
its new one. A unit side needs no ray and clears its new one.
The start has both rays clear. The geometric proofs in the linked notes
therefore give self-avoidance for every permitted schedule. Deleting
the extra P's opens the path without losing any counted edge.

In particular, for a run of \(q\) constant-orientation pairs, group
them in twos starting at the first pair, use Z inside each group and
L elsewhere. Before covalent deductions this pays
\(F(q)=\lfloor3q/2\rfloor\). For odd \(q\) the other grouping starting
at the second pair pays the same. Thus for odd \(q\) any one dimer
indicator anywhere in the gaps can be cashed in for an extra contact
by choosing grouping and reflection.

## Balanced selections and cuts

Keep all minority H's and \(m\) majority H's, retaining whole dimers
first. If \(T=m\in\{3,5\}\) and \(a>m\), replace one marked majority
site by an extra majority singleton. Let \(t\) be the number of
retained whole dimers. A mark on the resulting circle of \(2m\)
symbols means a retained dimer edge. Every covalent pair of selected
sites is marked. Ignored sites cannot reduce any of the above payments.

Split at two antipodal gaps into halves of \(m\) symbols. The first
half is read forward, the second backward. For either choice of color
X take all X's in the first half against all Y's in the second. Their
numbers are equal. The two choices give \(q\) and \(m-q\) pairs.
A cut crossing no mark at either boundary is **safe**. With \(m\)
antipodal cuts and at most \(t\) forbidden cuts there is a safe cut
if \(t<m\). For \(t=m\) the marks alternate with unmarked edges,
so there is a safe cut for even \(m\), and every cut crosses exactly
one mark for odd \(m\).

### Many dimers

Fix a cut crossing \(c\) marks. Average over the two color choices,
the two grouping phases and independent Z reflections. For a given
orientation the mean before bonuses and deductions is
\(q+(q-1)/2\) or more, also valid for \(q=0\).
Each internal mark gives two potential bonus indicators across the
two orientations, one for each choice of its selected endpoint. An
indicator is usable if the mate lies between successive selected
symbols in that half. At most two indicators per half are unusable.
For an adjacent pair UV in reading order, selecting V fails only if
no V precedes it, so this is the first color change. Selecting U
fails only if no U follows, so this is the last change.

Each usable indicator is paid with probability \(1/4\) conditional
on its orientation. The total covalent cost across orientations is
at most \(c\). Consequently some score is at least
\[
 \tfrac12\left(\tfrac32m-1+\tfrac{2(t-c)-4}{4}-c\right)
   = \tfrac34 m - 1 + \tfrac14 t - \tfrac34 c .
\]
For \(t\ge7\) and a safe cut this reaches \(3(2m+2)/8\).
For odd \(m=t\ge7\) it gives \(m-7/4\), hence an integer score of at
least \(m-1\), also sufficient.

If \(m=t=3\) or 5 and \(m\) odd with no safe cut, the selection rule
implies \(a=m\). The row and column bound gives respectively four
and eight. For three use the three-H lemma. For five choose the
orientation with at least three pairs and lose at most one rung,
giving \(F(3)-1=3\).

We may now assume \(1\le t\le6\) with a safe cut available.

## Even minority count

Write \(m=2k\), \(k\ge2\). Any safe half with at least \(k+1\) of
one color gives \(F(k+1)\ge3(4k+2)/8\). Suppose every safe half is
balanced. There is a safe cut immediately next to a forbidden one
in the cyclic order of antipodal cuts, since both kinds exist.
A dimer thus occurs at the first two or last two positions of one
half. Select the symbol nearest the boundary in that half, and group
from that boundary. Orient the end Z to earn the dimer bonus. This
gives \(F(k)+1\), sufficient unless \(k\) is odd and \(\delta=2\).

In that case \(a>m\), and here \(T=t\). In the full circle choose
\(k+1\) successive majority H's. Count the minority symbols strictly
inside the window, plus any minority symbols covalently joined to
its ends on the outside. Averaged over the \(a\) starts the sum is
\[
                    (km+T)/a .
\]
Indeed each minority symbol is internal in exactly \(k\) windows.
Each dimer adds an outside cost for exactly one start. If
\(T<k(a-m)\), some window has sum at most \(k-1\). At least \(k+1\)
minority H's remain outside after excluding those costs. Pair in
reverse order, with neither extreme rung covalent. This gives
\(F(k+1)\) as required.

Otherwise \(3\le k\le T\le6\) with \(k\) odd. The finite lemmas below
cover \(m=6,\ 3\le t\le6\) and \(m=10,\ 5\le t\le6\).

## Odd minority count

Write \(m=2k+1\). A safe cut gives a choice with \(q\ge k+1\).
If \(k\) is odd then \(F(k+1)=3(2m+2)/8\). Suppose \(k\) is even,
\(k\ge2\). The desired integer score is \(3k/2+2\).
A safe cut with \(q\ge k+2\) suffices. For \(q=k+1\) a single usable
indicator suffices by the two groupings for odd \(q\).

If \(t\ge3\) and there is no usable indicator for that choice,
each mark has its unwanted symbol immediately before the first
wanted symbol or immediately after the last wanted symbol in its
reading. There is room for at most one such mark at either end of
either reading. At one end both readings therefore have such marks.
Add the two unwanted symbols there as an extra rung. They have
opposite colors and cannot be covalent since each already has its
own distinct mate. The switch has lengths \(1,1\), so it joins
even a blocked Z and allows a following Z. This gives the extra one.

### One or two dimers and large odd counts

Let \(t\le2,\ k\ge6\). Assume the preceding safe-cut tests failed.
Every constant-color run has length at most \(k+1\), since a block
of \(k+2\) identical symbols lies in \(k\) distinct half windows
and at most two of those cuts are forbidden.

Pick a mark XY between runs \(\mathrm X^r\mathrm Y^s\). If
\(r+s\le m-3\), at least two half windows contain the whole block
\(\mathrm Y\mathrm X^r\mathrm Y^s\mathrm X\). The chosen mark is
internal and the other mark can forbid at most one of these cuts
(the candidate starts lie in an interval shorter than \(m\)).
In a safe such window the mark is usable whichever color is selected.
Hence \(r+s\ge m-2=2k-1\), giving \(r,s\ge k-2\).

Every half containing this mark internally has at most \(k+1\)
of either color. Otherwise take \(k+2\) or more pairs and deduct
at most one for the other mark, obtaining \(F(k+2)-1=3k/2+2\).
In the half ending at the first Y there must therefore be at least
\(k-1\) Y's before the X run. Likewise the half starting at the
last X contains at least \(k-1\) X's after the Y run. These two
halves overlap just in the chosen dimer and omit two symbols on
the far side.

Start across the dimer. Moving outward, pair \(k-2\) of the central
X's with \(k-2\) central Y's, then \(k-1\) of the further Y's with
\(k-1\) further X's. The far rung is noncovalent by the two omitted
symbols. In the first run use a singleton at each end and group the
interior in twos, costing one group bonus. This allows an L before
the switch. Start the odd second run with a singleton, hence an L
after the switch with no loss. The switch now works for any two
odd lengths. Including the first covalent deduction we earn
\[
 F(k-2)+F(k-1)-2=3k-7\ \ge\ 3k/2+2.
\]
This leaves \(m=5,9\) with one or two marks.

## Finite lemmas and reproducibility

For the four remaining sizes the following table certifies the
stronger bound \(\lceil3(2m+2)/8\rceil\) regardless of endpoints.
Rotate a chosen mark to edge \(0,1\) and rename colors so its symbols
are 0,1. Enumerate every balanced remaining binary word, marking
exactly \(t-1\) disjoint unlike edges among positions 2 through
\(2m-1\). No other mark can meet 0 or 1. As a count check, contracting
the other dimers gives
\(\binom{2m-t-1}{t-1}2^{t-1}\binom{2m-2t}{m-t}\)
possibilities at each fixed \(t\). Rotational duplicates do no harm.

| \(m\) | \(t\) | Required | Cases | Cases needing general search | Failures |
|---|---|---:|---:|---:|---:|
| 5 | 1,2 | 5 | 350 | 2 | 0 |
| 6 | 3 through 6 | 6 | 4,432 | 1,840 | 0 |
| 9 | 1,2 | 8 | 115,830 | 2 | 0 |
| 10 | 5 | 9 | 4,036,032 | 0 | 0 |
| 10 | 6 | 9 | 2,882,880 | 0 | 0 |

For \(m=10\), [half.cpp](half.cpp) recursively emits single symbols
or marked unlike pairs with the remaining counts. It checks for a
safe unbalanced cut, or a safe balanced cut with two bonuses using
the table of moves. Each orientation then has five rungs and two Z's.
For each alternating choice of the two Z positions it adds
\(\max(w+v,u+x)\) at Z and \(uv+wx\) at L. This succeeds in every case.

For the other rows [check_dimers.py](check_dimers.py) first applies
the sufficient safe-cut tests. On all remaining circles it finds a
nested witness as below. It independently verifies the circular order,
ray conditions and bonus count of that witness and checks the actual
coordinates at representative spacings. The algorithm only uses
colors and marked edges, so these witnesses cover arbitrary spacings.
For example, to encode a circle use step 1 for marks, 3 for other
color changes and 4 otherwise. The closing gap is unmarked. A rotation
of the cut or additional ignored H's cannot invalidate a witness.

## Algorithm

[alignment.py](alignment.py) tries all opposite-color pairs as
the outside rung in both orders. The table is indexed by an oriented
interval of the circular H list and two free-ray bits. The value
counts the current rung, ignoring any outside covalent deduction.
Stopping earns one unless the rung is covalent. For every strictly
interior pair in order, try every permitted move, credit one for the
current rung plus its transition extras, and add the subinterval
value with the new mask. Fill in increasing span. At the outermost
level deduct one if the outside arc is a single backbone edge and
the opposite arc contains further H's. With just two H's a covalent
rung is already handled by the stopping rule. This recurrence includes
all schedules above, by induction on the number of pairs.

There are \(O(h^2)\) states, \(O(h^2)\) inner pairs per state and
a constant number of moves per pair. Trace back the winning choices
and draw the coordinates with [realize](sparse.py). Index and
coordinate magnitudes are polynomial. The implementation tries
the small constructions and direct half selections first, stopping
early only upon reaching the target against a valid upper bound.
In the dimer-free case it uses the earlier spacing algorithm.

Run from SquareFold with assertions enabled.

```sh
clang++ -O3 -std=c++17 half.cpp -o .scratch/half
.scratch/half
python3 check_dimers.py
```

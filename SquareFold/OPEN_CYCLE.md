# Opening a cycle at two H ends

**S102.** Let \(m\le M\) be the H counts by parity of the index in
a finite linear HP word. A legal fold on the ordinary square lattice
has unit steps, distinct vertices and both ends free. Only adjacent
H's at nonconsecutive indices score. Put \(U=2m+1+[M>m]\).
Let \(V\) be the score of [solve.best](solve.py).

**Theorem.** We have \(V\ge35\,\mathrm{OPT}/104\) on every word
except possibly when
\[
                 \mathrm{OPT}=U\in\{54,60,66,72,78\}.
\]
A possible exception must have unequal counts, both ends H on
the smaller parity, and a consecutive HH pair. The smaller parity
has \(m\in\{26,29,32,35,38\}\) and is fully saturated in every
optimal fold. In those cases [S101](PREFIX.md) still gives
\(V\ge U/3\) when \(\mathrm{OPT}=U\). In particular the stronger
fraction holds at **all sizes with tied counts**, and on all words
with a P end. No counterexample is known.

## 1. Which words need the construction?

[S101](PREFIX.md#3-ratios) leaves nine possible optimum scores.
The odd ones have \(m=M\in\{28,31,34,37\}\). To reach \(U=2m+1\)
each parity must supply a terminal H. Hence the length \(n\)
is even and both ends are H. Construct a simple cycle on the
**original** word, requiring the last site to be adjacent to the
first. Charge only noncovalent pairs on that cycle. Opening its
last edge gives a legal free-ended fold and adds exactly one
scored contact. If \(n=2m\), use two adjacent rows of length \(m\)
read in opposite directions. This scores \(m-1\) on the linear
word, which suffices.

Otherwise each parity has a missing H somewhere on the cycle.
We describe why the symmetric estimate of [S88](COUPLED_MARKS.md)
applies when the original last and first sites are consecutive.
In particular, no assumption on the existence of PP is needed.

## 2. The two parities can start their clusters at different places

Index the ring modulo \(n\). On each parity, consecutive H sites
at spacing two form clusters. A missing H breaks the circle of
that parity, so every cluster has a first and a last site in
each reading. On X read forward and on Y backward. Place one
singleton first in each odd cluster, then doubles, as in S88.
Write \(x,y\) for the numbers of doubles and \(a=m-x,\ b=m-y\)
for the numbers of units. Choose X to give \(x\le y\). Reverse
both readings for the second calculation.

Take all \(a+b\) cuts of the circular list of first sites of units.
At a cut pair the X units in the following \(b\) positions to the
Y units in the complementary arc in reverse order. Each X,Y pair
occurs exactly once by [the product lemma](BILATERAL.md#units-cuts-and-weights).
Apply the S85 overlap test at the innermost match and charge
\(2+|A||B|\) half contacts per retained match. Add two for every
retained match after the opening with X singleton \(s\), a Y at
\(s-1\), and some member \(j\) of the Y unit with an X at \(j+1\).
These indices include neighbors across the closing edge.

Here are the checks relevant to removing the padding.

* All forward distances are cyclic. Both representatives extend
  inward by zero or two. As in [S85](UNIT_SWITCH.md#symmetric-cuts-with-endpoint-charges),
  a crossing loses twice the number of HH backbone edges in
  its pair of units. An outer or inner cap of length one costs
  at most two half contacts. Two such caps are distinct edges,
  since their paths have disjoint interiors and a cycle with just
  the same single edge twice would have length two. Each charged
  HH edge belongs to its unique unit pair. Thus losses from caps
  and crossings total at most \(2u\) per reading, where \(u\)
  includes the HH closing edge.
* A singleton after the opening starts its cluster. The advance
  into it is at least four, including when the advance crosses
  index zero. Consequently its incoming mark is interior, exactly
  as required by [the S88 drawing lemma](COUPLED_MARKS.md#1-a-drawing-with-an-extra-contact).
  Its proof uses only the two inward lists, marks, gap lengths
  and the caps. The empty space for each cap comes from the
  drawing. No reserved external backbone length is used. The
  implementation [open_cycle.py](open_cycle.py) constructs units
  separately modulo \(n\), then uses the S88 schedules and the
  joined mode of [bilateral.draw](bilateral.py). Even a double
  crossing the index boundary has length two in its own reading.
* Choose every other X in each cluster starting at its first
  in the forward reading. These \(a\) centers have spacing at
  least four around the entire circle. Each X unit contains
  exactly one center in **either** direction. If \(p\) counts
  HH backbone edges incident to centers then \(p\le m\) and
  \(u\le p+2x\). For a given reading, let \(v\) count centers
  preceded by Y. Name the corresponding Y units by their centers.
  These units are distinct. At least \((v-x)_+\) such centers
  occupy singleton X units. For each one, at most three names
  are excluded by opening or overlap, by
  [S88 Section 2](COUPLED_MARKS.md#2-counting-usable-bonuses).
  That argument uses circular order from the previous X
  representative and spacing of centers, both unchanged.

## 3. Four integer comparisons

Let \(h(v)=(v-x)_+(v-3)_+\). The preceding counts give at least
\(h(v)\) bonuses in a reading. The two values of \(v\) sum to \(p\).
The first differences of \(h\) are nonnegative and nondecreasing,
so put \(p_0=\max(0,u-2x)\) and
\(B=h(\lfloor p_0/2\rfloor)+h(\lceil p_0/2\rceil)\).
Summing both readings, paying at most one half contact per cut for
rounding and dividing by two gives the best linear score
\[
 V\ \ge\ 1+\left\lceil
 \frac{m^2+2ab-(a+b)-2u+B}{2(a+b)}\right\rceil .
\]
The initial 1 comes from opening the cycle. This estimate is for the
candidate, so a solver already achieving the required fraction against
\(U\) may skip the candidate.

Enumerate \(0\le x\le y\le\lfloor m/2\rfloor\) and
\(0\le u\le m+2x\). These ranges include all physical cases.
The minimum right side suffices in each row.

| \(m\) | \(U\) | Triples tested | Minimum | \(\lceil35U/104\rceil\) |
|---:|---:|---:|---:|---:|
| 28 | 57 | 4,600 | 20 | 20 |
| 31 | 63 | 5,712 | 22 | 22 |
| 34 | 69 | 7,923 | 24 | 24 |
| 37 | 75 | 9,500 | 26 | 26 |

A second calculation eliminates \(u\) altogether. In each direction
the number of oriented edges entering X is at most \(v+x\), since
each omitted X has only one predecessor. Thus replace \(-2u+B\)
in the numerator by the lower bound
\(2\min_{0\le v\le a}(h(v)-2(v+x))\) for the actual two-direction
contribution before reducing it to \(B\). This also suffices on all
617 pairs of unit counts. In both calculations taking the maximum
over the cuts and readings is polynomial time, and all other solver
candidates are retained.

## 4. Reproduction

Run from SquareFold with assertions enabled.

~~~sh
python3 audit_open_cycle.py
python3 audit_coupled_marks.py
# With the exact tables generated as in STATUS.md
python3 check_small.py 15
~~~

[The audit](audit_open_cycle.py) uses an independent determination
of the cyclic clusters by cutting at a missing site. It checks
all balanced even words with H ends through length 14 and \(m\ge4\),
plus structured and randomized examples at the four target sizes.
Across 1,482 words there were 2,184 occurrences of doubles crossing
the original boundary, 62,528 nonempty plans and 9,524 physical walks
checked by index pairs. Every such plan at the small sizes was drawn.
The existing S88 audit on the ordinary padded mode also passed on
14,545 drawings, covering 85,379 contacts. As a regression test,
the combined solver passed all 65,520 comparisons with exact optima
at lengths 4 through 15. Its smallest observed ratio for positive
optima was one half. This finite observation gives no larger general
guarantee. Formal verification and external review are pending.

# Triangular HP folding

**[Two thirds for every finite linear HP string](THEOREM.md).**
The [moving-window algorithm](mobile.py) constructs a self-avoiding
unit-step fold on the six-neighbor triangular lattice. Its score S
counts unordered nonconsecutive H–H contacts and satisfies
**3S ≥ 2 OPT** and **7S ≥ 5 OPT − 39**. Consecutive H runs, arbitrary
internal P gaps and both P tails are allowed.

**[Read the research paper](Paper/output/pdf/triangular-hp.pdf)** or
open the [LaTeX source](Paper/triangular-hp.tex) and
[reproduction guide](Paper/README.md). [Figure 4](Paper/figures/folds.pdf)
shows three actual solver outputs. The paper includes the full
construction, proof, finite checks and formal verification scope.

To fold a string from this directory, use

```sh
mkdir -p .scratch
c++ -std=c++20 -O3 mobile_solver.cpp -o .scratch/mobile_solver
echo PPHHHPHHPPPHHPPH | python3 -B mobile.py
```

Each output line gives the score followed by the coordinate pairs in
chain order. Run `./replay_mobile.sh` for the computer-assisted proof
and adversarial checks. See [reproduction details](THEOREM.md#7-reproduction-and-scope-of-the-checks),
[saved output](MOBILE_REPLAY.txt) and the [project handoff](STATUS.md).

**[Lean verification complete](Lean/README.md).**
[Ratio.t13](Lean/Ratio/Final.lean) proves both bounds for one polynomial-time
solver over all finite words. Run `cd Lean && ./verify.sh` to check the
proof and audit its axioms. [Nanoda](Lean/NANODA_ACCEPTED.json)
independently accepted the two final theorems and their dependencies.
The executable above is a separate implementation.

## Earlier results

The [previous algorithm](best.py) gave [five eighths at every
length](FIVE.md), [two thirds through 19 H's](SHORT.md),
[two thirds at 81 and from 83 H's onward and a loss of at most
three contacts elsewhere](LAYERS.md), and [10S ≥ 7 OPT − 55](FLEX.md).

[Two thirds with additive loss](FRONTIER.md), [the component
bound](PORTS.md), [asymptotic 12/19](RATE.md) and [three fifths
for all lengths](ENDS.md).

**Large inputs.** [Three fifths for every word with at least
103 H letters](DEEP.md) and asymptotic ratio 99/160.

**Every word.** [Within four contacts of three fifths](STRIP.md)
by a strip construction for arbitrary runs.

**Update.** [Three fifths for every word with isolated H letters](PROMOTE.md)
improves the four-sevenths result below. See the [handoff](STATUS.md).

Research note, 18 December 2026. This starts the 2D approximation
project. The result below concerns **a restricted class**.

A word is an arbitrary finite string of H and P. Use the six steps
\(\pm(1,0),\pm(0,1),\pm(1,1)\) in integer coordinates. A fold is an
injective unit-step walk, one site per letter. Count unordered adjacent
pairs of H sites except for consecutive letters. Both ends are free.

**Theorem.** [The algorithm](rows.py) returns a valid fold on every
word. On every word **without consecutive H letters**, its score S
satisfies \(7S\ge4\,\mathrm{OPT}\). If in addition at most one
internal gap contains just one P, then \(3S\ge2\,\mathrm{OPT}\).
Both guarantees include arbitrary P tails and all finite lengths.

## An endpoint-aware conflict bound

Write h for the number of H letters. Let e count H ends (count
both positions even on a one-letter word), b the number of changes
of letter, and c the number of centers of PHP or HPH, with overlaps.
Then
\[
                     2\,\mathrm{OPT}\le4h+e-b+c.                 \tag{1}
\]
Here is a proof following the conflict idea of Agarwala et al.
Take any fold scoring T. There are \(4h+e\) neighbor incidences
at H sites after removing the chain edges. Of these, \(2T\) reach
another H. Call the remaining incidences conflicts, including those
ending at an empty site.

Each changing chain edge has two common lattice neighbors. For
each, consider the side of the resulting triangle joining an H to
a non-H other than the original edge. Such a side is unique.
Unless it too is a chain edge it supplies a conflict. Each exception
is at the center of PHP or HPH and each such center accounts for
at most two exceptions, one per incident edge. A given conflict
can be supplied at most twice, since it belongs to two elementary
triangles and in each triangle only one other edge crosses from H
to non-H. Thus there are at least \((2b-2c)/2\) conflicts.

For isolated H letters with \(h\ge2\), let L count internal gaps
of at least two P's. Then \(b=2h-e\) and
\(c=(h-e)+(h-1-L)\). In particular
\[
               2\,\mathrm{OPT}\le4h+e-1-L\le4h+1-L.            \tag{2}
\]

## Routing rule

For a horizontal edge from \((i,0)\) to \((i+1,0)\), a single P
can be placed at \((i,-1)\) below, or at \((i+1,1)\) above.
For a gap of length \(n\ge2\), use two consecutive exterior
columns \(t,t+1\). Go out along the first and back along the
second. Below, use depths 1 through \(\lceil n/2\rceil\) and
then \(\lfloor n/2\rfloor\) through 1. Above, interchange the two
lengths. The rung is horizontal for even n and a positive diagonal
for odd n. Below, the allowed t's are \(i-1,i\), above they are
\(i,i+1\), by adjacency of the first and last sites. Below with
\(t=i\) one can also end at \((i+2,0)\). Rotations, reversal
and exchange of coordinates preserve the rules.

Let g be the number of positive internal gaps among the \(h-1\)
H-to-H gaps. Exactly \(h-1-g\) H edges are covalent when \(h>0\).

## A rhombus and a column

For \(h\ge4\), the first four H sites in order are
\[
             (0,1),\quad (0,0),\quad (1,0),\quad (1,1).
\]
Continue along \(x=1\) in increasing y. Route the prefix left
from \((0,1)\) and the suffix up from the last H. Each zero gap
uses its direct step. Other gaps use the routing rule as follows.

* The first gap uses \(x<0\) in rows 0 and \(-1\). For one P use
  \((-1,0)\). For longer gaps go left in row 0 for the floor
  half, then back in row \(-1\) for the ceiling half.
* The second gap uses \(y<0\) in columns 0 and 1.
* The third uses \(x>1\) in rows 0 and 1.
* From height y to \(y+1\), starting at \(y=1\), go right for odd
  y and left for even y. On the right use rows \(y+1,y+2\),
  on the left use \(y,y+1\). The single P uses the ordinary tip.

All these interiors are disjoint. The rightward strips start at
row 2 and the leftward strips at row 2, separated from the prefix
in row 1. Successive strips on the same side advance by two.
There are five H edges on the rhombus and at least one new edge
per additional H. Subtracting the covalent edges gives
\[
                             S\ge g+2.                           \tag{3}
\]
For \(h=3\) put the H sites at \((0,0),(0,-1),(1,0)\).
The first detour goes left in rows 0 and \(-1\), the second down
in columns 0 and 1. The prefix extends up and the suffix right.
For \(h=2\) take one horizontal edge with the detour below it
and tails extending away horizontally. With fewer H letters
use a straight line. These cases attain all possible H edges.

## The two-row fold

For \(h\ge2\), greedily match disjoint neighboring pairs of gaps
of types zero and long (at least two P's), in either order, from
left to right. Let u count unmatched long gaps. Insert one vacant
H slot into each unmatched long gap. Arrange the \(N=h+u\) slots
along the lower row \(y=0\) from x zero to \(\lfloor N/2\rfloor-1\),
then along the upper row \(y=1\) from \(\lceil N/2\rceil-1\) down
to zero. Use the actual H slots in that order. A vacant slot here
means only that it is not an H. Both tails run left along their rows.

On the lower row associate column i in the exterior with the slot
interval from i to \(i+1\). A single P uses this column. An unmatched
long gap spans two intervals and takes both columns. A matched long
gap spans one interval and takes its column and that of its matched
zero gap. These choices are disjoint. On the upper row rotate the
rule by 180 degrees. If a zero gap lent its column across the turn,
use the corresponding column just beyond the end of the row. It is
still free since the turn itself stays in the two central rows.

There is just one H-to-H gap across the turn. Write its endpoints
as \((i,0),(j,1)\), and its P count as n. Take
\(a=\lfloor(n+j-i)/2\rfloor\) sites to the right in row zero, then
\(n-a\) sites in row one in reverse order from \(j+n-a\) down to
\(j+1\). The joining displacement has y coordinate 1 and x coordinate
0 or 1. With no vacant slot at the turn \(j-i\) is 0 or 1.
With a vacant slot, \(-1\le j-i\le2\) and \(n\ge2\).
Thus \(0\le a\le n\) in both cases and the path is simple.

The two full rows have \(2N-3\) edges, of which \(N-2\) are
horizontal. Each vacancy removes at most four. After subtracting
covalent H edges,
\[
                   S\ge 2N-3-4u-(h-1-g)=h+g-2u-2.             \tag{4}
\]
The bounds (3) and (4) apply to arbitrary words with \(h\ge4\).

## Combining the bounds

Take the better fold, also trying the reversed word and reversing
its path back. On isolated H's, \(g=h-1\) and \(u=L\).
For \(h\ge4\), multiplying (3) by six and adding (4) gives
\[
 7S\ge 6(h+1)+(2h-3-2L)=8h+3-2L\ge4\,\mathrm{OPT}+1.
\]
If at most one gap has length one then \(L\ge h-2\), so
\(2\,\mathrm{OPT}\le3h+3\le3S\) by (2) and (3).
The small cases were settled above. Each walk is constructed in
linear time. Sorting the occupied H coordinates and testing six
neighbors per site by binary search suffices for deterministic
\(O(n\log n)\) time on a word RAM. The reference Python code
uses a set instead. All coordinates have magnitude at most \(n+1\)
and even pairwise scoring gives polynomial bit complexity.

A useful further test for **general** inputs follows from (1) and
(4). Since \(b\ge c\) by counting incidences with changed edges,
\(2\,\mathrm{OPT}\le4h+2\). Thus \(3(g-2u)\ge h+8\) suffices
for a two-thirds ratio.

## Why the order matters

Assume positive P tails and \(2m+1\) H letters with alternating
long and single gaps. Read from the long end. The slots from zero
through \(3m\) have vacancies exactly at indices 1 modulo 3. Thus
the lower row has vacancies at x equal to 1 modulo 3 and the upper
at x equal to 2 modulo 3. At least \(\lfloor m/2\rfloor\) diagonal
edges join vacancies, so (4) subtracted them twice. For odd m the
rightmost lower slot is also vacant and has degree two, saving two
more units. The score is at least \(5k-1\) when \(m=2k\) and
\(5k+3\) when \(m=2k+1\). Equation (2) with \(e=0\) bounds OPT
by \(7k+1\) and \(7k+5\), respectively. Hence for every \(m\ge10\)
this family also has ratio at least two thirds. The long lengths
need not agree.

## Scope and replay

Run `python3 -B checks.py` in this directory. The tests enumerate
all 2,047 words through length ten and compare against every possible
contact map obtained by self-avoiding walks with first step fixed by
rotation. There are 12,795 distinct maps at length ten. Additional
checks cover 97,656 gap lists of lengths zero through seven over
\(\{0,1,2,3,8\}\), all four tail choices on \(4^6\) gap lists,
alternating families and long detours. These checks complement the
proof. They are not a formal verification.

For all H's the two-row fold gives only \(h-2\) contacts,
while dense rectangles can approach \(2h\). Additional folds must
exploit consecutive H's. The other weakness of (4) is charging four
edges per vacancy even when vacancies can be aligned. The alternating
example illustrates a concrete saving available from their positions.

The published comparison point is improved arrow folding, 6/11 in
Corollary 2.4 of [Agarwala et al., SODA 1997, pp. 390–399](https://dblp.dagstuhl.de/db/conf/soda/soda97.html)
for large H counts. See also [Istrail and Lam, Theorem 3.2](https://cs.brown.edu/courses/csci2840/spring-2025/resources/ch2/istrail_lam.pdf#page=18).
The [Islam and Rahman analysis](https://link.springer.com/article/10.1186/1748-7188-8-30)
uses an expected H-run length from integer partitions. It does not
provide a guarantee for every input.

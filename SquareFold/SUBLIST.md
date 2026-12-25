# Skipping H sites and combining runs at any scale

On a linear HP word of length \(n\) let \(h\) be its H count, and
let \(m\) be the smaller count by index parity. Append two P's for
even length and three for odd, obtaining an even circle of length
\(N\). A **selection** is any subsequence of H sites in circular
order. All unselected letters still have their original unit steps.

**Theorem.** In \(O(n+h^2\log(h+1))\) time and \(O(n+h^2)\) space,
[sublist.py](sublist.py) constructs a single walk whose score \(V\)
satisfies all the following bounds simultaneously. No selection
needs to be supplied or enumerated.

1. On **every** selection with no two sites consecutive on the
   backbone, the best of the [seven estimates](RUN_GROUPS.md) over
   all cuts applies, with the actual gaps between selected sites.
   This includes the interval and clipping bounds in that proof.
2. Take **any** selection whose maximal runs of one index parity
   have sizes at least two, with \(r\ge2\) runs per parity. If
   \(l_1\le\cdots\le l_{2r}\) are their sorted sizes, then
   \[
              V\ge\sum_{i=1}^r l_i+\lfloor(r-1)/2\rfloor.          \tag{1}
   \]
   This allows arbitrary HH edges, including between selected sites.

In particular (1) applies if the circular H list can be partitioned
into \(2r\) intervals with alternating designated parities, each
containing at least two H's of its designated parity. Count those H's
in each interval to obtain the sizes. For every integer \(t\ge2\)
we have the sufficient condition for three eighths
\[
       rt-\sum_{i=1}^{2r}(t-l_i)_+ + \lfloor(r-1)/2\rfloor
                     \ \ge\ 3(m+1)/4 .                           \tag{2}
\]
Only deficits from the chosen size \(t\) enter this test.
Indeed the first two terms never exceed the sum of the smaller half,
and achieve it at \(t=l_r\). Use the [original degree bound](SPARSE.md)
\(\mathrm{OPT}\le2m+2\). Any early exact return in [solve.best](solve.py)
also achieves three eighths.

For example, let \(r\ge3\), \(u\ge1\). Start with alternating groups
of \(3u\) sites per group, \(r\) groups of each parity. Insert up to
\(ru\) H's of one parity and **any number** of the other anywhere in
the circular list. Allow all physical spacings consistent with parity.
The original groups are a selection with \(t=3u\) and \(m\le4ru\).
The extra term in (2) is at least one. The target follows even if the
insertions split some groups into singletons and leave others intact.

A different application of part 1 allows uneven groups. Suppose a
selection without consecutive sites has at least \(25m/28\) sites
of each parity, \(r\ge5\), and the sizes minus one are all in
\([D,3D]\) for some \(D>0\). Then
\[
 V\ge (21/25)(25m/28)+(4/25)r \ge 3(m+1)/4
\]
by the product inequality. Thus more than a tenth of the minority
sites can be left out of the plan even under this range of sizes.

## Drawings optimized

At each rung the H's lie at \((0,0),(1,0)\) after translation.
Everything higher is empty. A mask \(f\) records which outside rays
on their row are clear, left bit 1 and right bit 2. A clear ray can
always be forgotten. Rungs are nested, with two positive advances
\(d,e\) of the same parity, skipping arbitrarily many sites.
Use the following moves of [CHAIN.md](CHAIN.md), [WEIGHTED.md](WEIGHTED.md)
and [CAPACITY.md](CAPACITY.md). A bonus counts contacts beyond the rungs.

* For odd advances both at least three, P restores both rays. Also,
  for any odd advances, a one-row switch is possible if each side
  longer than one has its ray clear. It earns one bonus per such side
  and gives back exactly the rays of the unit sides. This follows
  directly from the horizontal excursions on each of the two rows.
* For even advances, L restores both rays when both lengths are
  at least four. Otherwise it preserves the input rays and also
  restores every side of length two.
* For even advances a rightward slide Z needs the right ray and,
  if \(d>2\), also the left. It earns one bonus and gives back the
  right ray if \(e=2\). Allow its reflection.
* With both lengths even and at least four, use either or both hooks H.
  Each hooked arm needs only its **own** clear ray and an intervening
  H at odd distance at least three from each end. The other arm can
  use an ordinary height-four link, entirely above the starting row.
  Each hook earns one bonus and two together earn three. Both rays
  finish clear.
* For a double M on the right, an intermediate H splits \(e\) into
  \(b+s\) with \(s\ge2\) even. If \(d\) is odd require \(d\ge5\)
  and \(b\ge3\). If even require \(d\ge4,\ b\ge2\) and at least
  one of the right ray, \(d\ge6\), \(b=2\). Earn one bonus, restoring
  the right ray if \(s=2\). Allow the reflection.

The outside and inside caps are ordinary U paths. A cap of one step
is allowed. It uses the horizontal edge itself and gives zero for
that rung. All other rungs earn one. The extra contacts remain
noncovalent. For a one-row switch or hook the counted same-arm gap
is at least three, and the complementary arc contains at least one
step on the other arm and both intervening arcs. A slide bonus is
separated on each arc by an even advance and at least one step.
The double bonus toward the new rung is separated by \(s\) and at
least one step, with the other arc passing the old rung. The cross
edge of two hooks is internal on both arms. Each bonus includes
a new vertex and is distinct from every rung. The cited coordinate
rules therefore apply with unit caps as well. Delete just the padding
after [drawing](sparse.py).

## Interval search

For every ordered pair of opposite H's \(i,j\) store the best value
anchored at this rung for each of the four input masks. The inward
length is \(j-i\bmod N\). Charge the rung unless that length is one.
Either stop, or choose a legal move, adding its bonus and the optimal
value from the new mask and the next rung. This is an induction on
the number of H sites in the interval. At a root with mask 3 subtract
one if its **outside** length is one. If there is no root, draw straight.

The speedup over enumerating all new pairs uses twenty maxima per
circular interval of H ranks. Each maximum stores a witness.

* Eight are over all anchors inside the interval in order, indexed
  by input mask and left parity.
* Four more require an H two steps **before** the left endpoint
  for mask 1 or two steps **after** the right endpoint for mask 2.
  These tests are on the full padded circle.
* Four per side force that endpoint to be exactly the corresponding
  end of the interval. This already fixes the required parity.

For each interval combine its own anchor, if eligible, with the
maxima from dropping either end. For a fixed end drop only the other.
Fill in order of increasing span. Given minimum advances along
the arms, two binary searches find the remaining rank interval.
The parity index enforces the two required advance parities.
An exact advance uses a fixed-end table after checking that the
required site exists. With both advances exact, look up the anchor
directly. Empty entries are distinguished from score zero.

Every move reduces to constantly many such queries. In particular
a length-one side of a switch and a length-two side of a link
or slide can be fixed. Where a query promises fewer rays than
the drawing actually provides we can use that drawing unchanged.
For a hook take the earliest admissible intermediate site, then
require at least three more steps. For a double with no ray promised
at output, take the earliest admissible first partner, then require
at least two more steps. Treat the exception \(b=2\) separately.
To **restore** the right ray, the first partner must be exactly
two before the new right endpoint in the inward reading. Use the
second family of maxima with the same minimum advances. The looked-up
partner is then at least as far as the earliest admissible one and
has the correct parity. For the exception \(b=2\), fix \(e=4\)
directly. The left version reverses these directions. This accounts
for every legal double, even if the first partner skips many H's.

These queries cost \(O(\log(h+1))\) per anchor on logarithmic-bit
indices. Trace back the chosen moves and draw in linear time. This
proves the stated bounds including the linear scan of the input.

## Consequences for selections

The seven estimates use a subset of the moves above on selected
lists, with P between blocks. Their caps are nonunit.
This proves part 1. For part 2 use the [marked reflection
argument](MIXED_RUNS.md#exact-sum-of-guaranteed-scores) on the
selected H's, marking precisely the boundaries with an actual
unit step. The argument uses only P, one-row switches, slides,
even links, and skipping rungs. Their lengths are the distances
in the original word. Thus the search achieves at least
\[
 V\ \ge\ \frac Zr+r-\frac1r\sum_{b=0}^1 h_b(r+1-h_b)
\]
where \(h_b\) counts marked boundaries before color \(b\) and
\(Z\) sums the smaller size over all opposite pairs of runs.
In every reflection the sum of the \(r\) smaller members of its
pairs is at least the sum of the \(r\) smallest sizes overall.
Every opposite pair occurs just once. Hence
\(Z/r\ge\sum_{i\le r}l_i\). The remaining gain is at least
\(r-2\lfloor(r+1)^2/4\rfloor/r\), which rounds up to
\(\lfloor(r-1)/2\rfloor\) for \(r\ge2\). This proves (1).
No smaller optimum or degree bound for a selected word has been used.

## Audit

[check_sublist.py](check_sublist.py) uses a slower recursion trying
all next pairs and all intermediate partners, including both unit
caps. It computes scores independently, then checks the positions,
step lengths and every claimed bonus edge by its original pair of
indices. It also enumerates selections on all words through length
eleven and tests the estimates on longer examples. Reproduce with
the commands in [STATUS.md](STATUS.md#reproduction).

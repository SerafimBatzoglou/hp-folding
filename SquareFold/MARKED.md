# Marked parity gaps and a product bound for unbalanced strings

Consider a finite linear square HP word. Let X be the parity with
\(a\) H sites, Y the parity with \(m\) H sites, \(a\ge m\ge1\).
Let \(h=a+m\) and let \(u\) be the number of HH backbone edges.
Use the usual even circle by appending two P's at even length and
three at odd length. Compute gaps between consecutive sites in each
parity list, reading X clockwise and Y counterclockwise. The
one-site list has a single gap going once around the circle.

**Definition.** Label a gap of two steps S for HPH or T for HHH.
For any longer gap mark the first interior residue if it is H
and the last interior residue if it is H. Encode these two bits
with weights 1 and 2 respectively. Read the mark positions in
the indicated direction. Use increments and symmetric credits
\(K(i,j)\) as follows.

| Label | Increment | 0 | 1 | 2 | 3 | S | T |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 2 | 0 | 2 | 0 | 0 |
| 2 | 0 | 0 | 0 | 2 | 2 | 0 | 0 |
| 3 | −1 | 0 | 2 | 2 | 4 | 0 | 2 |
| S | −1 | 0 | 0 | 0 | 0 | 0 | 0 |
| T | −1 | 0 | 0 | 0 | 2 | 0 | 1 |

For a list, keep a counter between zero and two, adding each
increment and clipping the result to that range. Record an overflow
when the unclipped result exceeds two. For the **cyclic** version
start at zero and repeat the list until the final value equals the
starting value for that pass. Use just this final pass. The update
for a whole pass is monotone, so pass endpoints increase weakly
to a fixed point in the three-element set. This gives consistent
counters across the seam.

Write \(P,Q\) for the cyclic overflow counts for X and Y respectively.
Define
\[
 D=mP+aQ-PQ,\qquad
 K=\sum_{i\ \text{an X gap}}\sum_{j\ \text{a Y gap}} K(i,j).
\]

**Product theorem.** The polynomial algorithm [marked.py](marked.py)
returns a legal walk with score \(V\) satisfying
\[
       2hV \ \ge\ 3am-h-2u+K-\min(4u,4h,K)-D.                    \tag{1}
\]
This applies to arbitrary spacings, arbitrary counts and both
free ends. The right side is computable in linear time using the
two six-entry histograms. One consequence is the [theorem on
isolated H sites](ISOLATED.md). There are also useful interval
guarantees below.

## An arm lemma

Take \(t+1\) rungs using consecutive H's of a fixed parity
on each of two disjoint arms, with the two arms of opposite colors
on the padded circle. Their \(t\) advances are positive and even
on each arm. Use the labels above **in the reading directions**.
Let \(d\) count positions where either of the two counters,
now starting from zero, overflows. Count simultaneous overflows
once. Let \(k\) be the sum of the credits for corresponding positions
and \(c\) the number of covalent rungs. There is a drawing earning
\[
                          2V\ge 3t+2-2c-d+k.                     \tag{2}
\]
All letters on the arms and both caps are included. In particular
one unit cap costs just its one covalent rung.

### Moves

Use the [marked moves](LEDGER.md#geometry-of-the-bonus-table)
with the [middle-H refinement](ROTATION.md#local-scores).
For clarity, a mask consists of the outer rays at the left and
right ends of the current horizontal rung that are guaranteed free.
The entire area above is free. A move earns one rung and a bonus.
Let \(l_1,l_2,r_1,r_2\) be the two mark bits on each long gap,
both zero on a short gap. A short gap is S or T.

* Slide right when the right ray is free and the left gap is
  short or the left ray is free. Earn bonus \(1+l_2+r_1\).
  Retain only the right ray if the right gap is short, otherwise
  neither. Allow the reflection.
* When both gaps are long, the height-four link restores both
  rays and earns \(l_1r_1+l_2r_2\) without using either ray.
* On either side of a height-two link, a short gap goes straight
  up and gives a clear ray. A long gap can spend its ray with
  the upper loop, using its first mark for a contact, or, when
  its incoming ray is free, take the lower loop keeping the ray
  free and using its second mark. Add the two used bits as
  bonuses. Also add one if the middle sites across the two arms
  are both H, meaning a used bit of one or a T on each side.

These are the unit paths of [ledger.py](ledger.py). The slides'
diagonal contacts cross an even gap and an odd arc. The same-arm
contacts from marks span at least three backbone steps. The
cross contacts at interior levels have both ends internal to
the advances. In particular they remain noncovalent with a unit
cap. The lower and upper U paths touch only the rungs on their
boundary levels. Removing the padding gives the required linear
walk.

### Keeping two drawings

It suffices to maintain **two complete schedules for the same
prefix**, allowed to coincide, with total bonus \(B_1+B_2\)
at least \(t-d+k\). The better one then has twice its bonus at
least this quantity, proving (2). The two schedules can make
opposite choices about when to spend a free ray. Their individual
scores need not stay close to one another.

For each of the ten unordered pairs of masks keep a lower bound on
\[
                           B_1+B_2-t+d-k
\]
achievable with those promises. Each entry has its own witnesses.
Initially all entries are zero since the opening gives both rays
and unused promises may be dropped. Upon reading the next pair
of labels do the following.

1. Update the counters. Let \(z\) be one if there is an overflow
   on either side, zero otherwise, and \(w\) the column credit.
2. From each finite entry \(v\), apply one available move to each
   schedule independently, with bonuses \(b_1,b_2\). Offer
   \(v+b_1+b_2-1+z-w\) to the resulting pair of masks and all
   weaker promises. The two schedules can exchange names.
3. Maximize each entry separately. Drop values below −1 and replace
   any value above one by one.

All operations retain attainable lower bounds. The rung positions
along the chain and the next advances are the same for both
schedules. Their grid coordinates may differ, which is harmless
since moves are translated from their own current rungs. No prefix
from one drawing needs to be joined to a suffix from the other.

[check_marked.py](check_marked.py) starts at the initial vector and
the two zero counters, and closes under all 36 pairs of labels.
It checks at each step that the entry for two empty promises is
nonnegative. There are **170 states and 6,120 transitions**.
Induction proves the lemma at every length. An independent replay
uses the geometric move descriptions of [check_ledger.py](check_ledger.py),
an explicit credit table and ordered pairs of actual output masks.
It retains scores from −2 to two and carries no downward closure
of promises. It checks the maximum is nonnegative after every
transition. There are 2,932 states and 105,552 transitions.

## Every ordered pair appears once

Consider all \(h\) cuts of the H list. After each cut take the
next **\(m\)** symbols as the first part, the remaining \(a\) as
the second. Pair all X sites in the first part, reading forward,
against all Y sites in the second part, reading backward. Their
counts agree since both equal \(m\) minus the Y count in the
first part. These pairs form one group with the hypotheses of (2).

Every X site occurs in exactly \(m\) first parts. For a fixed
occurrence of X at H rank \(i\), the cuts putting it in the first
part are \(j=i-m+1,\ldots,i\) in an unwrapped reading, with \(j\)
the first rank after the cut. Let \(A(j),B(j)\) be the X and Y
counts before rank \(j\), extended to all integers by periodic
increments. Its partner's index in the cyclic Y list numbered
**forward** from zero is
\[
               B(j)-1-(A(i)-A(j))=j-1-A(i)\pmod m.
\]
It therefore gets every Y exactly once. This extends the
[equal-halves correspondence](ROTATION.md#proof) to unequal counts.

Summed over the cuts there are \(am\) rungs, of which exactly
\(u\) are covalent. Each nonempty list of \(q\) rungs contributes
\(3q-1\) before the corrections in (2). Allowing empty cuts gives
a lower bound \(3am-h\) for this sum. Each transition starts at
a different rung pair and sees that pair's outgoing gaps. Starting
each counter at zero can only decrease future overflows relative
to the corresponding cyclic run. At most \(mP+aQ-PQ=D\) of the
full ordered pairs would see either overflow.

## The missed credits

The outgoing gaps at the last pair of each cut are omitted, so
at most \(4h\) credit is missing. To also get the bound \(4u\)
split each credit into a near and a far part.

* Two long gaps receive two for each common mark position. Assign
  the first-position credit to the starting rung, and the second
  to the ending rung.
* A T against a doubly marked long gap gets one at each end.
  Two T's get half at each end.

Over the full product of gaps, their starting rungs run through all
pairs once, as do their ending rungs. Compared with this product
a cut loses only the near credit at its last rung and the far
credit at its first. Each such loss is at most two.

If a last rung \(X_i,Y_j\) loses near credit, the next residue
after \(X_i\) and the one before \(Y_j\) in clockwise order
are H. Both are incident edges of type XY. From \(X_i\) to \(Y_j\)
the H list is \(X\,Y^*X^*\,Y\), since the cut between the parts
occurs there. Thus the two XY edges are the same edge or consecutive
in the cyclic list of covalent XY edges. There are at most two
ordered choices per such edge, and each choice fixes the rung.
For a first rung, reverse the role of the two parts in this argument.
The clockwise pattern from \(Y_j\) to \(X_i\) is \(Y\,X^*Y^*\,X\).
A lost far credit requires two identical or consecutive covalent
YX edges. In total at most \(2u\) losses of size at most two occur.
Combining the three bounds on missed credit and summing (2)
proves (1).

## Interval test with marked gaps

In the [cap theorem](ADJACENT.md), use the present increments
for the interval test instead of the old ones. In detail let
\(U\) be the degree bound, \(G=\lceil3U/8\rceil\),
\(q=\lceil2G/3\rceil\), and \(s=\lfloor3q/2\rfloor-G\).
If \(m\ge3\) and every circular interval of at most \(q-1\)
gaps on either arm has increment sum at most two, the exact
three-eighths ratio holds when
\[
                     (q-1)h+u/(1+s)<am
                       \quad\text{or}\quad a\ge m+4.
\]
Indeed that proof chooses one group, consecutive within each parity,
with at most \(s\) unit caps in the first case. On either arm the
counter cannot overflow, so (2) gives at least
\(\lfloor3q/2\rfloor-s\) contacts. The other case uses exactly
the same arithmetic and [adjacency bound](ADJACENT.md) as before.
The increments do not depend on the reading direction. For words
without HH the stronger half-circle conclusion of [EXCESS.md](EXCESS.md)
still applies.

## Optimization and checks

The table in [marked.py](marked.py) stores the best continuation
for each clockwise interval from an X site to a Y site and each
ray mask. Stop with the upper U, or take the next X and Y in
their readings if these stay in disjoint order and optimize
the next move. The interval strictly decreases at every step.
Start at any such pair with both rays free and deduct a possible
covalent lower cap. This includes every nonempty group used in
the proof and reconstructs the best walk. Empty products have
optimum zero. With sorting by interval size, the algorithm uses
\(O(n+h^2\log(h+1))\) time and \(O(n+h^2)\) space.

[audit_marked.py](audit_marked.py) checked 8,111 walks including
6,182 with unequal counts. Over their cuts it checked all 496,383
rungs for uniqueness and completeness and compared the actual
credits and overflows against both deductions. A separate direct
search checked 13,383 prefixes. The new interval test included
139 examples that failed the previous gap condition. The updated
[solver](solve.py) passed all 65,520 exact comparisons at lengths
four through fifteen.

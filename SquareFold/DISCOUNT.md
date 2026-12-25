# A matching bound for arbitrary short gaps on both arms

The model is the ordinary square lattice. Both ends are free and
only nonconsecutive adjacent H pairs score.

**Drawing theorem.** Choose any nonconsecutive subset of H sites,
in cyclic order with the [S69 padding](SIDE.md). Use either index
parity as X and the other as Y. There is **no spacing condition**
beyond nonconsecutiveness. Match centers X to single Y sites (L)
or two-step Y pairs (S), with the [usual nesting](PRICED.md).
Keep whole units. Inside each block of a single orientation,
regroup the used Y sites by putting the singleton first in every
odd cluster of consecutive two-step gaps and then taking pairs.
We require that the grouping have the original numbers of L and S.
This always holds for a submatching of the greedy units of S69.

Give each L weight three and each S weight four. Read the matching
inward. In every block scan the successive triples \(a,b,c\) of
used X sites. Deduct **one** when both conditions hold.

1. The advance from \(a\) to \(b\) has length two.
2. The advance from \(b\) to \(c\) has no hook. A hook is any H
   in the original word dividing this advance into odd lengths
   at least three each.

Triples may overlap. Let \(K\) be the maximum adjusted weight,
over all orientations, selections and nested plans, for the chosen
X parity. [discount.py](discount.py) computes \(K\) exactly and
constructs an injective unit-step walk of the full word with score
at least \(\lfloor K/2\rfloor\). Time and space are quadratic.
As in S69, with two H endpoints and even length at least four,
the analogous maximum on the **unpadded** circle, requiring a
selected gap at least three over the seam, gives one more contact.

This gives a sufficient test on every HP word, including words
with HH. Take the better bound over both parities and both closure
choices when available. Compare to \(3U/8\) with the degree bound
\(U\) on the **original** word. The new candidate is included in
[solve.best](solve.py) when the previous candidates have not yet
met that bound. Its early exact return remains sufficient on its
own family. The unrestricted three-eighths problem remains open.

## Consequences for the approximation ratio

For any fixed selection with \(x,y>0\), consider the maximal X
runs between consecutive Y's. Count a short X gap of two **once
per side** on which the run contains at least one further X.
Call the sum \(D\). An entire two-site run costs zero, a short
gap at the end of a longer run costs one, and an internal short
gap costs two. There is no charge for the Y gaps.

**Theorem for small \(D\).** Suppose there is no HH and the whole
padded H list has \(D\le2\) for one choice of X. Then the combined
algorithm attains three eighths of optimum except possibly when
all the following hold.

* The counts differ and \(x<y\) or \(x=y+1\).
* The minority count \(m\ge19\) is one modulo four with a minority
  H endpoint, or two modulo four with **two** minority H endpoints.
* The ends are not opposite-parity H's.

In particular **all balanced words** with this condition are
covered. Allow arbitrarily many whole X pairs. In addition one
can have an internal short gap at any location in a longer run,
two short gaps at run ends in any combination, or a run of three
X's at distances two and two. No distance test on the neighboring
Y's is needed. This extends [S70](HEAVY.md).

**A result allowing linearly many short gaps.** More generally
let any selection have \(y=m\), the original smaller count, and
\(x=m+d,\ d>0\). Let \(s\) count the greedy Y pairs and let
\(B=m-s\). A sufficient condition is
\[
               BD < d(4B-m) + m+B - 4(m+d).                       \tag{1}
\]
In particular if \(d<m/8\), it suffices to have \(D\le2d-6\).
Indeed \(4B-m\ge2B\), \(7B+m\ge 9m/2>4(m+d)\). The Y sites
can be spaced arbitrarily. This criterion can require many fewer
surplus centers than deleting a center at each short gap. For
example take \(m=10d\), \(d>7\), and \(2d-6\) three-site X
runs with exactly one short gap apiece, all other X runs ordinary.
There is room for these runs and for a separating Y after each.
Bringing this same choice of X down to the S69 condition by X
deletions alone would require at least \(2d-7>d\) deletions.

## Drawing proof

Use the [S69 finite induction](SIDE.md#finite-induction), with
three changes.

* After an X advance of two, permit every next label. Charge one
  less on the new letter if that next label is two or four. Label
  six is used for an advance with a hook. Label four means any
  other even length at least four. A switch also avoids the
  deduction. Thus the total charged weight is exactly the stated
  adjusted weight for the chosen reading.
* A center may now consume up to **four** pending Y sites. Use
  the last site as usual. Use any earlier one as the first
  partner or only the last as a single. Sum the corresponding
  advances to and between the used sites. A skipped pair, for
  example, adds its full length to the next advance. The same
  local paths remain valid. Within a block all Y distances are
  even. At a switch skipping Y sites lengthens the first odd
  distance by an even number.
* The physical optimizer uses the same four-site allowance,
  retaining up to two unused Y sites at exit. The actual advance
  still starts at the last site used. A switch can still use
  [S68](ONE_TURN.md) with a pending partner. It begins at a
  switch then uses a single short X advance, so neither of its
  two letters qualifies for a deduction.

As before, before feeding a letter there is at most one X and
at most two Y's pending. After feeding it there are at most two
and four respectively. Add twice the score obtained by any
sequence of permissible moves to the balance, which has already
been reduced by the new charge. Retain the maximum for each
interface and suffix pair, discard balances below \(-4-4|I|\)
where \(I\) is the pending X list, and cap each at \(2+(v\bmod2)\).
These operations only discard options or weaken lower bounds.
At every switch require all X's used. The initial state, ray
masks, vertical interface, truncation of gaps, and saved value
for the special switch are exactly as in S69. The last X label
records whether the **next** advance can incur a deduction.

Both implementations close the finite set of reachable states
and verify after every edge a record with no X pending and
balance at least \(-1\). This proves the floor by induction for
streams of every length.

| Implementation | States | Transitions |
|---|---:|---:|
| [Python](check_discount.py) with dominance pruning | 151,702 | 1,668,713 |
| [C++](audit_discount.cpp) with separate recursive search | 257,347 | 2,830,808 |

The C++ search uses all masks, shares a suffix buffer across
records and weakens a delayed odd X advance to three. Python
has explicit suffixes and carries that length information.
In [priced.optimize](priced.py) the remaining Y count must be
between one per remaining X and four per remaining X plus two
left over. Every successful witness of the induction meets those
bounds. [hook_pairs.realize](hook_pairs.py) uses actual distances
and actual hook sites, which include any promised hooks. All
unselected residues are drawn by the paths of S69. Closure,
deletion of padding and the unpadded endpoint credit are unchanged.

## Maximizing the adjusted weight

Use a circular interval of still available residues, with the
left end moving forward and the right end moving backward.
Start at every interval of length \(N-1\) on the even ring of
length \(N\), with no previous pair. This covers each possible
plan because there is at least one unused site over the outer
gap. To save time long P runs may be shortened just for the
search to two or three P's of the same parity. This preserves
the gap tests at one and two and preserves the presence of
hooks. Use original indices for the output.

Skip either end, or take two H endpoints of opposite parity
as X and the first Y. Optionally take a second Y two steps
farther into the interval. After taking a pair remove the next
neighbor on each arm as well, so no two selected H's can be
consecutive. The minimum interval lengths for a single and
double are four and six, giving a final gap of at least three.
These choices cover every nested plan with the canonical Y
grouping. There is no requirement to use any particular H.

The state is zero before any pair. Otherwise the sign identifies
the X arm, positive for left, negative for right. The magnitude
is \(4b+c\).

* \(b=1\) when the Y boundary is exactly two steps past the last
  used Y. When orientation is unchanged and this bit is set,
  taking a single would put an L after another unit in the same
  two-step cluster. Forbid that choice. Any skip on this arm
  clears the bit.
* \(c=1,2\) mean the X boundary is exactly two steps past the
  previous X, respectively without and with a two-step advance
  into that previous X. At \(c=3\) a short advance still needs
  to be checked for a deduction, but at least one site has been
  skipped. Zero means neither test remains.
* Skipping on the X arm takes \(1\) to zero and \(2\) to \(3\).
  From \(3\) stay at \(3\) unless the **previously** skipped
  residue is H of the partner parity, in which case clear to
  zero. The delayed test avoids accepting a hook adjacent to
  the next X. The first skipped residue has the center parity,
  so a tested H of partner parity is at least three steps from
  the old X. After one more skip the next X, of opposite parity
  to that H, must be at least three steps beyond it. Conversely
  every valid hook is tested before that X is taken.
* When taking a unit, ignore the old state on an orientation
  change or opening. Otherwise subtract one exactly at \(c=2,3\).
  Set \(b=1\) and set \(c=2\) if the former value was 1 or 2,
  \(c=1\) otherwise. This records precisely the new short gap.

All-zero flags can be identified with the empty state. There are
15 states per interval, with constant work per state. Widths
drop by one, four or six. Seven score rows and a quadratic table
of choices suffice. For the unpadded variant omit the first two,
the last two, or the first and last positions from **selection**.
These three choices describe exactly the required seam gaps.
An omitted site still exists and can serve as a hook.

## Paying only for used centers

Fix a selection and let \(H\) be the maximum unadjusted half-weight
from [S69](SIDE.md). For a matching giving \(H\), reverse the whole
matching to get a second plan. Each short gap of two in either plan
is a short gap of the selection, since no intermediate H can have
been selected. A deduction also requires a further X in the same
run. Otherwise a selected intervening Y supplies a hook. Across
the two readings each directed incidence counted in \(D\) can
therefore be charged at most once. It follows that
\[
                        K\ge H-\lfloor D/2\rfloor.                 \tag{2}
\]

Here is an improvement that accounts for which centers are used.
Put \(A=x,\ B=y-s,\ \ell=y-2s\), and assume \(A>B>0\). With
\(C\) the sum of pairwise run minima of [S61](SURPLUS.md)
and \(M\) the strict rank term of [S50](RANKS.md), we have
\[
       2AK\ge 2A(4B-\ell)-4B^2+\ell^2+2C+M+s-BD.                  \tag{3}
\]

Use the two compressed readings V and U from S61. Choose V to
have the smaller maximum marked run length. For every X position
in each reading mark it vulnerable if the preceding selected site
is X two steps away and the following site is also X. The two
counts total \(D\). After the two-copy cut, read each of the
two resulting matchings in the directions of the corresponding
copies. Indeed each arc of first-copy positions increases in the
V reading and its mates increase in the opposite U reading.
Each deduction needs a distinct used vulnerable X, the middle
of its triple. If a selected Y had intervened before the next
center, the Y would be a hook. Reassigning partner cluster
members within a block does not affect this count.

Over all \(A\) shifts, call use of a plain X ordinary if it faces
a mark, and use of an X in a marked run ordinary if the first
column of that run faces a mark. Each X can have at most \(B\)
ordinary uses. **At most one other use is needed per S61 recovery.**

To check this, outside the reserved intervals a doubly marked
stretch takes X's from the run starting there. Every singly marked
column takes its other X from a plain slot facing a mark. Inside
a reserved V run occupying \(1,\ldots,t\), the initial X's of V
are ordinary, as is the final plain X if used at \(t+1\).
Suppose U's initial marked stretch ends at \(h\le t\).
Take the first \(t-h+1\) X's from U in \(h+1,\ldots,t+1\) for
the V partners in \(h,\ldots,t\). The part through \(t\) starts
plain if nonempty, so contains at least \(t-h\) X's. All of them
are ordinary because each plain slot and the beginning of each
marked run in that part face a V mark. Only one more X can be
needed. This proves the assertion even when the last slot has
many X's.

The total unadjusted weight of the two-copy plans before cutting
is at least \(2A(4B-\ell)-4B^2+\ell^2+3C+M+s\) by S61 and
[S63](SHARPEN.md). Subtract at most \(BD+C\) and use the two
nested plans at each shift, each with adjusted weight at most
\(K\). This proves (3).

When \(x=m+d,\ y=m\), the first three terms of (3) equal
\(3mA+d(4B-m)\). Also \(2C+s\ge2B+s=m+B\). Condition (1)
therefore gives \(2K>3m+4\), sufficient in all four residues
for \(\lfloor K/2\rfloor\ge\lceil3(m+1)/4\rceil\).

## Proof for at most two incidences

Use [S16](UNIVERSAL.md) and [S14](CHAIN.md) at \(m\le18\) for
the no-HH assertion. For \(D\le2\) equation (2) loses at most
one half-unit. If \(D=2\), deleting a single X at one of the
short gaps reduces \(D\) to at most one. Indeed X deletion
never creates a new short gap or joins two runs across a Y.
Thus the reduced selection has the **full** unadjusted floor.
When \(D\le1\) that floor already holds.

For smaller selected count \(z\ge3\) we use the following bounds
on \(H\). They concern token matching only. The geometric
hypotheses of the older drawing lemmas are unnecessary here.

* \(2H\ge3(z+1)\) by [S63](SHARPEN.md).
* For \(x=z<y\), \(2H>3z+3\) by the first count substitution
  of [S69](SIDE.md) and the strict cardinality estimate when
  \(B\ge z\). For even \(z\), [S70](HEAVY.md) gives \(2H>3z+4\).
* For unequal counts at \(z\ge17\), the unadjusted floor reaches
  \(\lceil3(z+1)/4\rceil\) by S69 and S70.

For equal counts and opposite H ends, omit the X endpoint and
take the unpadded seam. The next site is P, so the seam gap is
at least three and no short gap is created. For \(z=m-1<y\)
the strict bounds just given imply
\(\lfloor(H-1)/2\rfloor+1\ge\lceil3(2m+1)/8\rceil\) by the four
residues of \(m\). The same argument works at \(x=m<y\) with
opposite H ends. If \(x>y=m\) at opposite H ends, dropping the
X endpoint keeps \(z=m\) and the first bound already suffices
after crediting the seam.

At equal counts without opposite H endpoints the degree bound
is at most \(2m\). Write \(m=4k+r\). The first estimate and
(2) give at least \(3k,3k+1,3k+2,3k+2\) respectively. Only
\(r=3\) needs an additional contact. Delete an X as above if
needed. The reduced count is \(z=4k+2<y\), so the unadjusted
floor is at least \(3k+3\).

If \(x>y=m\), an X deletion keeps \(z=m\), sufficient whenever
the counts remain unequal. If equality results, the first bound
with no deduction gives at least \(3k+1,3k+1,3k+2,3k+3\).
This suffices except for residue one with a minority H end or
residue two with two such ends.

Finally, at \(x=m<y\), the two strict bounds and (2) give the
same four guarantees without deleting a site. This proves the
small-\(D\) theorem.

## Checks

Run the S71 commands in [STATUS](STATUS.md). Besides the two
finite proofs, [audit_discount.py](audit_discount.py) compares
7,222 interval optima with 1,131,416 explicitly enumerated
subsets and 530,578 feasible cuts. It checks 13,905 claims from
these searches and another 33,139 on 700 constructed plans.
A switch after a singleton into \(k\) consecutive close centers
against Y pairs separated by four is tested for \(8\le k\le44\).
In all 37 cases the previous three-site limit misses the new
certificate and allowing four suffices.

[audit_discount_counts.py](audit_discount_counts.py) checks
2,754 matching estimates and 2,640 applications of (3). It
counts ordinary and exceptional center uses directly over 17,064
shifts. The audit also checks 360 physical walks, 47,544
endpoint cases and 72 balanced folds outside the S69 full-list
hypotheses in both orientations. The full solver passed the exact
comparison on all 65,520 words of lengths four through fifteen,
with minimum observed ratio 1/2 on the 64,080 positive optima.
External review and formal verification are pending.

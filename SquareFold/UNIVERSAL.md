# Arbitrary HP words with at most sixteen H's of one parity

**Theorem.** Let \(m\) be the smaller number of H's on even and odd
indices of a finite linear HP word. If \(m\le16\), the polynomial
algorithm [solve.best](solve.py) achieves at least three eighths of
the optimum on the ordinary square lattice, with both ends free.
There is no bound on length or majority count. HH, HPH and longer
runs are all allowed.

The proof is computer-assisted. The finite calculation concerns only
a circular list of selected H's and some very small spacing labels.
No search for the optimum is required. The geometry is that of
[the nested rung construction](CHAIN.md) and [the arm construction](LEDGER.md).
We give the reduction and describe the entire verifier below.

## Which H's to keep

Write \(a\ge m\) for the other count. The [small-count
lemma](DIMERS.md#bounds-and-the-two-smallest-positive-counts)
handles \(m\le2\). Each contact uses one H of each color. Each H
can have at most two contacts, plus one if it is an end, so
\(\mathrm{OPT}\le2m+2\), improved to \(2m+1\) if \(a=m\).
Apply the following selection only to the list of potential rungs.

* For \(3\le m\le6\) keep all \(m\) minority H's and any \(m+j\)
  others where \(j=\min(a-m,2)\).
* For \(7\le m\le16\) take the balanced selection used by
  [ledger.balanced](ledger.py), with \(j=0\). Its particular objective
  does not matter. The selection must agree with the one used in
  the arm calculation below.

Append two P's to an even word or three to an odd word to form an
even circle. Let \(n=2m+j\) denote the number of selected H's, and
color them by index parity. Rotate their circular list freely, giving
the minority color the name 1 and the other 0. The spacing from one
selected H to the next is the number of backbone steps going forward.
Its parity is known from the colors. A **mark** is 1 for spacing one,
0 for spacing greater than one, and initially unknown for every
change of color. Equal colors force 0. There is at least one nonunit
spacing across the padding. No original letter is removed in the
physical fold.

The required score is \(G=\lceil3(2m+2)/8\rceil\), with one possible
reduction. For \(m\le6,\ j<2\) all H's were kept. If \(u\) unit
spacings have already been exposed, use \(\lceil3U/8\rceil\) with
\[
 U=\min\{2m+1+j,\ m(m+j)-u,\ 2n-\lceil2\sqrt n\rceil-u\}.
\]
The \(u\) edges are covalent and are included in the total possible
opposite-color pairs. With \(s,t\) occupied H rows and columns, the
number of horizontal and vertical H edges is at most
\((n-s)+(n-t)\). Use \(st\ge n\). This proves all the upper bounds
even for a partially marked list.

## A lower bound valid for every completion

[check_universal.cpp](check_universal.cpp) doubles the array and uses
intervals \(i,\ldots,j\) of span less than \(n\). The anchored entry
requires opposite colors and an inward distance of at least three.
The only possible violation for opposite colors is \(j=i+1\) with a
unit spacing, so for neighboring ranks require a known 0 mark.
Likewise a root of span \(n-1\) requires mark 0 after \(j\). All
other eligible roots automatically have outside distance at least
three. The caps therefore work and all counted rungs are noncovalent.

Store the guaranteed number of contacts including the current rung
for two incoming states, clear and spent. Clear means both outward
rays on its row are available. Spent promises nothing. Stopping
earns one. For the inward step expose the two unit indicators \(l,r\)
at gaps \(i,j-1\). For **each** possible pair of values allowed by
their marks, maximize over the following choices of a next anchored
rung \(i<x<y<j\). Then take the minimum over the indicator pairs,
separately for each state. All continuations use the already computed
bounds for the original partial list. Forgetting any information
learned in this step is safe by induction on the span.

Put \(a'=x-i,\ b'=j-y\). Both physical advances \(d,e\) have the
same parity. The following are exactly the lower estimates used by
the first test.

* When \(x\) has the color of \(i\), use an ordinary even link, which
  preserves the state. From clear, Z earns one additional contact and
  leaves spent. For \(a'\ge2+l,\ b'\ge2+r\) we may also return clear
  from spent. Indeed each even advance is then at least three and
  hence at least four.
* Otherwise both advances are odd. When \(a'>l,\ b'>r\) both are
  at least three. Use P to return clear from either state, or B
  from clear for two extra contacts, leaving spent. When only one
  inequality holds, B from clear earns one. When both advances
  equal one use the straight switch, from either state to clear.
  This last rule requires \(x=i+1,\ y=j-1,\ l=r=1\).

These are the geometric rules of [CHAIN.md](CHAIN.md#rung-paths).
The extra arrays of maxima by left color and state over subintervals
are computed by dropping either endpoint or taking the two endpoints
themselves. Thus each range query realizes the indicated choice of
ranks. The maximum at a clear root is a lower bound on
[chain.plan](chain.py) for **every** completion. It is safe to stop
as soon as one root suffices.

If the bound is insufficient, branch on both possible marks at the
first unknown gap and repeat. Exclude the all-unit circle. For
\(m\le6\) this suffices. For the other counts, 40 fully marked
circles need the following refinement.

## Additional moves for fully marked lists

Code spacings by 1 for one, 3 for any larger odd value and 0 for
an unsplit even value. A split replaces 0 by either 2 for exactly
two or 4 for any even value at least four. In prefix sums replace
0 by 2. All computed distances are lower bounds of the correct
parity. A distance of one is exact. For a sum of two we claim
equality only if the first summand has code other than 0, which
means a known two or two consecutive units.

1. **Consecutive slides.** For each cut take one color from the
   first \(m\) sites and the other from the second \(m\) in reverse.
   The two lists have the same size. Charge one per rung, subtracting
   the first or last if its cap distance equals one. Only lists
   with at least two rungs are used here. Take a longest consecutive
   string of right Z moves. A Z can start anywhere after even links
   preserving both rays. For the next Z to follow, require the
   previous right advance and the next left advance to be known
   twos. The former keeps the right ray clear and the latter removes
   the need for the left ray. Pay one bonus per Z and finish with
   ordinary links. The solver's [ledger.halves](ledger.py) tests the
   first \(m\) cuts and both colors. Moving a cut by \(m\) and swapping
   the chosen color reverses the rung order and exchanges the arms.
   This preserves the two-short-advances test. Thus the solver covers
   every case used here, including after rotation and color renaming.
2. **Additional nested moves.** Enumerate the inner pair directly.
   Apply the even and odd moves above with actual lower bounds.
   With both even advances at least four, a clear state also permits
   a hook on either arm where an intervening selected H is at odd
   distance at least three from both ends. One hook earns one,
   simultaneous hooks earn three, and the new state is clear.
   Alternatively, if an intervening H splits one even advance into
   two positive even lengths, count the two-partner move M for a
   bonus of one, leaving spent. Require clear, or an opposite advance
   of at least six, or a known first length of two on the split arm.
   The verifier uses just a single gap coded 2 for this last test.
   These rules are all included in [chain.plan](chain.py). Taking
   the earliest possible intermediate H as the solver does can only
   enlarge the set of available next rungs.

If both tests fail, split the next 0 and verify both branches. This
uses no unproved extrapolation from a shortest spacing to longer
ones. Every length test above is a lower bound, a parity test, or a
certified equality. Extra H's omitted from the list are still placed
and cannot invalidate any credited edge. The solver takes the better
of the two constructions among its candidates, with an exact shortcut
in the [three-arm case](THREE_ARMS.md). Deleting the padding opens
the simple cycle into the required free-ended walk.

## Enumeration and checks

For fixed \(n,m\) generate binary necklaces of weight \(m\) starting
with 0. Given a prefix of length \(t\) with current period \(p\),
try its periodic next symbol, retaining \(p\), and also any larger
symbol with new period \(t+1\). Start with \(t=p=1\). Reject
infeasible weights and at completion require \(p\mid n\).

Here is a completeness argument. The period block is strictly least
among its nontrivial rotations. This holds at the start. If a larger
letter is appended, compare the new prefix with each proper nonempty
suffix. Up to the last letter the suffix agrees or is larger, by
minimality of the old periodic extension among shifts. In case of
agreement the increased last letter makes the suffix strictly larger.
Thus the entire new prefix is strictly least among rotations.
A least circular representative cannot use a smaller next letter
than prescribed, since shifting by \(p\) would then improve it.
Finally if \(n\) is not divisible by \(p\), shifting by \(p\) leaves
the first \(n-p\) symbols unchanged and replaces the last \(p\) by
the least period block in place of a strictly larger rotation. This
excludes no least representative.

To reproduce, run the commands in [STATUS.md](STATUS.md#reproduction).
The independent [Python audit](check_universal.py) counts the necklaces
by the rotation formula
\[
        \frac1n\sum_{0\le k<n,\ d=n/\gcd(n,k),\ d\mid m}
                        \binom{n/d}{m/d}.
\]
It tests the robust interval values by a direct enumeration of
successors with no range maxima. It also replays every successful
refinement leaf on actual words with two different choices of lengths,
checks injectivity and unit steps, and counts contacts from index pairs.
These replay tests support the implementation. The uniform assertion
for infinitely many gap lengths follows from the inequalities above.

The complete run counted 25,946,081 necklaces and 25,950,047 nodes
of the mark search. Of these, 167 nodes closed using the smaller
threshold with a score below the original threshold at early exit.
Refinement was entered twice each for minority counts 10, 13 and 16,
and 34 times for 14. The 1,130 refinement nodes have 585 leaves,
121 by consecutive slides and 464 by nested moves. There were zero
failures. The audit compared 3,180 robust values and checked 1,170
physical walks. This is a reproducible finite proof with separate
implementation checks, pending external review.

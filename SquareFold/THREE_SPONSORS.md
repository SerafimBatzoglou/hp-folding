# Splitting centers in the presence of consecutive H's

**S96.** Consider any finite linear HP word on the four-neighbor
square grid. A fold is an injective unit-step walk with both ends
free. Count only nonconsecutive H pairs at grid distance one.
Let \(V\) denote the score of [solve.best](solve.py) and \(m\le M\)
the two H counts by index parity. Each contact uses both parities.
The capacity of an internal H is two and that of a free end three.
Taking the smaller capacity gives
\(\mathrm{OPT}\le U=2m+1+[M>m]\), with the one-site case immediate.

**Theorem.** The polynomial algorithm satisfies
\[
 V\ge\max\{0.34656\,\mathrm{OPT}-2,\quad
           0.34650\,\mathrm{OPT}-1.55,\quad
           0.34622\,\mathrm{OPT}-1.081\}.
\]
The last bound is from [S94](INNER_TURN.md). More precisely the
following two estimates hold against the minority count itself.
\[
\begin{array}{rl}
 V>0.69300m-0.85 & (m\ge768),\\
 V>0.69312m-1.30 & (m\ge1024).
\end{array}                                                     \tag{1}
\]
They imply these ratios **without any subtraction**.

| Minimum \(m\) | Fraction of optimum |
|---:|---:|
| 2,552 | 34.62% |
| 3,337 | 34.627% |
| 3,767 | 34.63% |
| 6,136 | 34.64% |
| 16,557 | 34.65% |
| 99,420 | 34.655% |

The all-string three-eighths question remains open. The new idea
is to apply the split of [S95](SPLIT_CENTERS.md) directly even
when consecutive H's are present. A double that is used twice
can now cost three half contacts to consolidate. We assign it
three distinct unsplit doubles. We also identify the particular
backbone adjacencies that can interfere, and show how they benefit
a second drawing of the same word.

## 1. Directed drawing rule

Pad with four or five P's to an even circle of length \(n\).
Select sites occupied by H on the two index parities X and Y,
allowing arbitrary backbone adjacencies. A unit consists of one
site or two sites spaced two apart. Consider distinct, disjoint
units in nested order \(l_1,\ldots,l_h,r_h,\ldots,r_1\).
In each match one unit is X and one Y. The arms are read forward
and backward respectively toward the inside. Let \(d,e\) be
the distances along those arms from the preceding last sites
to the new first sites of X and Y, respectively. A switch means
that the X arm has changed.

Use the following prices in **half contacts**, valid at opening
and under the entry conditions below.

| X | Y | Price |
|---|---|---:|
| Single | Single | 3, reduced to 2 at a switch with \(d=1\) |
| Double | Single | 3 |
| Single | Double | 4 |
| Double | Double | 5 |

* With roles unchanged, require an even advance at least two
  on each arm, at least four when the arriving unit is single.
* At a switch, require positive odd advances and \(e\ge3\).
  When Y is single and the previous X was single, require \(e\ge5\).

**Drawing lemma.** With total price \(W\) the walk scores at least
\(\lfloor W/2\rfloor-c_1\), where \(c_1\) counts unit-length caps
between the two outer and the two inner ends.

**Proof.** Use the [S85 physical moves](UNIT_SWITCH.md#2-the-directed-drawing-lemma)
and the induction of [S93](PRIOR_DOUBLE.md#1-directed-score), now
remembering the size of the preceding X. We give the exact finite
check since the permission to use \(e=3\) after an X double will be
important. A record gives a horizontal interface with two free-ray
bits or a vertical interface with the lower arm specified, up to
one pending advance per arm at a label boundary, and a balance
equal to a lower bound on twice the contacts minus prices fed.

Open at the first sites of both units for one contact, both rays
free. Alternatively consume a whole double on either arm and the
first site on the other for two contacts, with the S93 horizontal
or vertical promises. A second site not yet used is pending. At
each later match append the incoming advances and the additional
step of length two on each double arm. At a switch first discard
any record with an odd pending advance, then include the skipped
even advances in the new lengths. Deduct the price at each feed,
including the opening.

Close under the moves using nonempty prefixes on both arms. Take
the last site on one side and the last, optionally with an earlier
site, on the other. Sum the advances between sites reached, and add
twice the gain to the balance. All lower bounds of three or more
permit increases by two, and exact short gaps are preserved.
Keep the best balance per interface and pending lists, allowing
weaker ray promises. A state is a set of records with common
roles and preceding X size. A successor covering a checked state
record by record can follow all its continuations.

The [forward check](check_three_sponsors.py) uses physical arm
order and [S93's update](check_prior_double.py), dropping balances
below \(-10\) and clipping above at \(2+(v\bmod2)\) for balance
\(v\). The [separate replay](replay_three_sponsors.py) uses the
independent S86 move table in X coordinates through
[the S93 replay](replay_prior_double.py), dropping below \(-12\),
clipping above one and explicitly rechecking closure. It tries
both three and five when both are possible at a switch. Every
nonempty successor has a balance at least \(-1\).

| Check | States including opening root | Transitions |
|---|---:|---:|
| Forward | 344 | 5,835 |
| Replay, final closure | 62 | 1,393 |

This proves the induction for arbitrarily long lists. At termination
include unused advances in the final arc. As in S85, a cap of
length one can cost one covalent edge. All other claimed contacts
are nonconsecutive. Removing the padding gives the promised fold
of the whole word. \(\square\)

## 2. Giving a split double three sponsors

Let \(N,L\) be the selected X and Y site counts. In **each**
reading of the circle group each parity in that direction.
In each maximal cluster at spacing two form pairs, leaving a
singleton first if the size is odd. Let \(a,b\) count the units,
\(x=N-a,\ y=L-b\) the doubles and \(k=2b-L\) the Y singletons.
All counts agree between readings.

Assume \(a>b>0\). Place each unit at its **last** site, called
the center for X. The X centers are separated by at least four.
In direction \(d\in\{+1,-1\}\), call an X double eligible if its
center has no selected Y neighbor in either direction. Write
\(\gamma_d\) for the number of ineligible X doubles, and put
\[
  \gamma=\max_d\gamma_d,\quad
  t=\lfloor(x-\gamma)/4\rfloor,\quad A=a+t .
\]
In each reading choose any \(4t\) eligible doubles as active.
The two readings may choose differently.

As in S95 a split X double gives two consecutive virtual X tokens,
both at the original unit's position. An unsplit X or a Y gives
one token. A plain X slot has rank zero. Each remaining block
has equal X and Y token counts, with every prefix having at least
as many X as Y. Its slot of rank \(j\) carries its \(j\)-th X
and \(j\)-th Y. Consecutive blocks may restart ranks.

**Lemma.** In each reading we can split \(t\) active doubles and
give each three distinct unsplit active doubles of rank at most
the rank of its second token. No sponsor is reused.

**Proof.** Before splitting, rotate after a minimum prefix sum of
X minus Y and cancel each Y against the most recent available X.
Start the row at a surviving X. In a backward scan the pending
count \(e\) starts at zero. A Y increments it, an X decrements
it if positive and is plain otherwise. A boundary with count zero
permits a cut as no cancellation crosses it. The initial survivor
stays plain under any expansions, which can only lower pending
counts at original boundaries. Between plain tokens and cuts we
get exactly the balanced blocks just described.

Work from right to left. Outside the active groups process tokens
normally. Upon reaching an active double D proceed as follows.

1. If \(e=0\) or \(1\), take D alone as a free group of key \(e\).
   Cut immediately before D. In either choice the count exits at
   zero and D if unsplit, or its second token if split, has rank
   \(e\). With \(e=1\) a split has a plain first copy.
2. Otherwise tentatively split D, subtract two from \(e\), and
   process tokens to the left. Keep earlier active doubles whole
   and include them in this group. Stop at the third such earlier
   double or the first X that would be plain, whichever comes
   first. The initial survivor guarantees a stop.
   * If the group now has four members, keep the split. The other
     three are either plain or earlier in the same block, since no
     plain token or cut intervenes. These are forced groups.
   * Otherwise the stopping X, say S, is plain for the tentative
     split. Cut immediately before S. If S is active it is included
     in this group. Let \(p\) count X tokens strictly between S
     and D. The group is free with key \(p+2\). If D stays split,
     its second copy has this rank. If D is kept whole, one more
     pending Y reaches S, since no intervening X was plain. S then
     has rank one and D has rank \(p+2\). In both cases the count
     exits at zero, and every other active member has rank no
     greater than the key.

No decision in a free group changes the pending count to its left.
If there are \(f\) forced groups, the free groups have \(4(t-f)\)
members and size at most three. Choose the \(t-f\) free groups
of greatest key and split D in each. Give each such split its own
earlier group members as sponsors. Fill the remaining places with
all members of the unchosen groups, whose ranks are no higher.
The total member count gives exactly three sponsors per split.
\(\square\)

## 3. Directed score including the end effects

For a reading with signed step \(d\), let \(B_d\) be the number of X
centers \(p\) with selected Y at \(p-d\) and none at \(p+d\).
Count both singleton and double centers. Set \(B=B_++B_-\).
Let \(u\) count the selected backbone HH edges. We claim
\[
 4AV\ge 2A(2L+k)-(L+k)^2+k^2-(6t+B)k-2A-8u .                 \tag{2}
\]

Use the \(A\) relative shifts of the two rows, with either fixed
row priority at ties. A column with no Y is unused. In every other
column supply X from the smaller rank and Y from the larger, using
the priority at equality. In each balanced block X is supplied only
on a prefix. Indeed, once Y is supplied, its rank increases by one
within the block and the other rank increases by at most one. The
prefix condition on the tokens now gives order on each row. When
both copies of a split X supply, keep the match with the longer
Y, either at equality. Retain the whole X unit except that if its
center \(p\) has selected Y at \(p-d\), use only the site \(p\).
Such a shortening never affects a split or sponsor.

### Physical order and entries

Work in forward coordinates for either row. Each used X ends at
its center, and each remaining X double has no selected Y inside.
We verify that the selected units are disjoint in this row and
that the drawing conditions hold.

* An unsplit used center cannot be followed immediately in token
  order by a used Y. If followed by Y, it belongs to the same
  balanced block, as backward cancellation pairs these adjacent
  tokens and no cut can intervene. Its X ordinal is at least that
  Y's rank, and supplying X leaves all Y's through this ordinal
  unused. This excludes a center inside a used Y double and a
  center one step before a used Y. At distance three to a used
  Y singleton, no other center can intervene and no Y token can
  intervene since a singleton has no Y two steps earlier.
  Thus an unsplit center also excludes this distance. A split
  center has no Y at either neighboring site, so it likewise
  excludes overlap and a one-step advance to Y. It can be three
  before a Y singleton, but then the preceding X was retained as
  a double. This is exactly the permission in Section 1.
* In the other direction, if a used Y ends one step before center
  \(p\), the X is a single after shortening. We show there is no
  selected Y at \(p+1\). Otherwise, since the Y at \(p-1\) ended
  its unit, the next Y unit would end by \(p+3\), ahead of the
  next possible center. It would cancel the unsplit token at \(p\).
  If both the Y ending at \(p-1\) and the X at \(p\) are used,
  there must be a separation between them since Y cannot supply
  before X in one block. But the X cannot be plain, nor can a
  cut be made there. Indeed the initial survivor is plain, the
  cut before a free active D requires an eligible center, and
  the cut before S requires that S could be plain under the
  tentative split. The Y ending by \(p+3\) prevents this for
  every choice. This proves the assertion.
* With roles unchanged, the X centers are at least four apart,
  leaving at least two even after restoring an earlier site.
  The first Y site of a new unit is at least two beyond the
  previous last Y, and at least four for an arriving singleton.

Deleting one duplicate use does not change any of these arguments.
The two X tokens are adjacent in token order, so retaining either
keeps the physical order. The cyclic rules apply separately on
every nested sublist obtained by cutting consecutive columns.

### Paying for the duplicate uses

Provisionally give \(2+|Y|\) per match before deleting duplicates.
Each row offers \(L+2b\) at each shift. A doubly marked column
loses at most four, or at most three when both Y's are singles.
Every pair of Y slots meets once, so the total is at least
\(2A(L+2b)-4b^2+k^2\).

Debit one when a center counted by \(B_d\) supplies against a
singleton. This costs at most \(Bk\), since each such center has
only one token. By the entry argument it covers all one-step
switch discounts. A retained whole X double against a Y double
earns one more than the provisional price.

If a split X supplies twice, its two provisional charges total
six, seven or eight. Its actual price is three for two singleton
partners and five otherwise, costing at most three in every case.
Assign this cost to the second copy and the Y slot it faced.
If that Y is a double, each of the three sponsors supplies against
the same slot at its own shift by the rank inequality, including
the tie rule. Its bonus of one is available. These uses are all
distinct since the sponsors are distinct and each sponsor-slot
pair occurs once. If the Y is a singleton, pay the full three
directly, at most \(6tk\) in both rows combined.

### From two readings to the original chain

Use the [S87 splitting rule](RESTORE.md#4-splitting-and-paying-the-ends)
on the first sites of the retained units. The first sites in each
row occur in physical order. Interpolate their matching by a
decreasing circle homeomorphism. Its lift minus the identity
decreases by two turns over a turn, so its two fixed points split
the correspondence into at most two nested lists on the original
circle. A matched pair has opposite parities, so no matched
representative is fixed.

Only the last match of a list can overlap when expanded inward,
by disjointness within each arm. Drop that match if the inward gap
of the first sites does not exceed the sum of the extensions, two
per double. With one double the gap is one, giving two selected
backbone adjacencies. With two doubles the gap is one or three,
giving three adjacencies. Two half contacts per adjacency pay the
lost price. Each unit-length cap left also costs two and uses
an edge of its own match. The two caps cannot use the same edge
because of the padding. For one supplying direction each X unit
and opposite Y unit meet at most twice over all shifts, once per
virtual token at most, with no reassignment of physical sites.
Thus each edge pays at most twice per direction, giving \(8u\)
in total. Rounding down the half-contact prices costs at most
\(2A\) over the two lists per shift. Comparing each list with
\(V\), and substituting \(2b=L+k\), proves (2).

## 4. The price of exclusions in the symmetric drawings

We use [S94's symmetric drawings](INNER_TURN.md#1-one-extra-terminal-move)
on the same selection, grouping X in direction \(d\) and Y in
direction \(-d\). In coordinates oriented along X mark every
selected edge Y at \(p-1\) to X at \(p\). Let \(q_d\) count these
edges, so \(q_++q_-=u\). Write \(G_d\) for the S94 additional
credit and \(J_d=G_d+5q_d\). We will use
\[
\begin{split}
 J_d&\ge 7q_d^2/16,\qquad
 J_d\ge B_d\min(2B_d,x),\\
 J_++J_-&\ge (2359/4096)\min(\gamma,y)^2 .                    \tag{3}
\end{split}
\]

To see the first line, let \(\lambda_Y\) count Y units whose first
site has a marked long entry, and \(r\) the marked X units.
By [S95 (10)](SPLIT_CENTERS.md#3-the-cost-of-removing-adjacent-hs)
\[
 J_d\ge\max(7q_d^2/16,\lambda_Y r)+
              \lambda_Y\min(r,(x-r)_+)
      \ \ge\ \lambda_Y\min(2r,x).
\]
Here and below \(v_+=\max(0,v)\) for a numerical expression.
A center counted in \(B_d\) has a marked Y neighbor with no Y
two steps ahead. Thus that Y starts its backward cluster and
has a marked long entry. These neighbors are distinct, and so
are the marked X units of the centers. Consequently
\(B_d\le\min(\lambda_Y,r)\).

For the second line, take the reading attaining \(\gamma\) as
forward. Write \(q=q_+\) and \(q'=q_-\). Each excluded double
has a last site \(p\) and first site \(p-2\). If Y at \(p+1\)
is present, it marks X at \(p\) in the reverse reading. Otherwise
Y at \(p-1\) is present and marks X at \(p-2\) there. These
reverse edges are distinct, so \(q'\ge\gamma\).

If Y at \(p+1\) is present and X at \(p+2\) is absent, the X
at \(p\) starts its reverse cluster with a marked long entry.
Every other excluded double gives a **forward** edge, either
from \(p+1\) to \(p+2\) or from \(p-1\) to \(p\). These are
distinct because centers are spaced at least four apart. Hence
at least \((\gamma-q)_+\) marked long X entries occur in the
reverse reading.

Apply the S95 inequality there with the roles exchanged. The
number \(s\) of marked Y units satisfies \(2s\ge q'\). Thus
\(J_-\ge(\gamma-q)_+\min(2s,y)\). With \(g=\min(\gamma,y)\)
we conclude
\[
 J_++J_-\ge 7q^2/16+\max(7g^2/16,(g-q)_+g).
\]
The right side decreases up to \(q=9g/16\) and increases
thereafter. At the minimum it equals \(2359g^2/4096\), proving (3).

## 5. From the inequalities to a uniform estimate with constant loss

Consider \(m\ge768\). When the solver takes the [three-arm shortcut](THREE_ARMS.md)
it earns at least \(2m-1\). Other early exits require three eighths
against a capacity bound of at least \(2m\). In the surplus cases
of S93 and S94 the final candidate earns at least \(3(m+1)/4\).
All these suffice for (1).

Otherwise select the first \(m\) H's on the smaller parity and
the first \(m+[M>m]\) on the larger. Use X for the side with
more units. If \(a=b\), [S95 Section 4](SPLIT_CENTERS.md#4-combining-the-estimates-on-general-words)
gives \(V\ge\sqrt{(m^2-11)/2}-1/2\), sufficient for (1).
Assume \(a>b\).

For clarity we record the earlier inequalities used with (2).
Write \(V_*=\max(2,V)\) and \(\bar G=(G_++G_-)/2\).
Take \(i,j\) to be the flag counts in the **unsplit** rows of
[S93](PRIOR_DOUBLE.md#1-directed-score). These count runs whose
final Y ends one step before the next plain X center. They satisfy
\(i+j\le u\) and \(0\le i,j\le\min(b,a-b)\). Put
\[
 R(s)=(k-i)_+(k-j)_++ij+
 \min\{2v_i v_j,\ (s-k)_+\min(v_i,v_j)/4\},
 \qquad v_i=(x-k-i)_+,\quad v_j=(x-k-j)_+ .
\]
By S93 (1), (3) and S94 (1), (2),
\[
\begin{split}
 2(a+b)V_*&\ge NL+2ab-(a+b)-2u+\bar G,\\
 \bar G&\ge\max\{0,7u^2/64-u\},\\
 2\bar G&\ge i\min(2i,x)+j\min(2j,x)-8(i+j),\\
 4aV_*&\ge 2a(2L+k)-(L+k)^2-2a-4u-2x+R(L).
\end{split}                                                     \tag{4}
\]

### Continuous bounds including all roundings

Divide counts and scores by \(m\) and product credits by \(m^2\),
retaining the symbols. Thus \(z=1/m\le Z\), and \(N,L\) are each
one or \(1+z\). Assume \(V_*\le T-cz\) with either set of constants.

| \(T\) | \(c\) | \(Z\) |
|---:|---:|---:|
| 0.69300 | 0.85 | 1/768 |
| 0.69312 | 1.30 | 1/1024 |

Write
\[
 a_0=1-x,\quad b_0=(1+k)/2,\quad
 P=2T(a_0+b_0)-1-2a_0 b_0,\quad
 C(w)=P+Z\big(w-(2c-1)(a_0+b_0)\big)_+ .
\]
The following are necessary by (4).
\[
\begin{aligned}
 0&\le C(2u),\qquad 7u^2/64\le C(3u),\\
 i\min(2i,x)+j\min(2j,x)&\le2C(2u+4(i+j)),\\
 2a_0(2+k-2T)-(1+k)^2+R(1)&\le Z(2+4u-4ca_0)_+.              \tag{5}
\end{aligned}
\]
Indeed the symmetric allowance \(2T(a+b)-NL-2ab\) increases
on reducing \(N,L\) to one at fixed \(x,k\), by its partial
derivatives \(2T-L-2b\) and \(T-N-a\). For the last line first
reduce \(L\), using \(4a\ge2(L+k)\) and monotonicity of \(R\).
Then reduce \(N\), using \(2N-4ca\le2-4ca_0\).

Let \(D=2C(4.5u)\). By the first inequality of (4) we have
\(J_++J_-\le D\), so (3) gives
\[
 \min(\gamma,y)^2\le4096D/2359,\qquad
 \sum_{d=\pm1} B_d\min(2B_d,x)\le D,\qquad B,\gamma\le u.     \tag{6}
\]
For \(T+k<1\) the additional necessary inequality is
\[
\begin{aligned}
 4a_0(1-T)-1-2xk+(x-\gamma)(1-T-k)-Bk
 \ \le\ Z\big(8u+(2-4c)a_0+3(1-T-k)\big)_+ .                 \tag{7}
\end{aligned}
\]
To verify this, insert the assumed upper score into (2). Reduce
\(L\) to one using \(4A\ge2(L+k)\). Next reduce \(N\) to one
and bound the term \((2-4c)A\) from above by \((2-4c)a_0\).
The coefficient of \(t\) on the left becomes \(4(1-T-k)>0\).
Since \(4t\ge x-\gamma-3z\), put the rounding loss on the
right before replacing \(z\) by \(Z\).

### Excluding the continuous boxes

The [integer check](check_sponsor_counts.py) and [different replay](replay_sponsor_counts.py)
exclude (5)–(7) for both rows of constants. Neither uses floating
point. We detail the enclosing tests so the finite computation
can be checked separately from the folding argument.

Start with \(x\in[0,1], k\in[0,2]\). Use \(2x,k\le1+Z\),
\(b_0\le a_0+Z,\ u\le2+Z\). Bound \(P\) from above by its
largest corner value since it is affine separately in \(x,k\).
Use the smallest \(a_0+b_0\) in the positive part of \(C\).
The first check tightens the upper estimate of \(u\) five times
using \(7u^2/64\le C(3u)\), starting from \(2+Z\). The replay
instead takes the larger of the two quadratic upper roots with
the positive part active and inactive. It uses twice the allowance
throughout. Upper square roots round outwards.

Use these upper estimates in \(D\). For the first test in (6)
use \(y=(L-k)/2\ge(1-k)/2\) and \(x\le y+Z\) from \(a\ge b\).
If either \(x\) or the radius \(\sqrt{4096D/2359}\) is bounded
above by less than the lower bound on \(y\), the radius bounds
\(\gamma\). The same is true at \(x=y\). Otherwise the radius
plus \(Z\) suffices, since \(\gamma\le x\le y+Z\).

For the second test in (6) let \(l\) be the lower endpoint of
the \(x\) interval, replacing \(x\) by \(l\) in the cost. If both
\(B_d\le l/2\), the sum of the costs is at least \(B^2\).
Otherwise \(2D\ge l^2\) and the cost is at least \(lB-l^2/8\),
since at most one term can lose from the linear cost and
\(lv-2v^2\le l^2/8\). Take the larger applicable upper bound
for \(B\), falling back to \(u\) when \(l=0\).

When \(T+k<1\) throughout a box, insert the upper bounds for
\(\gamma,B\) in (7), using \((x-\gamma_{\max})_+\) for the
difference. The first check bounds each summand separately.
The replay evaluates the left side at the largest \(x,k\).
Indeed it decreases in each, since even on the increasing piece
of the positive part the \(x\) derivative is at most
\(-4(1-T)-2k+(1-T-k)<0\).

For the remaining tests subdivide \(0\le i,j\le1\), using the
symmetry of the two flags and \(i+j\le u\). In (5) use lower
endpoints for positive costs and upper endpoints in subtractions.
The directed expression outside \(R\) decreases in \(x,k\).
Use lower bounds on \(v_i,v_j,(1-k)_+\) in the minimum. A
surviving small flag box requires subdivision of the enclosing
size box. The first check splits size boxes into four, bisecting
the longer flag axis. The replay bisects the longer size axis
and uses the [S95 four-way flag subdivision](replay_split_counts.py).
A box may be discarded only by a test on its whole extent.

| Minimum \(m\) | Check | Size boxes | Flag boxes |
|---:|---|---:|---:|
| 768 | First | 3,189 | 72,731 |
| 768 | Replay | 3,617 | 165,605 |
| 1,024 | First | 7,253 | 161,005 |
| 1,024 | Replay | 7,469 | 541,785 |

All boxes close, proving (1) since the claimed lower scores exceed
two. For larger sizes \(U\le2m+2\) yields each additive bound.
For smaller sizes apply S94, using
\(1.081+0.00028\cdot1536<1.55\) and
\(1.081+0.00034\cdot2048<2\).
For the no-subtraction table take the largest applicable
\(\lceil Tm-c\rceil\) and compare with \(2r(m+1)\) until
\(m\ge(c+2r)/(T-2r)\) for one applicable row with \(T>2r\).
Thereafter rounding is unnecessary. The integer check includes
these finite comparisons.

## 6. Implementation and tests

[three_sponsors.py](three_sponsors.py) builds both rows, tries all
shifts and both priorities, consolidates duplicate uses and calls
the S87 splitting and S89 cap routines. In [matched_edges.py](matched_edges.py)
the ordinary selection with \(a>b\) now evaluates this candidate
alongside the earlier ones. The solver uses the original S85/S89
drawing scheduler with actual advances, a larger pending buffer
and no clipping. No physical move was changed. Sorting and grouping
are polynomial, and there are linearly many shifts each requiring
at most a sort and linear scans. The solver's earlier bounds remain
available.

[The audit](audit_three_sponsors.py) independently reconstructs
token order, sponsor coverage, admissible distances, nested lists,
end losses and both incidence comparisons. The symbolic rows cover
lengths 5 through 12 with positive excess and a positive multiple of
four active centers. The physical selections include all binary
masks through length 12 with both naming orders, and longer seeded
cases. The checks covered 185,589 rows, 185,038 splits, 60,330
alignments and 114,868 nested lists. They found 6,989 switches
into a singleton Y at distance three, all following X doubles.
The physical audit inspected 3,192 walks and 84,059 contacts in
this batch.

A further seeded test includes words with HH where the new directed
price strictly improves on the S93 directed price, with nine such
improvements. Tests of the combined final candidate at \(m=768\)
and \(1024\) used 22 and 29 splits per row and gave verified scores
of 717 and 949. The combined solver passed the exact comparisons
for all 65,520 words of lengths 4 through 15. The smallest observed
ratio on nonzero optima was one half. This last observation concerns
only the finite tests.

Run from SquareFold with assertions enabled. For the exact
small-word tables see [the reproduction commands](STATUS.md#reproduction).
```sh
python3 check_three_sponsors.py
python3 replay_three_sponsors.py
python3 check_sponsor_counts.py
python3 replay_sponsor_counts.py
python3 audit_three_sponsors.py
python3 check_small.py 15
```

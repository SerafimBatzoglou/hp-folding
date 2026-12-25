# Three eighths with three parity runs of each color

**Theorem.** Color H's by index parity in a finite linear HP word.
If the circular H list has at most three runs of each color, the
polynomial algorithm [solve.best](solve.py) produces a square-lattice
fold with at least three eighths of the optimum number of noncovalent
H contacts. Both ends are free. There is no upper bound on the run
sizes and no restriction on physical spacings, including HH.

The new case is exactly three runs per color. With \(m\) H's of
the less numerous parity, the construction in [three_runs.py](three_runs.py)
also gives, for \(m\ge17\), a score of at least
\[
                           51m/64 - 9.                           \tag{1}
\]
The proof uses [the weighted arm lemma](WEIGHTED.md#arm-lemma),
a simple additional rule for simultaneous short gaps, and an
exhaustive interval calculation in just twelve variables. No
numerical optimization is required for verification.

## The 48 schedules

Use [TWO_PAIRS.md](TWO_PAIRS.md) for at most two runs of each color
and [UNIVERSAL.md](UNIVERSAL.md) for \(m\le16\).
Trim the larger H count to \(m\) in the planning list, preserving
at least one site per run. This is possible since \(m\ge3\).
Every original residue is still placed. Work on the circle padded
with two or three P's as in [CHAIN.md](CHAIN.md).

Number the six runs cyclically. For each, let \(n_i\) be its H count
and \(l_i\) the number of **internal** gaps of at least four physical
steps between consecutive H's in this run. The other internal gaps
have length two. Thus \(0\le l_i\le n_i-1\), and both alternating
sums of the \(n_i\) are \(m\).

Cut at any of the six boundaries and read away from it on both sides.
Choose \(t=1,2,3\) groups. For each group take an odd positive number
of consecutive runs on each arm. In each of these arcs take all the
H's of the first, third, fifth runs as applicable, leaving the
intervening runs unused for rungs. Divide the six runs completely
among the \(2t\) arcs. For a fixed cut this is equivalent to dividing
\(3-t\) spare pairs of runs among the \(2t\) arcs. There are
\(3+4+1=8\) possibilities, hence 48 schedules. Opposite arms in
a group always have opposite colors. Colors change between groups.

For a group denote the sizes of its two lists by \(x,y\), the sums
of their \(l_i\)'s by \(a,b\), and the counts of contributing runs
by \(c,d\). Write \(q=\min(x,y)\). The left list has at least \(a\)
and at most \(a+c-1\) long gaps, since there are \(c-1\) joins.
The analogous right bounds are \(b,b+d-1\). Over all groups
\(\sum(c+d-2)=3-t\).

## Payments for a schedule

All estimates first count the chosen horizontal rungs, then deduct
the cap edges that may be covalent. [MIXED_RUNS.md](MIXED_RUNS.md)
explains unit caps. An extra contact from a slide or double is
always noncovalent. Between its sites each circular arc contains
at least one positive even advance and one further step.

### Independent-length arms

In the first group use both lists as given. In every subsequent
group drop the first site of each list. Use \(k=0\) for the first
group and \(k=1\) for each later one. Omit any group with an empty
resulting list. Each retained group begins with a rung and both
rays clear. Indeed, every joining advance after this deletion is
at least three. An odd join can use the height-three switch P, and
an even join across a dropped group is at least four and uses a
height-four link. Both need no incoming rays. Ending the preceding
group early only increases these lengths, preserving their parities.

For a retained group the best drawing in [weighted.optimize](weighted.py)
gets at least the maximum of the following three quantities.
\[
\begin{aligned}
 D_1 &= q-k+[q\ge k+2],\\
 D_2 &=\min\left(
 x-k+\left\lceil(a-k)/2\right\rceil,\
 y-k+\left\lceil(b-k)/2\right\rceil\right),\\
 D_3 &=2(q-k)-1-(c+d-2)-a-b .
\end{aligned}                                                     \tag{2}
\]
For \(D_1\) take one Z slide if possible, then even links.
For \(D_2\) use the weighted lemma, since losing the first site
removes at most one internal long gap on each side. For \(D_3\)
take the first \(q-k\) sites on each arm. Slide **at every transition
where both gaps are short**. A slide at two short gaps needs just
the outward ray on the side toward which it slides and leaves that
same ray clear. Every other transition can use a link preserving
all clear rays. Thus at least one ray is always clear. Of the
\(q-k-1\) transitions, at most \(a+b+c+d-2\) can have a long gap.
This proves the last estimate.

If a list becomes empty, every expression in (2) is nonpositive
since a singleton list contains no long gap. In all cases the
schedule earns at least
\[
                       \sum\max(0,D_1,D_2,D_3)-2.                 \tag{3}
\]
The two deducted contacts cover the two caps, including when
the arms start or stop at neighboring backbone indices.

For \(t=1\) also try omitting the two extreme H's of the left
list to avoid both unit caps. Provided \(x\ge3\) this earns at least
\[
     \min\{x-2+\max(0,\lceil(a-2)/2\rceil),\
                    y+\lceil b/2\rceil\}.                        \tag{4}
\]
Indeed each of the removed sites costs at most one long gap.
Try the analogous rule on the right too. When \(x<3\) the displayed
left term is nonpositive and the test cannot certify the target.

### Fixed alignments

The algorithm also takes \(q\) rungs in every group, using a
consecutive sublist in the longer arm. It optimizes over skipping
at most two consecutive rungs at once, with [segments.optimize](segments.py).
Let \(S=\sum q\).

* For \(t=1\) or 2 let \(h=2\) or 1, respectively. A group has
  \(h\) cap ends. Each surplus H in the larger arm can protect one
  cap by skipping that H at its extreme. Thus at most
  \(\max(0,h-|x-y|)\) caps in the group can be covalent. When
  \(t=1\), one Z is available if the group has at least two rungs.
  When \(t=2\), if either advance between groups is nonunit, B
  earns at least one. Otherwise the straight switch resets to clear
  and we can take a Z in either group of size at least two.
  This proves the additional bound
  \[
               S+[\max q\ge2]-\sum\max(0,h-|x-y|).               \tag{5}
  \]
* For \(t=3\) the two odd switches can always be drawn at nonnegative
  net gain. If both have a unit side and a nonunit side, use the
  MM rule of [SEGMENTS.md](SEGMENTS.md#a-string-of-m-and-g-switches).
  If at most one is mixed, use B there and P elsewhere. This leaves
  a guarantee of \(S-2\) accounting for both caps.

Only surplus at the cap ends is required in (5). The other switch
lengths may be arbitrary positive odd numbers. The fixed alignments
and the independent-length constructions take polynomial time.
There are only 48 schedules. Even if all are drawn separately,
quadratic time in the word length suffices for this part.

## Uniform inequality for large size

For a group put
\[
      F=\max\{\min(x+a/2,y+b/2),\ 2q-a-b\}.
\]
The loss from this expression to the group bound in (3) is at most
\(2k+1+c+d-2\). Indeed trimming costs at most \(3k/2\) in the
first term and the second term gives \(D_3\) after this full loss.
The total loss including caps is at most
\(2(t-1)+t+(3-t)+2=2t+3\le9\).

**Finite interval lemma.** For all nonnegative **real** \(n_i,l_i\)
with alternating totals \(m\) for \(n_i\) and \(0\le l_i\le n_i\),
some schedule satisfies \(\sum F\ge51m/64\).

[check_three.cpp](check_three.cpp) proves this by closed intervals
with integer endpoints. By homogeneity normalize \(m=65536\).
Rotate to a largest run at position zero and orient the list so
\(n_1\le n_5\). These choices preserve the set of bounds because the
cuts are exhaustive and reflection interchanges the two arms.
For the zero total the assertion is immediate.

Start all twelve intervals at \([0,65536]\). Tighten by the two
order constraints above, the two total equalities and the six
inequalities \(l_i\le n_i\). For example the lower bound on \(n_i\)
is at least the total minus the upper bounds on the two other
runs of its color. Three passes are used, and a box with an empty
interval is discarded. For a sum of contributing run lengths
intersect the interval sum with the known total minus the sum for
the complement of that color. Use lower endpoints for the lengths
and the positive appearances of \(a,b\), and upper endpoints for
the subtractions in \(2q-a-b\). The latter upper endpoints may also
be capped by the upper bounds for \(x,y\).

Discard the box if a schedule's resulting lower bound on \(2\sum F\)
reaches \(2\cdot51m/64\). Otherwise split the widest interval with
width greater than one, giving length coordinates four times the
priority. Both children include the integer midpoint, so they cover
every real point. A box no longer splittable without reaching the
target is a failure. The exhaustive run visited **167,397 boxes
with no failures**. This proves the lemma and (1).

For \(m\ge208\), \(51m/64-9\ge3m/4+3/4\), enough by the free-end
degree bound.

## Exact smaller sizes

For \(17\le m<208\) use the same interval search on integer boxes
with \(1\le n_i,\ 0\le l_i\le n_i-1\), now splitting disjointly
at the midpoint and its successor. Test (3), (4), (5) and the
three-group fixed bound directly against \(\lceil(6m+6)/8\rceil\).
For (5) the separation between the two length intervals lower
bounds the absolute difference. All other input bounds use the
appropriate signed endpoints as above. The expression
\(\lceil(a-k)/2\rceil\) is implemented by integer division of
\(a+1-k\) by two.

Of 876,965 boxes, 6,617 individual integer points reach the end
without these inequalities sufficing. They have only 33 distinct
ordered size lists, at \(m=18,21,22,26\). For each, forget the
gap counts and test **all** changes of color as unknown unit marks.
The robust [interval recurrence](UNIVERSAL.md#a-lower-bound-valid-for-every-completion)
certifies the required score on every list without any further
branching. The solver's full nested search includes these choices.
The recurrence is invariant under rotation, color exchange and
reversal with arm exchange. All original majority sites omitted
during balancing remain in the walk.

[check_three.py](check_three.py) invokes the interval certificate
and verifies each remaining order with both the C++ interval search
and its direct Python counterpart. The slack over the required
integer score was zero in 15 cases, one in ten, and two in eight.
It also tests the separate geometric estimates and counts physical
contacts on every schedule for the residual run orders, additional
random instances and large boundary examples. All 22,542 drawings
from 8,400 schedules on 175 words passed. See
[STATUS.md](STATUS.md#reproduction) for commands.

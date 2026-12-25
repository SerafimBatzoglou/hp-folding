# Four contacts across a change of orientation

**Theorem.** In the ordinary free-end square HP problem with no HH,
suppose the H sites of **either one** of the two index parities
are at pairwise distances at least six. There are no further
conditions on the H sites of the other parity. Then
[solve.best](solve.py) achieves at least three eighths of the
optimum with no additive loss.

In particular the pattern of two successive gaps of three allowed
here can occur arbitrarily many times. This removes the last
restriction imposed at X spacing six in [JOINED.md](JOINED.md).

## Bound for any selection

Use the notation of [PIVOT.md](PIVOT.md). From any input select H
sites with no two consecutive and with X sites at least four indices
apart. The other selected sites are Y. Recall that \(I\) counts
Y sites having no Y two steps away. Let \(D\) be the maximum number
of **vertex-disjoint** pairs of X sites four indices apart, measured
on the original linear word. The graph of such pairs consists of
paths, so greedy pairing from the left computes \(D\). In fact
on a path of \(t\) vertices this takes \(\lfloor t/2\rfloor\)
edges, the largest possible number.

Let \(F\) denote the maximum nested opposite matching in circular
order with two tokens per X and one per Y. There is a polynomial
algorithm scoring at least
\[
                          F-\min(I,D).                     \tag{1}
\]
For a selection eligible for the [endpoint construction](JOINED.md#joining-the-ends)
one can add **one** on the right. The code is in [pivot.py](pivot.py).

## An alternative to the three-state drawing

We keep the [reassigned groups](PIVOT.md#reassigning-partners-in-a-nested-matching),
opening and closing paths, and the same coordinate conventions.
A single is an X with one assigned Y, a double an X with two.
In a group, normalize the X arm to the left. Write \(d,e\)
for the incoming arm lengths to X and the first Y, and \(r\)
for the gap from first to second Y, zero for a single.

We give a second drawing of the same list. It will **never** need
state R. In the original rules, the only way to enter R from H or V
is to switch from V into a single. The opening ends in H. Among
transitions from H and V, the only way to end in V is to perform
a double by the horizontal finish, with X at \((u,v)\), first
partner \(Y_1\) at \((u+1,v)\), then second partner \(Y_2\)
above X. We look ahead one group whenever this would happen.

If there is no next group, or it is not a switch to a single,
perform the regular transition. The ordinary loss for incoming
V with \(d=4,\ e,r\ge4\) still replaces a double by a single
ending at its last Y, in H. Otherwise, if the double would end
in V just before a switch to a single, do the following.

* For incoming V with \(d=4,\ e\ge4\), use just the last Y,
  via the ordinary single with advance \(e+r\). This costs
  one and leaves H. In this extra case \(r=2\), since larger
  \(r\) already led to the ordinary loss.
* In all other cases stop the double at its **first** Y on
  a top row having both outer rays empty. For incoming H the
  relevant rises have height three or four. The height-two
  alternative for \(e=2\) is unnecessary since that double
  ends in H. For incoming V there is no switch for a double
  ending in V. Use the lower path of height three when \(e=2\),
  with the straight upper rise. For \(e\ge4\) use the lower
  path of height five and upper rise of height four, even
  when \(r=2\). Here \(d\ge6\) by exclusion of the first case.
  In each construction the stated two rays are vacant.

We now show how to route the switch after stopping at \(Y_1\).
Translate X to \((0,0)\), so \(Y_1=(1,0)\). Denote the single
by \(X',Y'\). Its center \(X'\) is on the arm of \(Y_1\).
The advance from X to \(Y'\) is \(2a+1\ge3\). That from
\(Y_1\) through \(Y_2\) to \(X'\) is \(2b+1\ge5\), since it
includes the even gap \(r\) and the original odd switch advance.
Take these respective paths, interpolating unit steps.

\[
\begin{array}{rcl}
 X &\to& (-a,0),\ (-a,1),\ (0,1)=Y',\\
 Y_1 &\to& (1+b,0),\ (1+b,1),\ (1,1)=X'.
\end{array}
\]

The paths have the prescribed lengths, stay on disjoint sides
and use only the two free rays and the empty row above. The
skipped \(Y_2\) is drawn at its actual backbone index. The four
corners are all H, and all four edges
\[
                 XY_1,\quad XY',\quad X'Y_1,\quad X'Y'
\]
score since no two selected sites are consecutive in the word.
Thus a double and a single requesting three pairs yield **four**
contacts. The last edge is horizontal with the upper half-plane
empty, giving H in the new orientation.

This procedure handles two groups together without changing the
positions in the sequence at which we resume. Every possible
entry into R has been intercepted. In particular a subsequent
switch from V into a double still uses the original rule and
earns both contacts. The argument does not assume any upper bound
on the arm lengths.

## Counting

Each loss of this second drawing requires an unchanged orientation
in V with \(d=4\), and ends in H. Two such steps cannot be
consecutive. Each uses the preceding and current X, and all centers
are distinct between groups. Thus their charged X pairs are
vertex-disjoint. Length four cannot cross the seam under either
padding convention. If \(q\) squares were formed, the second
drawing scores at least \(F+q-D\).

The first drawing from [PIVOT.md](PIVOT.md) always attains
\(F-I\). Taking the better certified count proves (1). When the
original drawing has no omissions the code may use it immediately.
Each drawing takes linear time after the quadratic matching step.
As in [JOINED.md](JOINED.md), an unselected endpoint pair adds a
separate contact when drawing the unpadded circle.

## Deducing three eighths

Now take all H's with no HH and X spacings at least six. Here
\(D=0\). Consequently we can use the full \(F\) with the usual
[rounding argument](BALANCE.md#consequences-for-square-hp).
The [endpoint cases with two Y ends](BALANCE_ENDS.md) used only
the absence of HH and of X spacings of two, and the matching bound.
For equal counts \(4k+1\) and two opposite H endpoints, omit both
endpoints and apply [the unpadded construction](JOINED.md#applying-the-extra-contact).
Deletion keeps \(D=0\), so the \(3k+1\) interior contacts for
\(k\ge1\) and the extra endpoint contact are all available.
This proves the theorem, including the small cases covered by the
earlier arguments. It also keeps the theorem of [PIVOT.md](PIVOT.md)
when \(I=0\) even if \(D>0\).

## Checks

[check_share.py](check_share.py) forces the two-group transitions
on 2,304 plans independent of the matching routine and adds 1,800
larger matched examples. It checks all four distinct contacts of
each rerouted square, identifies the charged pairs and tests
disjointness, and compares the greedy computation with an independent
path recurrence. It verified 3,792 squares and 63,622 claimed contacts
in total. The initial rule had R losses on 537 of the larger cases,
359 with no pairs of X's four indices apart. All 359 now attain the
full token bound. See [STATUS.md](STATUS.md#reproduction).

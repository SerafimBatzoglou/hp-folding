# Three partner sites can pay four contacts

Use the ordinary four-neighbor square lattice with both ends free.
Select nonconsecutive H's on the even padded circle of
[S67](TURN_PAIR.md), counting every original residue in each gap.
Let X and Y denote the two possible index parities.

**Theorem.** Suppose each of the \(r\ge1\) X runs has exactly two
sites. Permit each Y run to have any one of the following forms.

| Y count | Successive gaps | Score |
|---|---|---|
| 2 | even, at least four | 3 |
| 3 | 2, 2 | 4 |
| 4 | 2, any positive even number, 2 | 4 |

Exclude only the selection with one X run of gap at least four
and a single three-site Y run. In that case the outer two Y's
still give three by the first rule.

If \(s\) Y runs have at least three sites, a linear-time algorithm
achieves \(3r+s\) contacts, maximized over the permitted selections
of either parity. The full input, including all omitted H's, gets
an injective unit-step walk. Thus the new rule also reaches three
eighths for every input satisfying the numerical test of S67 with
this larger \(s\). In weighted matching terms, two X's against a
pair and a singleton normally cost seven half contacts. The new
rule earns four whole contacts per such block, however many occur.

## A switch with only one unused site

Assume a clear horizontal ending with old Y at \((0,0)\), old X
at \((1,0)\). On the first arm let the next designated H sites
be \(R,X_1,X_2\) at successive distances \(g,h,2\), where \(g\)
is even at least two and \(h\) odd at least three. On the second
arm take \(Y_1,Y_2\) at successive distances \(e,b\), with
\(e\) odd at least three and \(b\) even at least four. We obtain
three new contacts and **both rays clear**. All paths below are
lists of corners with unit steps between them. Put \(a=g/2\),
\(t=(h-1)/2\).

**If \(e\ge5\)** put \(u=(e-5)/2,\ v=(b-2)/2\).

~~~
(0,0) (1-a,0) (1-a,1) (1,1) (1,3) (2-t,3) (2-t,4) (1,4) (1,6)
(1,0) (2+u,0) (2+u,1) (2,1) (2,4) (2+v,4) (2+v,5) (2,5) (2,6)
~~~

The first arm stays at horizontal coordinate at most one. It
reaches \(R=(1,1)\) in \(2a\) steps and \(X_1=(1,4)\) in
\(2+2(t-1)+1=h\) more. The other arm stays at horizontal
coordinate at least two after departure. It uses \(5+2u\)
steps to \(Y_1=(2,4)\) and \(2+2v\) from there. Claim old X
against R, \(X_1\) against \(Y_1\) and the final rung.

**If \(e=3,\ b\ge6\)** put \(w=(g+h-1)/2,\ u=(b-4)/2\).

~~~
(0,0) (-w,0) (-w,1) (0,1) (0,3)
(1,0) (1,1) (2,1) (2,0) (2+u,0) (2+u,2) (1,2) (1,3)
~~~

In fact no intervening R is necessary here. Any odd advance
\(2w+1\ge3\) to \(X_1=(0,1)\) works. The right arm reaches
\(Y_1=(2,0)\) at step three, then uses \(2u+4=b\) more steps.
Its excursion is simple because \(u\ge1\). Claim old Y against
\(X_1\), old X against \(Y_1\) and the final rung.

**If \(e=3,\ b=4,\ g=2\)** take

~~~
(0,0) (-2-t,0) (-2-t,1) (-2,1) (-2,3)
(1,0) (2,0) (2,1) (-1,1) (-1,3)
~~~

**If \(e=3,\ b=4,\ g\ge4\)** take

~~~
(0,0) (-a,0) (-a,1) (-2,1) (-2,2) (-2-t,2) (-2-t,3) (-1,3) (-1,4)
(1,0) (2,0) (2,1) (0,1) (0,4)
~~~

In these last two cases \(Y_1=(1,1)\). The first arm reaches
R at \((-2,0)\) or \((-2,2)\) after exactly \(g\) steps,
then winds left and back in \(2t+1\) steps to \(X_1\) immediately
above R. Claim \(X_1\) against R, old X against \(Y_1\) and the
final rung. In the first drawing the two arms separate between
columns \(-2,-1\) above row zero. In the second they separate
between columns \(-1,0\) above row zero.

In every case each arm uses disjoint intervals when it revisits
a row. The only vertices at the maximum height are the endpoints
\(X_2,Y_2\) in that order. All three claimed pairs have at least
one new endpoint and are nonconsecutive along the chain. For the
cross-arm pair using R, the old Y is at least two steps before R
on one side and \(X_1\) at least three steps beyond it on the
other. This proves the switch. [one_turn.py](one_turn.py) uses
zero as the gap marker for the case that ignores R.

## The block induction

Keep the two alternatives of the [S67 induction](TURN_PAIR.md#the-induction),
now permitting the second alternative to have **one** unused Y
as well as a final pair. If the next block has two close X's
and two far Y's, apply the switch just proved with this unused
site as R. With two unused sites the original S67 switch still
works. All other old transitions can pass over the unused sites.

Here is the stronger directed rule. Allow a block with three Y's
in inward order at gaps \(2,k\) for **any** even \(k\ge2\).
Call it a triple. Let the running target gain four on every triple.

* With close centers, a triple at the opening can put the first
  X against the first pair horizontally. This earns two and leaves
  the Y ray free. A right slide to the third Y earns two more.
  An ordinary link instead gives a clear witness with three
  contacts, since the X advance is two.
* At a later triple, start with the previous clear witness at
  deficit at most one. Square on the first Y for three contacts.
  With close centers take the vertical turn on the last two Y's,
  and with far centers the horizontal double on them. Either earns
  two because the advance to the second Y is two. The total of
  five pays the old deficit and the new target.
* For the clear alternative after the square, when the X gap
  is two, link to the second Y. This leaves the third Y unused
  and both rays clear. When the X gap is at least four, link
  directly to the third Y, skipping the second. Both advances
  are at least four. The score gain in either case is four.

This establishes the two alternatives at every prefix unless
the initial block is a triple with far centers. The argument
uses only the explicit moves in [hook_pairs.py](hook_pairs.py)
and the new switch. In [priced.py](priced.py) the optimizer
retains the best trace by interface and last used Y at a block
boundary. All continuations above depend only on those data and
the prescribed remaining lists.

For the circular selection theorem, each triple has gaps two in
both directions. Start at an X run immediately after a Y run of
length other than three if available. Otherwise start at a close
X run if there is one. The outermost Y run is the preceding run,
so either choice avoids the exceptional opening. In the remaining
case every block is a triple with far centers. Use the vertical
opening on the first pair and pivot to the last Y. The pivot
has X advance at least four and Y advance two, earns one and
ends clear. Thus the opening gives three clear. Preserve the
one-contact deficit by the clear construction at intermediate
triples. Take five on the last block. There is a last block
distinct from the opening when \(r\ge2\). This explains the
single exception in the theorem.

## Linear search and checks

In the [six-tag scan](turn_pair.py), permit the new transition
from r to u at gap two for four contacts. It closes a triple.
The rest of the S67 proof of the scan applies unchanged. The
only excluded selection has weight four and exactly five sites,
with the X sites at distance greater than two. No close X pair
can cross the padded seam. If the relaxed maximum returns this
exception, repeat once forbidding triples and once requiring
every X gap within a run to be two. A legal competitor of value
at most four has just one block or is empty, so the two passes
are exhaustive. It is essential to try both in case of a tie.
The rotation, plan and drawing still take linear time.

To run just this linear algorithm on a word w, independently of
the other candidates in the combined solver, use the following code.

~~~python
from hook_pairs import draw, realize
from turn_pair import run_plan, select

def triple_fold(w):
    n = len(w) + 4 + len(w) % 2
    target, h, p = max((*select(w, p, triples=True), p) for p in (0, 1))
    plan, bound = run_plan(h, p, n)
    value, trace = realize(w, plan, turns=True)
    walk, claims = draw(w, trace)
    assert target == bound <= value == len(claims)
    return walk
~~~

Run [audit_one_turn.py](audit_one_turn.py) with Python 3. It
checks 17,688 parameter choices for the switch and 7,779 directed
plans drawn from every string of the six block types through five
blocks satisfying the opening test, including the all-far triple
case. It also checks 2,652 selections where triples have two short
gaps and a far triple is present, 240 longer noisy examples and
401 direct subset tables over 196,224 possibilities. The latter
include the regression word HPHPPPPPPHPPPPPHHPPPHPPHPHPHPP
where an invalid single-block triple ties a legal one. There were
208,351 verified claims across 11,025 complete drawings.

For the 94-site example in the audit, the two arms use the
seven blocks with X gaps \(4,2,2,2,2,2,4\), Y gap lists
\((4),(2,2,2),(6),(2,2),(6),(2,2,2),(4)\), and three-step
switches. The S67 fixed-plan search gave 23 contacts in both
directions. The new score is 24 in each direction. This repairs
a loss in the weighted proof. It does not set an upper bound on
physical folds. External review and formal verification are pending.

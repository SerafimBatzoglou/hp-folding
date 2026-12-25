# Two centers against two singles or two pairs

Consider a linear HP word on the ordinary square lattice. Append four
P's for even length or five for odd length, to be erased at the end.
Select a circular subsequence of H's, no two consecutive in the
original word. All gaps count actual backbone steps. Name one index
parity X and the other Y.

**Theorem.** Suppose the selected circle has both parities. Each X
run must have two sites, at any even gap. Each Y run must be either

* two sites at distance at least four, or
* four sites with successive gaps \(2,g,2\), for any even \(g\ge2\).

Write \(r\) for the number of X runs and \(s\) for the number of
four-site Y runs. A linear-time algorithm maximizes \(3r+s\) over
all these choices and constructs an injective unit-step fold of the
entire word with at least that many nonconsecutive adjacent H pairs.
There is no restriction on the unselected letters, including HH.
There is no loss for the ends.

In particular, writing \(m\) for the smaller original H count by
index parity, any such selection with
\[
                   m \le 4r-1+\lfloor4s/3\rfloor
\]
gives the desired three eighths. Indeed the contact degree bound
on that parity gives \(\mathrm{OPT}\le 2m+2\). Any tighter valid
upper bound \(U\) also suffices if \(8(3r+s)\ge3U\). This is a
sufficient condition. The unrestricted approximation problem is open.

## Matching and local geometry

Start at the beginning of an X run and read the selected circle
as a list of \(2r\) alternating runs. Pair the outermost runs,
then the next two inwards, and so on. Each block consists of two X's
on one arm and two or four Y's on the other. The arm carrying X
alternates. More generally the proof works on **any** such nested
plan, allowing unmatched residues between blocks. The two kinds
of Y list correspond to two L's or two S's in [S59](HOOK_PAIRS.md).
The target is three or four contacts per block, respectively.

Use the [S59 horizontal interface](HOOK_PAIRS.md#interfaces-and-drawing-rules).
The endpoints X and Y are adjacent on a row. All higher rows are
free. A clear interface also promises both outside rays on its row.
A previously unused Y is still ahead of the corresponding endpoint
along the chain. A switch exchanges the roles of the two arms.
Both advances to the next X and Y are then odd and at least three.
All moves include every intermediate residue, including any skipped Y's.

### The new move

Start clear. In coordinates adapted to the switch, the old Y is
\((0,0)\) and the old X is \((1,0)\). Suppose that on the first
arm we encounter H sites \(P,Q,X_1,X_2\) at successive advances
\(g,2,h,2\), with even \(g\ge2\) and odd \(h\ge3\). Here P names
an H site. On the other arm we encounter \(Y_1,Y_2\) at advances
\(e,b\), odd \(e\ge3\) and even \(b\ge2\). Require \(e+b\ge7\),
automatic for two L's. We will end clear and earn at least three.

Read coordinate lists as horizontal and vertical paths through
successive corners, omitting zero-length segments. Set
\[
 a=(g-2)/2,\quad t=(h-1)/2,\quad
 u=\max(0,(e-5)/2),\quad v=(e+b-7)/2-u .
\]
All are nonnegative integers. Take the following two paths.

~~~
(0,0) (-a,0) (-a,1) (1,1) (1,3) (1-t,3) (1-t,4) (1,4) (1,6)
(1,0) (2+u,0) (2+u,1) (2,1) (2,4) (2+v,4) (2+v,5) (2,5) (2,6)
~~~

The first path stays at horizontal coordinate at most one, the second
at least two after leaving its start. Each horizontal excursion
returns on a fresh row. The first path reaches \(P=(1,1)\) after
\(2a+2=g\) steps and \(Q=(1,3)\) two steps later. Its next
\(2t+1=h\) steps reach \(X_1=(1,4)\). The second path has
length \(5+2u+2+2v=e+b\). The only sites on row six are
\(X_2=(1,6)\) and \(Y_2=(2,6)\).

Claim the old X against P, \(X_1\) against Q and \(X_2\) against
\(Y_2\). If \(e\ge5\), the second path reaches \((2,4)\) in
exactly \(e\) steps, so \(X_1\) also touches \(Y_1\).
All claims are noncovalent. In particular Q is at least three
steps from \(X_1\), and P is internal to the new arc and separated
from the old X by the old rung's exterior arc on one side and the
rest of the new paths on the other. Every claim has a newly drawn
endpoint. This proves the move, called tall in [turn_pair.py](turn_pair.py).

## The induction

Call two Y's an L block and four Y's an S block. In either block
call the centers close if their gap is two, far otherwise. Let \(T\)
be the sum of the targets through the current block. After **every**
nonempty prefix we retain one of the following two sets of witnesses.
The drawings in a set may be different.

1. A horizontal ending of score at least \(T\), and a clear
   ending of score at least \(T-1\).
2. An ending of score at least \(T\) that can be capped immediately,
   and a clear ending of score at least \(T-1\) with the final two
   Y's of the block still unused.

In particular a score-\(T\) witness in case 2 may be vertical.
Only the clear witness in case 2 needs to continue.

**Opening.** For L open on one Y and use a slide for \(1+2\),
or an ordinary link for \(1+1\) clear. For S use the horizontal
two-Y opening on the first pair. This earns two and leaves the
Y ray free. With close centers slide right to the third Y for two
more. With far centers use a horizontal double on the last pair
for two more. For the clear alternative link to the fourth Y,
skipping the third. The Y advance is at least four. The X advance
is either at least four or exactly two with the Y ray already
free. In either case both rays are clear afterward. This gives
case 1 for both kinds of block.

**Common move.** From clear, a square on the first X and the
first Y earns three and spends both rays. With L, a link to the
remaining endpoints earns one more. With S and far centers use
a horizontal double to the second and third Y's for two more,
leaving the fourth unused. This is legal even from spent since
the first Y advance after the square is two. With S and close
centers take the vertical turn on the same two Y's for two more,
again legal because the first advance is two. All three choices
beat the block target by one. Thus the old clear witness always
yields a new full-score witness. It is horizontal except possibly
for S with close centers.

**Maintaining the clear witness.**

* For L with far centers the square and link already end clear.
* For L with close centers in case 1, take the full-score horizontal
  witness, use a plain switch and a link for two contacts. The
  switch clears both rays and the link preserves them. In case 2
  the two unused Y's supply P and Q in the new move. Its three
  contacts preserve the deficit of at most one and leave both rays
  clear. This is the only step that needs the new geometry.
* For S with far centers use the old clear witness, square on the
  first Y, then link to the third, skipping the second. Both link
  advances are at least four. This earns four and ends clear.
* For S with close centers again square on the first Y, then link
  to the second. Both link advances are two, so the two straight
  rises restore both free rays. The last two Y sites stay unused.
  This is case 2.

All unused sites are included at their actual distances in the
next switch or final cap. The S59 caps accept either horizontal
or vertical endings. Erasing the padding preserves every claimed
contact and gives a linear walk with both ends free. This proves
the drawing assertion for arbitrarily many blocks, independently
of the sizes of the gaps at the switches.

## Optimizing the subsequence

The [selector](turn_pair.py) scans the word once for each parity
choice and each of six possible starting tags. The tags refer to
the last selected site. The allowed tag paths for one X and Y run
are \(u,a,b,y,u\) and \(u,a,b,y,r,t,u\). Only a and b are X.
The direct transition from y to u requires gap at least four and
earns three. The transitions from y to r and from t to u require
gap exactly two, with four earned on the latter. All other gaps
must be at least two.

Keep the maximum score and a predecessor for each tag and the
distance to the next index capped at four. Skipping advances
the distance, taking an H resets it to one. The initial distance
is four because of the padding. After the last letter require
the starting tag again. The padding advances the distance back
to four, so this handles runs crossing the seam, including the
case of two Y's on opposite sides of it. Every positive closed
trace consists of complete allowed runs on the circle, and
cutting any feasible selection at the seam gives such a trace.
This proves optimality. An empty trace yields zero.

There are constantly many states. The matching uses a linear list
of runs. In [the drawing optimizer](priced.py), each such block
has two centers and at most four Y's, hence constantly many
states. The new move scans a switch arc for suitable P and Q.
There are constantly many possible starts per block and the
scanned arcs of different switches on one strand have disjoint
interiors. Together with path reconstruction this takes linear
time and space. The combined [solver](solve.py) tries this
construction when its earlier candidates have not met the
three-eighths upper-bound test. It also tries the new move in
the separate quadratic weighted matching search on less
restricted plans. The theorem only requires the linear procedure.

## Two ways to gain a fourth contact

These extra paths are optional for the induction. Keep the notation
of the new move. Write \(P,Q\) for the two intervening H's as before.

**Low route.** Use the following first arm.

~~~
(0,0) (0,1) (1-g,1) (1-g,0) (-g,0) (-g-t,0) (-g-t,1) (-g,1) (-g,3)
~~~

For \(b=g+2\) take the first second-arm path below with \(w=(e-1)/2\).
For \(e=3,\ b\ge g+6\) use the second with \(w=(b-g-4)/2\).

~~~
(1,0) (1+w,0) (1+w,1) (1,1) (1,2) (1-g,2) (1-g,3)
(1,0) (1,1) (2,1) (2,0) (2+w,0) (2+w,2) (1-g,2) (1-g,3)
~~~

The first arm reaches P at \((1-g,1)\), Q at \((-g,0)\) and
\(X_1\) at \((-g,1)\) after the specified advances. The second
arm reaches \(Y_1\) at \((1,1)\) or \((2,0)\), with remaining
length \(g+2\) or \(g+4+2w\), respectively. On rows zero and
one the arms occupy disjoint horizontal ranges. Row two separates
at columns \(-g,1-g\) and only the endpoints occupy row three.
Claim \(X_1\) against both P and Q, the old X against \(Y_1\),
and the final rung.

**High route.** For \(g\ge4\) and \(e+b\ge h+4\), put
\(w=(e+b-3)/2\). Use these arms.

~~~
(0,0) (-a,0) (-a,2) (0,2) (0,1) (1,1) (1+t,1) (1+t,2) (1,2) (1,4)
(1,0) (1+w,0) (1+w,3) (2,3) (2,4)
~~~

Here \(a\ge1,\ w>t\). The first arm reaches P at \((0,2)\)
in \(2a+2=g\) steps, Q at \((1,1)\), and \(X_1\) at \((1,2)\).
The second arm has length \(2w+3=e+b\) and passes outside the
first on rows one and two. The top row again contains just the
two endpoints. Claim \(X_1\) against P and Q, old X against Q,
and the final rung.

## An obstruction to the old moves and the checks

Take the 70-site word whose zero-based H indices are

~~~
0 4 7 9 13 15 18 20 23 25 29 31 34 38 41 45 48 50 53 57 60 62 65 69
~~~

The all-token outer-to-inner matching with even X has block
types L, S, L, S, L. The inner three blocks have close centers.
Its weight is 34 half contacts, the maximum since every Y unit
is used. The [old fixed-plan optimizer](hook_pairs.py) obtains
16 in both readings. Recounting the actual walks gives 16 as well.
The high route with \((g,h,e,b)=(4,3,3,4)\) in the middle
raises both readings to 18, one above the target. This concerns
a particular plan and move set. The example was already covered
by [the small-count approximation theorem](UNIVERSAL.md).

Run [audit_turn_pair.py](audit_turn_pair.py) with Python 3.
The local checks cover 25,632 valid parameter and route choices,
including the shortest lengths and zero-width excursions. The
tests also exercise every sequence of the four block types through
length five (1,364 plans), and 400 longer plans totaling 9,743
blocks. An independent index-pair recount on 4,868 complete
drawings verified 109,704 distinct contact claims counted across
the drawings. Additional tests include 800 random folds, 120
longer plans with extra H's, and comparison to literal subset
search on 640 tables with 785,920 subsets. The proof is by the
paths and induction above. External review and formal verification
are pending.

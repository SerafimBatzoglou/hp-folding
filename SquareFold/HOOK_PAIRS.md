# Weighted matching with a pair of centers between successive Y sites

**Update.** [S65](FLANK.md) only needs one of the flanking
gaps to be at least five. The quadratic selection routine now
uses this relaxation.

**Update.** [S61](SURPLUS.md) settles every full-list case under these
spacing conditions, for arbitrary endpoints and parity counts.

Consider a linear HP word with free ends on the ordinary square grid.
Append four P's if its length is even and five otherwise to form an
even circle. Select any H sites, with none consecutive. Call those
of one index parity X and the others Y. The following condition uses
**only the selected sites**, measured at their original positions.

* Between successive Y's in cyclic order, either all X gaps are at
  least four, or there are exactly two X's, two steps apart, with
  at least five steps from each end of the pair to its flanking Y.

The two flanking Y's can coincide for a single Y. The case of an
empty color has score bound zero. There is no limit on close pairs of
either parity. In particular the other X runs can mix arbitrary gaps
of four or more, and Y runs can mix arbitrary even gaps starting at two.
Opposite parities can be three steps apart outside the indicated pairs.

**Theorem.** Write \(x,y\) for the selected counts and \(m=\min(x,y)\).
There is a polynomial algorithm giving a simple unit-step fold of the
whole word with at least
\[
                         \lceil 3m/4\rceil
\]
nonconsecutive H–H contacts. More precisely it satisfies the weighted
score bound and sufficient test of [S58](ROUND_UP.md#a-quantitative-statement-for-arbitrary-words)
and the earlier [S50 bound](RANKS.md) rounded down. Here and below a
site left out of a matching still appears in the walk.

For the **whole H list**, the resulting score is within one contact
of the integer three-eighths target. The combined [solver](solve.py)
attains \(3\,\mathrm{OPT}/8\) under any of the following conditions.

1. The degree bound \(U=\min(2x+e_X,2y+e_Y)\) is at most \(2m\),
   where \(e_X,e_Y\) count the chain ends of the indicated types.
2. \(m\equiv3\bmod4\), or \(x-y\ge 1+(m\bmod4)\), or
   \(y-x\ge\sqrt{3m}\).
3. The chain ends are H's of opposite parities and at least one
   of the following holds. We have \(x>y\), or \(m\not\equiv1\bmod4\),
   or the **unpadded** circle after omitting just the Y endpoint from
   the selection still satisfies the pair condition above.

For example, among balanced inputs in this class a possible exception
needs opposite H endpoints, \(m\equiv1\bmod4\), and deletion of the
endpoint Y must disrupt the pair condition across the seam. The
[special case without two-step X gaps](ROUND_UP.md) has no balanced
exceptions. All these are sufficient conditions. The unrestricted
theorem is open.

**Update.** [S60](INSIDE.md) makes the score strictly greater
than three quarters of positive m and closes all balanced cases.
The S59 audit counts below refer to commit 901749c.

## Matching and the source of the extra contact

Use the [S39 units](PRICED.md). Each X is one token. Pair successive
Y's two steps apart greedily from the start of each cluster, giving
units S of two Y's and L of one. They cost four and three respectively
in **half** contacts. Match X's against units in nested order. A block
is a maximal sequence of pairs with the X arm unchanged, as the two
arms of the circle are read inward. In each block regroup the retained
Y's with the singleton first in each odd two-step cluster. This
preserves the weight since no retained pair splits and at most one
singleton lies in each cluster.

For any such plan of cost \(h\) we prove the following in **either**
reading, with the choice of moves dependent on that reading.

* A single block gives at least \(\lfloor h/2\rfloor\) contacts.
* At least two blocks give at least \(\lceil h/2\rceil\) contacts.
* A single block of \(q\) centers against \(q+1\) units with a
  positive even number of L's gives at least \((h-2)/2\) contacts,
  now counting the cost of all \(q+1\) units.

Why can the short pairs be kept? If a block uses a two-step X gap,
the previous center on that arm, if any in the same block, is
separated from the pair by an **intervening Y**. This is true even
if the matching skips other X's. The analogous fact holds after
the pair. The intervening site lies at odd distances at least three
from both X's, so the gap has length at least six. A hook can pay
for an extra contact there while preserving both free rays. If the
block instead starts at that pair after a switch, the advance to
the first X from the previous last Y is at least five. At a switch
out of the pair the advance from the last X to the next first Y
is also at least five. These four facts are the only additional
hypotheses in the finite proof.

## Interfaces and drawing rules

On a horizontal contact keep the ray bits of [S1](STRIP.md).
Bit one is the X side, bit two the Y side. The area above is
empty. Use V of [S36](PIVOT.md) as a fifth interface. With the
old X arm on the left, X is at \((0,0)\), Y at \((0,1)\), the
negative rays on both rows and the area above row one are empty.
At a switch normalize with the **new** X arm on the left.

At each center consume one to three Y sites, using the last and
optionally one earlier site. At most one site can be skipped
before the first used Y. Thus three consumed sites require a double.
Let \(d,e\) be the actual advances to the new X and first used Y,
and \(r\) the distance to the second used Y, zero for a single.
A single scores one, a double two, before any stated bonuses.
A final unused Y can be passed over at block exit. This only
increases the next odd distance or cap by an even number.

The following rules describe [options and routes](hook_pairs.py).
Write \(R(t)=2[t=2]\) for a horizontal output mask.

* Start by the lower U for a single, giving mask 3. For a double
  take the horizontal [S39 opening](PRICED.md) with mask \(R(r)\)
  or the [S55 vertical opening](CARRY.md) giving V. In the latter
  case the first Y is immediately right of X and its last partner
  is above X.
* From horizontal on a switch use the ordinary height-three
  switch giving mask 3 or extend it into V for a double. With
  mask 3 a single also admits the [one-row square](CHAIN.md),
  earning **two** extra contacts and leaving mask 0. With
  \(d\ge5\) a double also admits the horizontal
  [S11 double](CAPACITY.md) giving \(R(r)\).
* From horizontal on an even single, the ordinary link leaves
  both rays clear if \(d,e\ge4\). Otherwise preserve the incoming
  bits and add the bit of each side advancing two. A right slide
  needs the Y bit and either the X bit or \(d=2\), gains one extra
  contact, and leaves \(R(e)\). Its reflection exchanges sides.
  These are exactly the [S1 paths](STRIP.md).
* In addition, on an even single with a free X ray, \(e\ge4\),
  and an intervening Y at distances \(u,d-u\) both odd and at
  least three, take the [S14 hook](CHAIN.md#rung-paths). On the
  left visit
  \[
  (-a,0),(-a,1),(0,1),(0,2),(-b,2),(-b,3),(0,3),(0,4),
  \quad a=(u-1)/2,\quad b=(d-u-3)/2 .
  \]
  The intermediate Y at \((0,1)\) touches the old X. The ordinary
  height-four link on the right needs no free ray. Both outgoing
  rays are free, and one extra contact scores.
* On a horizontal even double with \(d\ge4\), take the horizontal
  double to mask \(R(r)\) if \(e=2\), the Y bit is free or \(d\ge6\).
  Alternatively at \(d,e\ge4\) take the even link into V. With
  \(d=2\), use the height-two link into V whenever \(e=2\), the Y
  bit is free or \(r=2\). Indeed to turn a link ending at
  \((0,h),(1,h)\) into V extend the right arm through
  \((r/2,h),(r/2,h+1),(0,h+1)\). The X ray is clear, and the Y
  ray is needed only at \(r>2\). This proves all the turning rules.
* From V on a switch use the [S36 low switch](PIVOT.md) for a
  double to \(R(r)\). If \(e\ge5\), [S55's high switch](CARRY.md)
  gives mask 3 for a single or V for a double.
* From V with \(d=2\), use only a single with \(e=2\). The two
  paths go through \((-1,0),(-1,1)\) and \((0,2),(-1,2)\)
  respectively. The new X also touches the previous Y at \((0,1)\).
  This earns one extra contact and restores V. The new left rays
  are disjoint from the old drawing by the V promises.
* From V with even \(d\ge4\), use the [S36 pivot](PIVOT.md) for
  a double if \(e=2\), \(r=2\) or \(d\ge6\), ending in V. For a
  single use the same rise only up to its horizontal edge. The
  low rise to row three leaves mask 3 for \(e=2\) and mask 1
  otherwise. At \(d\ge6,e\ge4\) use the higher rise to row five
  of [S55](CARRY.md), with the upper arm's excursion on rows two
  and three, giving mask 3.

Close above the final horizontal rung, or to the left of V, by
the ordinary U cap. Every prescribed contact is distinct. The
hook and slide each introduce a new endpoint for their extra
edge, and an intervening H in a hook lies strictly inside an arm
advance. It cannot have been assigned to another center. All
contacts have original index separation at least three, including
the two sides of the square. All steps use only the promised
regions. Removing the padding leaves an injective unit-step walk
of the original linear word with both ends free.

## Finite induction without a length cutoff

Here is a complete description of [the verifier](check_hook_pairs.py).
A unit feeds one X and either L, S or T on the other arm. Use T for
a pair continuing a two-step cluster. An initial cluster letter
is L or S. The first Y gap of a within-block L or S has label four,
meaning at least four even steps. T has first gap exactly two. Every
pair has internal gap two. At a switch use the odd first gap label
three, raised to five when leaving an X pair. At the opening use
three as a placeholder. Sums across skipped sites are valid lower
bounds of the correct parity. A tested equality to two is exact.

The X label at the opening is five, on a switch three or five,
and within a block two, four or six. Two is exact. Four means any
even gap at least four and six promises an available hook. Permit
two only just after five or six, and after two require six for
the next within-block step. This includes every list by the
intervening-Y observation. In particular label an advance with a
hook by six even when no drawing eventually spends it.

A record \((f,I,J,v)\) gives a drawing with interface \(f\),
pending suffixes \(I,J\) of the X and Y gap lists, and a lower
bound \(v\) for twice its score less **all** charges read. Begin
at the opening symbol with empty lists and value zero. Append
the labels of a unit to each record, subtract its charge and
try taking the first pending X with all allowed prefixes of J.
Add twice the earned score. Try again while any X remains. At
equal interface and suffixes retain the maximum. We may discard a
horizontal record dominated by another with both at least its
rays and at least its balance.

Keep just
\[
       |I|\le1,\quad |J|\le1+|I|,\quad v\ge-2-4|I|,
       \qquad v\gets\min(v,2+(v\bmod2)).
\]
These operations weaken or discard lower bounds. At a block
boundary keep only records with no X and at most one Y pending,
and forget that Y. Check for a final value at least \(-1\) at
every possible end of a single block and at least zero after
any switch. These imply the first two guarantees by integrality.

For the third guarantee use one block and feed the first L for
charge **one** with no X. The L remains in the pending Y list
until used or skipped. If it comes first, the next unit feeds the
opening X, possibly with T. All subsequent L's cost three and
all pairs four. Track zero, odd or positive even L count. At
every possible end with positive even count check for a boundary
value at least zero.

The update depends only on the retained records, allowed next
gaps and the indicated flag. Visiting each reachable state once
therefore proves the assertions by induction for arbitrary input
lengths. The C++ replay uses a common gap buffer with suffix
lengths, enumerates assignments recursively, retains all ray
masks and keeps the last gap labels separately.

| Search | States | Transitions | End tests |
|---|---:|---:|---:|
| Python, ordinary | 35,286 | 387,097 | 387,097 |
| Python, spare L | 13,816 | 96,058 | 47,331 |
| C++, ordinary | 66,237 | 734,047 | 734,047 |
| C++, spare L | 25,913 | 182,732 | 89,714 |

## Counting and endpoints

The three guarantees are exactly the floor and the two improved
roundings needed for [S58](ROUND_UP.md). The weighted interval
optimum, the search maximizing switches among ties, and the search
for a spare L have unchanged token input. Hence the proof of
[S58's shift count](ROUND_UP.md#counting-the-shifts-that-could-need-rounding-down)
applies, including its inequality
\[
       A(4V+1)\ge 2A(4B-\ell)-4B^2+\ell^2+M+2E-P
\]
for \(A=x>B=s+\ell>0,\ P=A-B\). Here \(s,\ell\) count pairs and
singletons, \(M\) is the [mixed rank count](RANKS.md) and \(E\)
the [recovery count](RECOVER.md). The derivation of
\(V\ge\lceil3m/4\rceil\) in S58 uses just these bounds and the
balanced-token estimate when \(B\ge m\). At \(s=0\) the latter
still applies. Thus the result applies on arbitrary selections.

For the full list, \(U\le2m+2\) since each H has two available
directions plus one if it is an endpoint. This gives the
one-contact statement and claims 1 and 2 for \(m=3\bmod4\).
For the remaining two inequalities of claim 2 use the numerical
proof in [S58](ROUND_UP.md#passing-to-the-whole-h-list). Here
are the details of its prerequisites.

* For \(m\le18\) use [S14](CHAIN.md), and with at most three
  runs per color use [S23](THREE_RUNS.md). Neither needs further
  spacing conditions.
* With no S and unequal counts, [S52](STRICT.md) gives more
  than \((m+1)/2\) pairs since the larger count is at least \(m+1\).
  The floor of three halves times the integer count suffices.
  With no L use [S53](BRIDGE.md). Any two-step X gap is a component
  by itself there, since the next X on either side is separated
  by an intervening Y.
* At \(B\ge m-4\) and unequal counts [S49's proof](JUNCTION_WEIGHT.md)
  uses only the matching floor, the counts and the small-count and
  small-run results. The remaining \(B<m-4\) argument in S58
  uses just the displayed inequality and [S52](STRICT.md).

For claim 3, use the original even circle **without** padding,
omitting only the X endpoint from the selected sites. This preserves
the pair condition. The X run at that end merely shortens. The
distance across the seam from the Y endpoint to the nearest remaining
X is at least three, and if it is three that X was two steps from
the omitted X. It cannot belong to a surviving pair. No two-step
gap is created across the seam. For either endpoint omission the
circle is then used only if the pair condition holds. Draw the
entire circle and open the seam. Its edge gives a further contact
in the linear word, distinct since one endpoint was not selected.
In particular no hook can claim the seam, since its two sites have
cyclic separation at least three on both sides.

When \(x>y\), omission of X gives at least \(1+\lceil3m/4\rceil\)
including the seam. Otherwise it gives at least
\(1+\lceil3(m-1)/4\rceil\). This suffices for \(U\le2m+1\) except
in residue one. If omitting Y is also allowed, then at \(x<y\)
the count remains \(m\) after this omission. At \(x=y\) use the
two inequalities of [S48](EITHER.md), which require only the
two matching floors on these selections and the extra seam edge.
This proves claim 3.

## Algorithm and checks

[hook_pairs.py](hook_pairs.py) keeps all Y sites for each choice
of parity on an arbitrary input. Within each arc between Y's take
the longer of a greedy list of X's spaced at least four and a
permitted pair. Exclude X's adjacent to a Y. Independent arc
choices maximize \(x\) for this Y set by the earliest-finish
rule. With no selected pair, the [S58 solver](priced.py) already
uses that list. Otherwise solve the weighted matching and reconstruct
the drawing by [the interval and partner programs](priced.py).
They allow up to three consumed Y's per center. Scan the gaps between
used X's for available hooks. All these advances are disjoint
within a plan. As in S58 the time and space are quadratic, including
the searches for better rounding. The solver also tries both unpadded
endpoint selections when permitted. Its early return on the
[three-arm family](THREE_ARMS.md) is exact.

Reproduce with the following commands.

~~~sh
python3 check_hook_pairs.py
clang++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_hook_pairs.cpp -o .scratch/hook_audit
.scratch/hook_audit
python3 audit_hook_pairs.py
python3 check_small.py 15
~~~

The [path audit](audit_hook_pairs.py) checks 11,777 individual
transitions for incoming and outgoing clearance, contacts and
unit steps. Across 8,278 complete walks it verified 257,590 claimed
contacts, including 15,744 hooks and 3,239 shared partners. It
also checked 31,524 selection maxima. Of 2,400 larger selection
tests, 1,350 retained more X sites than the older greedy rule.
The full solver passed all 65,520 exact comparisons through length
15, with minimum observed ratio \(1/2\) on positive optima.

The current rules cannot simply allow chains of three X's two
steps apart. For example, start with one L, then switch at advances
five and three to a block of three S's, with both X gaps two and
both between-pair Y gaps four. This costs 15 half-contacts, but
the one-direction verifier gives only seven contacts. This is
a limitation of this induction. It gives no upper bound on the
actual optimum.

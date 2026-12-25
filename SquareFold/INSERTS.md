# Isolated H's between successive pairs of units

**S105.** Fold a finite linear HP word on the ordinary square lattice by
an injective unit-step walk with free ends. Score only nonconsecutive
adjacent H pairs. Let \(m\le M\) be the numbers of H's on the two
index parities. In the circular list of H sites, a **run** is a maximal
block of one index parity. Call it eligible when at least one of its H's
has no H neighbor along the linear backbone. Let \(s\) be the smaller
of the two numbers of eligible runs by parity.

**Theorem.** The polynomial algorithm [solve.best](solve.py) obtains
at least \(3\,\mathrm{OPT}/8\), with no subtraction, if either

* \(s\ge m/4+2\), allowing arbitrary consecutive H's, or
* there are no consecutive H's and \(s\ge m/4\).

The previous general threshold in [S75](BUNDLES.md) used coefficient
\((\sqrt5-1)/4\), approximately 0.309. Below we give a stronger test
using the full run sizes. It works with unbounded lengths, imbalance
and spacings. The all-word three-eighths question remains open.

## 1. A rule for repeated changes of orientation

Use [S83](SWING.md#1-the-drawing-theorem) on a circle padded to even
length with four or five P's. Read the left arm forward, the right
arm backward, inwards in both cases. In a nested list the left sites
appear in that order, then the right sites in reverse order. The
two arms are disjoint. There are two kinds of matches.

* A base match has X on the left, Y on the right, where X and Y are
  the two parities. A unit on either side is a single H or two H's
  at distance two. With no change of orientation, a singleton has
  incoming advance at least four and a double at least two. Pay
  \(2+|g||t|\) half contacts for a match of units \(g,t\).
* A reversed match has one Y on the left, one X on the right. With
  no change, require even advances at least two on both sides.
  Pay **four** half contacts for the first reversed match in a block
  and **two** per additional reversed match.

At every change, both advances must be odd and at least three.
Advances start at the last site of the preceding unit on that arm.
There is no incoming requirement at the opening. Reduce four to
three if the entire list consists of one reversed match. Write
\(w\) for the total. We obtain at least
\[
                  \lfloor w/2\rfloor-c
\]
contacts, where \(c\) counts the two end arcs of length one (zero,
one or two such arcs). In particular a sequence of \(h>0\) reversed
matches earns \(h+1\) contacts beyond the base accounting, subject
only to the stated single-match convention.

**Finite proof.** Use exactly the geometric moves, openings, pending
suffixes and switches of S83, including the possibility of discarding
a record which has not physically started its last block at a switch.
The two changes are the allowed feeds and the amount deducted.
A state represents a set of alternative drawings, each with an interface,
up to two pending advances per arm and a lower bound on twice
the contacts minus charges. The additional bit is the last orientation.
For base feeds the two sides independently use advances
\((4),(4,2),(2,2)\), omitting the last choice at openings and
changes. For a reversed feed after a reversed feed use \((2)\)
or \((4)\) independently. At changes replace each first advance
by three plus two per skipped pending site on that arm. A 2 is
exact and 3 or 4 permits arbitrary even increases.

[The first check](check_inserts.py) uses the S83 transition directly
and adjusts its balance after the transition. For a reversed match
this subtracts one more on entry and refunds one on repetition.
The clipping and pruning in S83 precede this shift and can only
weaken promises. The first reversed match at the root has balance
at least \(-2\) before the single-match adjustment. **Every other**
nonempty prefix has a record of balance at least \(-1\).
We retain the original price four when continuing from the root
in reversed orientation. This proves the claimed floor at stopping.
The state covering relation of S83 is used only within an orientation.

[The second check](replay_inserts.py) uses the independent S83 moves
in physical left and right coordinates, deducts the price before
closure, and uses five as the lower bound after any nonempty skip.
It distinguishes a lone reversed match and rechecks closure of a
minimal family. The first check visits 323 states including the root
and 2,995 transitions. The replay has 243 states and 2,205 transitions.
The unit-cap convention is justified in [S85](UNIT_SWITCH.md#symmetric-cuts-with-endpoint-charges).
A depth-zero U is permitted and costs the corresponding edge.
All switches have long advances. All other same-arm contacts
span at least three steps, and a counted cross-arm contact can
be consecutive only across a cap. Unused sites at stopping
can lengthen the inner cap, which does not increase its cost.

## 2. An extra product of runs

Assume \(m>0\). Let \(N,L\) be the H counts on X,Y respectively.
Group all H sites of X forward and Y backward into units at spacing
two, with a singleton **first** in each odd cluster. Write \(a,b\)
for the unit counts and \(u\) for the number of backbone HH edges.
For the eligible runs of the two parities let \(e_i,f_j\) count
their isolated H's. Write \(p,q\) for the numbers of these runs and
\[
                      Z=\sum_{i,j}\min(e_i,f_j).
\]
Let \(V\) be the best score from [inserts.py](inserts.py), and
\(V_*=\max(2,V)\). The following test requires no knowledge of OPT.
\[
 \boxed{(2V_*+1)(a+b)\ \ge\
             NL+2ab-2u+2pq+2Z.}                                  \tag{1}
\]
When either parity has only doubles we can replace \(2V_*+1\)
by \(2V_*\).

**Base pairs.** Mark each unit at its first site in its own reading.
At every boundary of the circle of representatives take the next
\(b\) representatives, using their X units in order against the Y
units of the complementary arc in reverse. The counts agree.
By [the product bijection](BILATERAL.md#units-cuts-and-weights) every
pair of units occurs once, for total price \(NL+2ab\).

**Gaps.** Assign each isolated Y to the preceding X representative,
and each isolated X to the next Y representative, in forward order.
A nonempty list at an X representative consists of the isolated
sites of one Y run. Indeed between it and the next X representative
there is at most the second X of its own unit, two steps after the
first. Any Y before that second X is adjacent to an X. The same
argument works in reverse. Thus each eligible run occurs once.
Moreover an isolated member has the representative of its own unit
in the same gap, since moving two steps to its mate cannot cross
a site of the other parity. A nonempty gap therefore contains
at least one opposite representative.

**Insertions.** Pair the outgoing lists of each base pair, starting
at their first members in the respective inward orders, stopping at
the shorter length. When there is a following base pair these lists
fit between the base pairs. Isolation guarantees distances at least
three from both flanking units on the relevant arm, including any
second sites. No arc of a base unit can contain an isolated member
of the other parity.

For the last base pair with two nonempty lists, examine the
boundary after the first \(b\) representatives, as in
[S75](BUNDLES.md#every-pair-of-eligible-runs-contributes-once).
Between the last X and the boundary are only Y representatives.
Between the boundary and the first Y beyond it are only X
representatives. Either both intervening segments are nonempty
or both are empty, since a nonempty outgoing list requires the next
representative on its arm to have opposite color.

* If both are nonempty, the boundary is Y to X. Insert the two
  lists as a final block. Their representatives lie respectively
  before and after the boundary. Isolated sites are at most two
  steps from these representatives. They cannot cross each other
  in that distance. In fact swapping their order would require
  the two opposite representatives to be at distance one or three.
  At distance one neither representative is isolated, and moving
  both inwards by two would make each adjacent to the opposite
  representative. At distance three a two-step move inwards
  likewise destroys isolation. Coincidence is impossible by parity.
* If both are empty, this is an X to Y boundary. Move the two lists
  to the **opening** of the cut starting right there. The Y run
  now starts the left arm, the X run starts the right arm read
  backwards. The lists fit before the first base pair by exactly
  the same isolation argument. If either initial representative
  run fills its arc then both do, and these lists alone make the
  matching. Conversely every such opening comes from the unique
  cut ending its first arc there.

These arguments also cover the case of one representative run
per parity by using the indicated cyclic intervals. In particular
no eligible run is truncated at a boundary. Every pair of eligible
runs is used exactly once as a pair of lists. This gives \(2pq+2Z\).

**End costs.** When the inward distance of the last representatives
is at most the sum of their extensions, delete this base pair.
A final reversed block after such an overlap is impossible, as its
members would have to be isolated inside the overlap. The preceding
block, if present, still fits. On an overlap with one double there
are two backbone edges between the units. With two doubles there
are three, at inward distance one or three. Thus the price deleted
is exactly twice their number. Every unit cap remaining uses a
backbone edge of a retained base pair, since inserted sites are
isolated. These edges are all distinct by the base product, so
their total cost including overlaps is at most \(2u\) in half
contacts. Each cut now pays at most \(2V_*+1\), even if its only
match was one inserted pair of nominal price four. This proves (1).
When one parity has only doubles all nominal prices **per block**
and all losses are even, so \(2V_*\) suffices.

The code tries both choices of X. It selects the best certified
cut and uses the S83 scheduler with its required charge. The
total work of forming the cuts and filling the lists is quadratic
in the input length. Scheduling has boundedly many states per
match and drawing takes polynomial time. Earlier exits of
[solve.best](solve.py) already suffice against OPT.

## 3. From the product to three eighths

Use [S103](TARGET_COUNTS.md) through \(m=24\). Take \(m\ge25\),
\(U=2m+1+[M>m]\) and
\[
 t=\lceil3U/8\rceil,\qquad H=2t-1=1.5m+d .
\]
The degree bound gives \(\mathrm{OPT}\le U\). Failure implies
\(2V_*+1\le H\). For residues \(m=0,1,2,3\bmod4\), respectively,
\(d=1,1.5,2,0.5\), except that residue two has \(d=0\) when
counts tie. Name the colors so \(a\ge b\).

**Arbitrary words.** Select alternate X sites from the start of
each spacing-two cluster. There are \(a\) of these, four or more
steps apart. At most \(L-s\) Y sites can be adjacent to them,
each at most once. The remaining X sites supply at most \(2(N-a)\)
adjacencies. Thus
\[
 u\le L-s+2(N-a),\qquad 2pq+2Z\ge4s^2 .
\]
In the lower bound on the right side of (1) minus \(H(a+b)\)
replace \(N,L\) by \(m,m\) and clamp \(a,b\) to at most \(m\).
This drops the bound by at least \((m/2-4)(M-m)\). Indeed when
reducing \(N\) by one we lose \(m-4\), plus \(2b-H+4\) if
also reducing \(a\). For \(L\) we lose \(m-2\), plus \(2a-H\)
if also reducing \(b\). The other unit count is at least \(m/2\).

On the resulting triangle \(m/2\le b\le a\le m\), the part
\[
      m^2+2ab-H(a+b)-2m-4(m-a)
\]
is linear in \(a\). At \(a=m\) the minimum occurs at \(b=m/2\)
and equals \(-m^2/4-(2+1.5d)m\). At \(a=b\) it is at least
\(m^2-6m-(H-2)^2/2\), larger by at least
\(m^2/8-m-2>0\). Consequently failure requires
\[
 4s^2+2s+(m/2-4)(M-m)\le m^2/4+(2+1.5d)m .
\]
For \(s\ge m/4+2\) the first two terms alone are at least
\(m^2/4+4.5m+20\). This suffices for \(d\le1.5\), and when
\(d=2\) one has \(M-m\ge1\), also giving a contradiction.

**Without HH.** Now \(p=q=s\) and every H is isolated. We have
\(Z\ge s^2+m-s\). To see this, subtract one from every run length.
For each residual run length on the smaller side, the sum of its
minima against all opposite residual lengths is at least this
length, since their sum is at least \(m-s\). Clamping as above
without the terms in \(u\) now drops the lower bound by at least
\((m/2-d)(M-m)\). On the triangle the base expression
\(m^2+2ab-H(a+b)\) has minimum \(-m^2/4-1.5dm\) at
\(a=m,b=m/2\). The diagonal is higher by at least
\(m^2/8-d^2/2\), by completing the square. Thus failure requires
\[
 4s^2-2s+2m+(m/2-d)(M-m)\le m^2/4+1.5dm .
\]
Write \(s=m/4+c\). For the least integer \(s\ge m/4\) the
four possible \(c\)'s are \(0,3/4,1/2,1/4\). Substitution gives
strict contradiction for residues one and three, and for two
with tied counts. The remaining margins on the left minus right
are at least zero for residue zero and at least \(-2\) for
residue two. If \(b>m/2\), both these residues have
\(b\ge m/2+1\), improving the corner by at least \(m/2-d>2\),
and the diagonal margin also exceeds two. If \(b=m/2\), this
parity consists entirely of doubles. The even version of (1)
improves the comparison by \(a+b>2\). This finishes the proof.

## Checks

Run in the SquareFold directory with assertions enabled.

~~~sh
python3 check_inserts.py
python3 replay_inserts.py
python3 audit_inserts.py
~~~

[The audit](audit_inserts.py) independently counts the parity
runs, eligibility, isolated site totals and base units, verifies
the product and end losses and checks physical contacts individually.
On all 8,191 words through length 12 and 1,200 seeded longer examples
it checked 119,305 lists, 9,132 literal walks, 19,864 switches and
121,304 scoring edges. It separately identified 2,438 covalent
edges. These tests supplement the proof.

# A singleton pair between two reversals

**S126 theorem.** Let \(m\) be the smaller H count by index parity
and let \(u\) count adjacent HH edges of the linear word. In the
cyclic list of H sites, a run is a maximal stretch of one index
parity. It is eligible if it contains an H with no immediate H
neighbor in the linear word. Write \(R\) for the smaller number
of eligible runs by parity. Put \(\tau=(\sqrt{65}-1)/32\).

On the ordinary four-neighbor square lattice [solve.best](solve.py)
constructs in polynomial time an injective unit-step walk with free
ends scoring at least **three eighths of optimum**, counting only
nonconsecutive adjacent H pairs, whenever
\[
 \boxed{ R\ge\tau m+\tfrac72+\theta,\qquad
       \theta=\begin{cases}0&u=0,\\ u+1&u>0.\end{cases} }             \tag{1}
\]
There is no subtraction from the score. For \(m=0\) the score is
always zero. No assumption is made on spacings or parity imbalance.

The leading coefficient for words without HH drops from
\(18/77=0.233766\ldots\) in [S117](RESET_GAP.md) to
\(0.220695\ldots\). At \(m=350\) the threshold drops from 84 to 81.
With one HH edge the thresholds are 86 and 83. Keep S117 when its
bound is smaller. The same radical occurred in [S112](THREE_GAP.md)
with a condition on HPPH, which is absent here.

The key distinction is whether each eligible run has a second isolated
site. When many do, the old insertions already earn extra contacts.
When few do, many singletons can be used between two successive
reversals. The same singletons limit how often a possible pair of
marked matches has to be discarded.

## 1. A price for adjacent reversals

Use the lists in [S105](INSERTS.md). Pad to even length by four or
five P's. Read one parity X forward and the other Y backward. Within
each parity group sites at distance two into doubles, leaving a
singleton first in each odd cluster in its reading. In half contacts
a base match of units \(s,t\) has price \(2+|s||t|\). A reversed
match has single sites of the opposite parities on the two arms.
Charge four for the first reversed match of a block and two for each
repetition. Retain the one-unit discount when the whole list consists
of just one reversed match.

Add **one half contact** for every consecutive triple
\[
      \text{reversed},\quad \text{base singleton pair},\quad
      \text{reversed}
\]
whose first match is **not the opening match of the list**.
Here both base units are singletons. Two such triples can share
a reversed match.

Use also the following two-match marks, each worth one half contact.
A mark uses two consecutive base matches, with a preceding base
match and two singleton X units. An entry on Y qualifies when an
interior H occurs at an odd advance at least three from the old
endpoint and at least three steps before the next Y unit.

* **T.** Both Y units are doubles. The first Y entry qualifies.
  If a match follows the mark, it must be base with X entry at
  least four.
* **U.** The Y units are a double then a singleton. Both Y entries
  qualify. A Y singleton must have been seen earlier in the current
  base block since the last T mark, if any.

Maximize the number of disjoint marks. Retain a bit for the earlier
singleton, cleared by a T mark or reversal and set at the end of U.
A triple's central match cannot be in a mark. The [implementation](junction_bonus.py)
uses a two-state scan with skips of one or two matches. It can, in
particular, use T alone or U alone. The solver retains the separate
S117 candidate as well.

### Drawing lemma

For resulting price \(w\) each cut realizes \(\lfloor w/2\rfloor-c\)
contacts where \(c\) counts unit-length end arcs. Here are details of
the finite induction, including how the marks interact.

Use the alternatives of [S83](SWING.md) and [S105](INSERTS.md).
An alternative stores a horizontal edge with free exterior rays
recorded by a mask or one of the two vertical interfaces, up to two
unconsumed advances on each arm, and a lower bound on twice the
contacts earned minus price so far. Enter base units independently
as \((4),(4,2),(2,2)\), with the last option omitted on opening or
orientation change. A 2 is exact and a 4 is an even lower bound.
Repeat a reversed match with entries 2 or 4 independently. At a
switch discard alternatives still waiting to start the previous
block and replace each first advance by \(3+2i\) for \(i\) pending
sites on that arm. This is an odd lower bound. Use all the ordinary
S83 moves. Charge the triple bonus at its last match.

* For T with offset three, feed \((4),(6,2)\) for five using the
  [S112](THREE_GAP.md) marked third step. Then feed
  \((4),(g,2)\) for four, \(g=2\) or \(4\).
* For T with offset at least five, feed the two ordinary matches for
  four then five, also allowing the five-contact joint drawing in
  [S115](JOINT_GAP.md) for \(g=2\) or [S116](WIDE_GAP.md) for
  \(g\ge4\). This direct drawing consumes both matches and all
  pending advances when their sums are even on each arm and the
  interface is horizontal or vertical with X below Y. Pending even
  advances can only increase the available first advances and offset.
  It leaves X below Y or, from horizontal input, can leave a horizontal
  edge with neither ray promised.
* For U feed \((4),(8,2)\) then \((4),(8)\) for eight in total.
  Here 8 is a tag for an arbitrary qualifying entry of length at
  least six. Use [S117](RESET_GAP.md)'s marked moves, including
  its horizontal starts at X advance four. In both tagged cases
  use a special move only when the tag is at the head of the Y
  queue. Lengthening its far end preserves the given interior site.

The six modes beyond the root are ordinary base with the bit unset
or set, a reversed opening, a later reversed match, a singleton
pair immediately following a later reversed match, and the end of T.
The singleton pair sets the bit. The end of T permits stopping or a
new base entry with X advance at least four. In every mode check all
legal next feeds and closing balances. Each feed keeps a set of
alternative drawings. A stronger set can replace a weaker one when
it has, for each alternative, the same pending advances and interface
with at least its free rays and balance. Thus closure under these
transitions for a finite family proves the bound for every list by
induction.

| Calculation | States including root | Transitions |
|---|---:|---:|
| [Forward](check_junction_bonus.py) | 637 | 7,709 |
| [Independent replay](replay_junction_bonus.py), final family | 284 | 3,738 |

The forward check keeps balances from −16, clipping above to 2 or
3 according to parity. It deducts four then four for U. The replay
uses physical left and right arms, its own ordinary transitions,
explicit ray weakenings, balances from −12 clipped at 1, and five
then three for U. It checks closure again on the final family.
Clipping and discarding alternatives only weaken promises. Only
the balance after a complete mark matters. Every stopping state
has an alternative of balance at least −1 except a lone reversed
opening at −2 before its discount. Integrality now gives the claimed
floor, with the same two cap costs as S105. The [scheduler](swing.py)
includes these routes. The list construction and price scans require
quadratic total time over all cuts, and the drawing takes polynomial
time. Both readings and parity choices are tried unless the solver
has already met the three-eighths target against an upper bound.

## 2. Counting the bonuses

Write \(N,L\) for the site counts on X,Y, and \(a,b\) for their
numbers of units. Take X so \(a\ge b\), and put
\[
 x=N-a,\qquad y=L-b,\qquad k=2b-L,\qquad h=a+b,\qquad j=2+[u>0].
\]
Thus \(x,y\) count doubles and \(k\) counts Y singletons.
Let \(p,q\) be the eligible run counts on X,Y, and \(d,e\) the
numbers of these runs with at least two isolated sites. An isolated
site has no immediate H neighbor. Write \(Z\) for the sum of the
pairwise minima of isolated-site counts over eligible X and Y runs.
Then \(Z\ge pq+de\).

Use each unit's first site as its representative. From each of the
\(h\) boundaries on the representative circle take the next \(b\)
representatives and match their X units forward to the complementary
Y units backward. Before end deletions, each ordered pair of units
occurs once by the [product bijection](BILATERAL.md). Each unit
has an outgoing list of the isolated sites of the opposite color
up to the next unit in its reading. Exactly \(q\) X lists and \(p\)
Y lists are nonempty. Pairing the two outgoing lists inserts the
reversed matches. By [S105, Section 2](INSERTS.md), the total price
before bonuses is at least
\[
                    NL+2ab-2u+2pq+2Z
\]
after cap charges and overlap deletions, retaining nominal price
four on a lone reversed opening. That exceptional price is covered
by using \(V_*=\max(2,V)\), where \(V\) is the best certified
integer score over the cuts. Every cut's adjusted price with bonuses
is at most \(2V_*+1\).

**Flanked singletons.** Count by \(f,g\) the X,Y runs consisting
of one isolated site with both neighboring runs eligible. Each
such site is a singleton unit. Its preceding and outgoing lists
are nonempty, since the isolated members of the adjacent runs have
representatives in those gaps. In particular the singleton is also
a run by itself on the representative circle.

Every pair of these X,Y units earns a triple bonus when internal
among the base matches. Both insertions are present, and the earlier
one occurs after a base match. If the terminal base match is deleted
for overlap, the insertion preceding it remains, as in S105.
At most \(4\min(f,g)\le4R\) pairs need to be excluded. To see this,
fix the X singleton. When both members are terminal they are the
last X before and the first Y after the boundary ending the arc of
\(b\) representatives. The boundary must be a color change. An
X to X or Y to Y boundary would contradict singleton status of the
respective representative. The boundary is therefore just after the
fixed X or after the Y run immediately following it. Each boundary
fixes one cut. Reversing the argument for the opening loses at most
two more per X. Counting by Y gives the other bound. We may thus
use \(fg-4R\) extra half contacts in total.

**Empty lists.** Let \(E\) count nonempty X lists immediately
followed by an empty one. Then \(E\le q-f\), since every flanked
X singleton gives a different nonempty-to-nonempty transition.
The number of starts of three successive X lists with at least one
nonempty is at most \(q+2E\). Indeed the set of nonempty lists
on the circle expands backwards by at most \(E\) positions per
step, also when it is empty or full. For two lists use \(q+E\).

**Marked pairs.** Write \(t',t''\) for the two successors of a Y
unit \(t\) in its inward reading. Among the \(p\) units \(t\)
with nonempty outgoing list, let \(T\) count those followed by two
doubles, and \(U\) those followed by a double with nonempty list
then a singleton. As in [S117](RESET_GAP.md),
\[
                 T+U\ge p-k.
\]
Assign each source outside T to the first singleton among its two
successors. Each singleton accepts at most two assignments, and
a double assignment requires a source counted by U.

Define
\[
 A=(N-4x-q-2E)_+,\qquad B=(N-3x-q-E)_+,\qquad v_+=\max(0,v).
\]
For a T source paired with X unit \(s\), require \(s',s'',s'''\)
singletons and the X lists at \(s,s',s''\) empty. At least \(A\)
choices remain, by excluding at most \(3x+q+2E\) of \(a\).
The isolated site in the outgoing Y list gives a qualifying entry.
The two following base matches are uninterrupted and a further
match, if present, has the required X advance. For U require
\(s',s''\) singletons and the X lists at \(s,s'\) empty, leaving
at least \(B\) choices. Here both qualifying entries are supplied.
In either count discard up to the last two sources per cut and
one more for a possible deleted terminal match, a loss of at most
\(jh\). For T a left-to-right greedy scan retains at least half
the starts, as a chosen pair excludes at most the next start.

For U alone, still exclude a missing earlier Y singleton. At most
one miss occurs per uninterrupted base block since a missed pair
itself ends in a Y singleton. The first base blocks cost at most
\(h\). For each subsequent block let \(s_0,t_0\) be the base pair
just before its preceding reversed insertion. Both lists there
are nonempty. At a miss, all Y units from the start of that block
through \(t,t'\) are doubles. Choose the **last** nonempty X list
from \(s_0\) through \(s\). Its successor is empty because the list
at \(s\) is empty. Its paired Y unit has a double successor. There
are at most \(Ey\) such product pairs. Distinct missed blocks use
disjoint intervals from the preceding insertion source through the
miss, and pairs on distinct cuts are distinct. This pays for every
later miss. Surviving U pairs cannot overlap, by their ordered Y
sizes. This argument replaces the \(Tq\) loss in S117 by \(Ey\).

Combining the counts gives the test
\[
\begin{aligned}
 (2V_*+1)h\ \ge\ &NL+2ab-2u+2pq+2Z+(fg-4R)_+\\
       &+\max\{0,(TA-jh)/2,\ UB-Ey-(j+1)h\}.                      \tag{2}
\end{aligned}
\]
Only separate choices of T and U are needed for this inequality.

## 3. The threshold

Assume (1). Use [S105](INSERTS.md) if \(R\ge m/4+2[u>0]\).
Otherwise put
\[
 r=\tau m+7/2,\qquad \rho=r/m,\qquad
 r+\theta\le R<m/4+2[u>0].
\]
Since \(\theta\ge2[u>0]\), we have \(m\ge120\) and
\(0.22<\tau<\rho<1/4\). Suppose the guarantee fails. The upper
bound \(2m+2\) on OPT follows by counting non-backbone neighbors
of the less common parity. Since the solver has no successful
early exit in this case,
\[
 2V_*+1\le 2\lceil3(2m+2)/8\rceil-1\le1.5m+2
\]
by the four residues of \(m\). Write \(D=NL+2ab-1.5mh\).
Dropping the extra bonuses in (2) gives
\[
                     D+4pq+2de\le2h+2u.                            \tag{3}
\]
Give weights \(2/3,1/3\) to the T and U alternatives in (2).
By \(B\ge A\) and \(T+U\ge(p-k)_+\), failure also implies
\[
 D+4pq+2de+fg+\frac{(p-k)_+ A-Ey}{3}
       \le \left(2+\frac{2j+1}{3}\right)h+4R+2u.                   \tag{4}
\]

### Reducing to balanced counts

Write \(n=N-m,\ l=L-m,\ \lambda=(a-m)_+\), and put
\[
 m-X=a-\lambda,\quad K=2b-m,\quad z=X/m,\quad \ell=K/m .
\]
Since one site count is \(m\) and \(a\ge b\), we have
\(m/2\le b\le a-\lambda\le m\). Thus \(K\ge k,\ 0\le z\le1/2\)
and \(0\le\ell\le1-2z\). Expanding and using \(0\le\lambda\le n\)
and \(2b-1.5m\ge-m/2\) gives
\[
\begin{aligned}
 D&\ge m^2[-1/4+z/2+\ell(1/4-z)]+mn/2+ml,\\
 h&\le m(3/2-z+\ell/2)+n .
\end{aligned}                                                       \tag{5}
\]
Each parity has at most \(u\) nonisolated sites since every HH
edge has one endpoint of each parity. Of the eligible Y runs,
those with one isolated site either have a nonisolated site
or are singleton units. Hence \(e\ge q-u-k\ge r-K\).

We will use \(4\tau^2+\tau/4=1/4\), so
\[
 m^2(4\rho^2+\rho/4-1/4)
 \ge (8\tau+1/4)(7/2)m>7.05m .                                    \tag{6}
\]
If \(z\ge1/4\), the expression \(z/2+\ell(1/4-z)\) is at least
\(1/8\) by substituting \(\ell=1-2z\). If \(z\le1/4\) and
\(\ell\ge\rho\), it is at least \(\rho/4\) by substituting
\(\ell=\rho\). When both \(z\le1/4,\ \ell\le\rho\) and \(d\ge m/8\),
add \(2de/m^2\ge(\rho-\ell)/4\) to reach \(\rho/4\) again.
In each case (5), (6) and \(4pq\ge4r^2+8r\theta\) contradict
(3), since \(h\le2m+n\) and \(8r\theta\ge2u\).

### The remaining region

Take \(z\le1/4,\ \ell\le\rho,\ d\le m/8\) and put \(e_0=\min(e,r)\).
There are equally many physical runs of each parity, say \(t\).
At least \(t-d-u\) X runs consist of one isolated site. At most
\(2(t-q)\) of these have an ineligible Y neighbor. Since \(t\le q+u\),
\[
 f\ge q-d-2u\ge r-d-u,\qquad g\ge p-e-2u\ge r-e-u .
\]
Using nonnegativity when the bounds are negative gives
\[
 fg\ge(r-d)(r-e_0)-2ru,\qquad E\le q-r+d+u.
\]
Indeed clipping two nonnegative factors, each at most \(r\), after
subtracting \(u\) loses at most \(2ru\). Also \(x=X+n-\lambda\),
so
\[
\begin{aligned}
 A&\ge m-4X-r-2d-3n-3(q-r)-2u,\\
 (p-k)_+&\ge r-K,\qquad
 Ey\le (q-r+d+u)m/2+ml .
\end{aligned}
\]
For the last estimate use \(y\le m/2+l\) and, when \(l>0\),
\(N=m\), so \(E\le a\le m\).

Write \(v=d/m,\ w=e_0/m\). Substituting into the left side of (4),
using \(4pq\ge4r^2+4r(p-r)+4r(q-r)\), bounds it below by
\[
\begin{aligned}
 &m^2[4\rho^2-1/4+G]+(m/2-r)n+2ml/3\\
 &\qquad{}+m[(7\rho-1/6)\theta-(8\rho/3+1/6)u],\\
 G={}&z(1/2-\ell)+\ell/4+2vw+(\rho-v)(\rho-w)\\
 &\qquad{}+\big[(\rho-\ell)(1-4z-\rho-2v)-v/2\big]/3 .
\end{aligned}                                                       \tag{7}
\]
For clarity, the loss in the product \((p-k)_+ A/3\) from the
three correction terms in \(A\) is at most
\(rn+r(q-r)+2ru/3\), as \(0\le r-K\le r\). This leaves
coefficients \(4r,3r-m/6\) on \(p-r,q-r\), both positive.

**Claim.** \(G\ge\rho/4\). Its coefficient of \(z\) is
\(1/2-4\rho/3+\ell/3>0\), so set \(z=0\). It is affine in \(v\)
for each fixed \(w\), so check \(0,1/8\).

* At zero use \(w\le\rho\) and \((1-\rho)/3\ge1/4\).
* At \(1/8\) the coefficient of \(w\) is \(3/8-\rho>0\).
  Set \(w=\rho-\ell\), its allowed minimum. The result is affine
  in \(\ell\). At \(0\) the excess above \(\rho/4\) is
  \([\rho(3/4-\rho)-1/16]/3\). At \(\rho\) the excess is
  \(\rho(\rho-1/8)-1/48\). Both are positive for
  \(0.22\le\rho\le1/4\), by evaluating at the lower endpoint
  and monotonicity.

Now \(h\le13m/8+n\) and \((m/2-r)n\) covers the coefficient
of \(n\) on the right in (4). Without HH its remaining right side
is at most \((11\cdot13/24+1)m<7.05m\), contradicting (6) and
(7). With HH it is at most \((13\cdot13/24+1)m+8+2u\).
The last line of corrections in (7), with \(\theta=u+1\),
is at least \(1.37m+0.53mu\), more than enough in addition to
\(7.05m\) since \(m\ge120\). This proves (1).

## 4. Reproduction

Run from SquareFold with Python assertions enabled.

```sh
python3 check_junction_bonus.py
python3 replay_junction_bonus.py
python3 audit_junction_bonus.py
```

The [audit](audit_junction_bonus.py) independently groups runs, scans
odd offsets, optimizes the marks recursively and recounts the score
of physical walks from index pairs. It checks all words through length
11 with both parities present, plus seeded and structured tests. It
checked 41,191 nonempty cuts on 4,037 words, finding 34,503 junctions
and 17,574 marked pairs. It traced 438 walks including eight using both
kinds of bonus in the price. Another eight long inputs at the exact
rounded boundary of (1), with \(m=350,352\), zero to two HH edges and
no HPPH, scored 430 to 433. These examples test the implementation.
The general guarantee uses the drawing induction and inequalities
above. No formal verification or external review is claimed.

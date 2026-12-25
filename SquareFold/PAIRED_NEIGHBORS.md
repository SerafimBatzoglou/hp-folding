# Three eighths when all but one H have a neighbor two indices away

**S123 theorem.** Consider the ordinary four-neighbor square lattice
and a finite linear HP word. Score one for adjacent H's at
nonconsecutive indices. Suppose there is no HH and, with at most
one exception, **each H has an H two indices before or after it**.
There is a deterministic polynomial-time construction of an injective
unit-step walk of the whole word, with free ends, scoring at least
\(3\,\mathrm{OPT}/8\).

Cluster sizes on **both** parities can thus be arbitrary integers
from two upward, with one singleton allowed in the entire word.
For example, alternate parity runs, each containing clusters of
sizes 3, 2, 5, 3, with spacing four between clusters and three
between runs. The numbers of runs and odd clusters can grow
without bound. Neither choice of centers in S119–S122 works on
this full list. The new proof uses unweighted matching of individual
sites and an analytic drawing lemma. It does not require a computer
induction. The unrestricted three-eighths question stays open.

## 1. A more general bound

Select any set of H indices containing no consecutive indices. The
unselected residues, including H's, stay in the word. Let \(x,y\)
be the selected counts of the two index parities. A cluster is a
maximal sequence of selected sites spaced two indices apart.
For parity \(p\), let \(I_p\) count clusters of size one and
\(D_p\) count gaps of two, so that a cluster of size \(t\)
contributes \(t-1\) to \(D_p\). Put
\[
 I=I_0+I_1,\qquad
 L=\min\big\{(I-1)_+,\quad
              \min(I_0,D_1)+\min(I_1,D_0)\big\}.
\]
Write \(F\) for the largest nested matching of opposite parities
on the selected circle, as defined below. Then
[paired_neighbors.fold](paired_neighbors.py) earns at least
\[
                  \left\lfloor\frac{3F-L}{2}\right\rfloor.       \tag{1}
\]
The first exception is free because we draw the same matching
from **both ends**. Each additional singleton costs at most one
half contact before rounding. Only a singleton opposite a short
gap can cost anything.

For the smaller selected count \(z=\min(x,y)\ge2\),
[S63](SHARPEN.md) gives
\[
                 F>z-\frac{z(z-1)}{2\max(x,y)}\ge(z+1)/2.
\]
Thus with \(I\le1\), (1) implies
\(\lfloor3F/2\rfloor\ge\lceil3(z+1)/4\rceil\).
In fact the same conclusion holds at these thresholds.

| \(z\bmod4\) | Minimum \(F\) for \(z=4k+r\) | Sufficient \(I\) |
|---|---:|---:|
| 0 | \(2k+1\) | at most 2 |
| 1 | \(2k+2\) | at most 3 |
| 2 | \(2k+2\) | at most 1 |
| 3 | \(2k+3\) | at most 4 |

If the smaller original parity count is \(m\), every contact
uses one site of each parity, with two available neighbors at
an internal H and three at an H end. Thus \(\mathrm{OPT}\le2m+2\).
Take the whole H list for the headline theorem. At \(m=0\)
there is no contact. For \(m=1\) use [S110](PREFIX_SHARDS.md)
in the combined solver. More generally reaching \(z=m\)
with any qualifying selection suffices, even with HH in the word.

## 2. Move each site to its earliest available position

Append four P's if the length is even, five if odd, and close the
chain into a circle. Parity is unchanged. A nested matching has
distinct sites in cyclic order
\[
                a_1,\ldots,a_F,b_F,\ldots,b_1
\]
with gaps allowed, each \(a_i,b_i\) of opposite parity. On every
circular interval take the better of skipping its first or last
site and, when their parities differ, pairing the ends and adding
one to the interior optimum. Maximizing over cuts gives \(F\).
This is the unweighted case of [cluster_pairs.maximum](cluster_pairs.py).

Cut just before \(a_1\). Replace the sites on the forward arm by
the earliest subsequence with the prescribed parity sequence.
Do the same independently backwards for \(b_1,\ldots,b_F\).
On either arm the new \(i\)-th site is reached no later than the
original \(i\)-th site, by induction. Hence the arms remain disjoint
and nested. Within any stretch where the forward parity stays
constant, **each arm now uses consecutive selected sites of its
parity**, even when it passes over sites of the other parity.
In particular two successive long even advances of one arm meet at
a true singleton cluster. Any selected site two steps from the middle
one would have been on one of the two intervening arcs. Padding
creates no short gap.

## 3. Four moves between horizontal contacts

A rung has the two H's at local positions \((0,0),(1,0)\), with
all higher rows empty. Each of the two outward rays on the rung's
row has a bit indicating that it is clear. Start on the first rung,
earning one contact, with both rays clear. For an outside arc of
length \(2h+1\), connect the endpoints below with vertical legs
of length \(h\) and one horizontal edge. The corresponding final
cap goes above the last rung. Both arc lengths are odd and at least
three. Every advance between rungs is measured in backbone steps.

Let \(d,e\) be the next left and right advances. Both are even
and at least two in an ordinary transition, or both are odd and
at least three in a change of parity. A short ordinary advance is
two, a long one is at least four. A mixed transition has one of each.

Use these moves from [strip.py](strip.py) and [carry.py](carry.py).
Interpolate axis-aligned segments by unit steps and omit zero lengths.
A reflection exchanges arms and reflects in \(x=1/2\).

* **Ordinary slide from two clear rays.** For the right slide put
  \(u=(d-2)/2,\ v=(e-2)/2\). Use
  \[
  \begin{aligned}
  &(0,0),(-u,0),(-u,1),(1,1),\\
  &(1,0),(2+v,0),(2+v,1),(2,1).
  \end{aligned}
  \]
  Earn two contacts, the new rung and the new left H against the
  old right H. Retain the right ray exactly when \(e=2\).
  The left slide is the reflection. If exactly one advance is short,
  retain that side's ray. If both are short and the following
  transition is mixed, retain the ray on its **long** side.
  Otherwise either choice for two short advances suffices.
* **Square at a change from two clear rays.** Put
  \(u=(d-1)/2,\ v=(e-1)/2\). Take
  \[
  \begin{aligned}
  &(0,0),(-u,0),(-u,1),(0,1),\\
  &(1,0),(1+v,0),(1+v,1),(1,1).
  \end{aligned}
  \]
  Earn the new rung and both vertical contacts, three in total.
  Neither ray is promised.
* **Ordinary link when a ray is unavailable.** Earn just the new
  rung. If both advances are long, use height four, with the left
  path through
  \[
    (0,0),(0,1),(-u,1),(-u,2),(0,2),(0,4),\quad u=(d-4)/2.
  \]
  Reflect with \(e\) on the right. Both rays are now clear.
  Otherwise use height two. A short side rises straight up.
  For a long left side put \(u=(d-2)/2\). If its old ray is clear
  take \((0,0),(-u,0),(-u,1),(0,1),(0,2)\).
  Otherwise take \((0,0),(0,1),(-u,1),(-u,2),(0,2)\).
  Reflect on the right. A ray is now clear if it was clear or
  its advance was short.
* **Change when a ray is unavailable.** Use the height-four link
  formula with final height three and \(u=(d-3)/2\), reflecting
  for the other arm. Earn one and leave both rays clear.

Each path has its stated length. On every row the two arm intervals
are strictly ordered. An old row is used beyond its endpoints only
on clear rays. The new row has exactly the asserted clearances, so
induction gives self-avoidance. All the counted edges are distinct
and touch at least one new H at the step of credit. No selected
H's are consecutive on the padded chain. Deleting the added P's
opens the walk and preserves these contacts.

## 4. Count losses in a fixed reading

There are \(T=F-1\) transitions if \(F>0\). A **conflict** between
transitions \(j-1,j\) means that both are ordinary, \(j\) is mixed,
and its long arm was also long at \(j-1\). Write \(c\) for their
number. Each conflict identifies a different singleton site by
Section 2 and a different short gap on the other arm. Therefore
\[
            c\le\min(I_0,D_1)+\min(I_1,D_0).                     \tag{2}
\]

Partition transitions into successive groups, starting a new group
whenever both rays are clear before a move. A group begins with a
slide or square and continues with \(k\ge0\) moves worth one each.
Measure its deficit as three times its length minus twice its gain.

* A slide group has deficit \(k-1\). If \(k\ge2\), its first
  \(k-1\) moves after the slide all fail to restore both rays.
  They must be mixed links, since a change, two long advances or
  two short advances would restore both. In the first such link
  the long ray was blocked by the slide, so its arm was long at
  the slide. Indeed a slide with two short advances retains the
  needed ray by the look-ahead rule. After a mixed link that fails
  to restore both rays only the short side is clear. All further
  nonfinal links thus have their long side on the same arm. This
  supplies a conflict at each of those \(k-1\) moves.
* A square group has deficit \(k-3\). Its first \(k-1\) subsequent
  moves, if present, are again mixed links with the same long side.
  This supplies at least \(\max(0,k-2)\) conflicts. This number
  **strictly exceeds** the deficit.

Counting the initial contact, the score \(V\) therefore satisfies
\[
                         2V\ge 3F-1-c.                            \tag{3}
\]
For equality, every group starts with a slide and has at least one
further move. The conflicts are exactly the **interior** moves of
these groups, where a conflict is indexed by its second transition.
In particular, if any conflict occurs, its first index must be even
and the number of transitions **after the last conflict** must be
odd. Before the first group with interior moves all groups have
length two. In that group the first conflict is the second move.
After the final conflict one move remains in its group and all
later groups have length two.

## 5. Reversal saves the first loss

Let \(C\) count joins between consecutive transitions that are
conflicts in **at least one** reading. Equivalently both transitions
are ordinary, one arm has two long advances and the other has
at least one short advance. Each such join uses a distinct
singleton site, so \(C\le I\). Count a join only once.

Reverse the nested list and exchange its two arms. This starts at
the other cap, retains exactly the same sites and reads the same
advances in reverse order with the arms exchanged. In either reading
\(c\le C\). For \(C>0\), both readings cannot be tight in (3) with
\(c=C\). If they were, let \(j\) be the last conflict index in the
first reading. The same join is the first conflict in the other
reading, at index \(T-j+2\). But \(T-j\) is odd and this first
index must be even. This contradiction saves at least one
half contact. Thus the better reading gives
\[
              2V\ge 3F-1-(C-1)_+\ge 3F-1-(I-1)_+ .
\]
Combining with (2) and (3) and using integrality proves (1).
For \(F=0\) the straight walk suffices.

For a small check, take three transitions with advances
\((4,2),(4,2),(4,4)\). The first reading earns five contacts
including the opening. Reversing starts with two long advances
and still incurs a conflict later, so both readings can fail to
reach six when there are two potential joins. In contrast
\((4,2),(4,2),(2,2)\) has just one potential join. The first
reading earns five and the reverse earns six.

## 6. Selection and validation

Let \(f(x,y)\) be the integer [S63 bound](sharpen.py) for \(F\).
[The selector](paired_neighbors.py) maximizes
\(3f(x,y)-(I-1)_+\) over all nonconsecutive selections, including
on words with HH. For every prefix and pair of counts, minimize the
number of pieces of size one. Either skip the last letter or take
a piece of one, two or three H sites spaced two apart ending there,
after a prefix ending at least two sites before the piece starts.
This enumerates only nonconsecutive selections. Every cluster of
size at least two splits into twos and threes. Every singleton
cluster requires its own piece. Thus the minimum is exactly the
least possible \(I\) at these counts. There are \(O(n^3)\) table
entries and a bounded number of choices per entry. Matching is
quadratic and the final two drawings are linear. For words without
HH we also try the entire selection directly for (1).
[solve.best](solve.py) includes the new candidate whenever still
short of the target. Its early stopping tests can stop at three
eighths. Use the standalone construction for the full lower bound
(1) on a particular selection.

Run from SquareFold with Python assertions enabled.

~~~sh
python3 check_paired_neighbors.py
python3 audit_paired_neighbors.py
~~~

The first check has no solver imports. It encodes both rays as sets,
one look-ahead letter, and the first conflict and final distance
parities for the union of possible joins. A shortest-path potential
proves nonnegative slack against \(C\) and checks both equality
parities in all 50 tight states containing a potential join.
This verified 500 reachable states and 2,500 edges.

The second check counts physical contacts by all nonconsecutive
index pairs and checks distinct vertices and unit steps. It tests
all five-letter transition lists through length five and 250 longer
lists, including nonminimal lengths. The forward reading alone
missed the two-reading guarantee on 301 of these 4,156 lists.
It also checked 4,095 subset optima by exhaustive search through
word length eleven and 41,317 nested lists, including every nested
sublist at every cut of binary circles through length eight and
300 longer samples. Greedy embedding moved sites on 30,440 lists.
All 54,024 walks passed. These audits are reproducible tests.
The mathematical proof is in Sections 1–5. Independent external
review and formal verification remain pending.

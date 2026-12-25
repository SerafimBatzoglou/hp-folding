# A uniform 35/104 guarantee for folding square-lattice HP strings

**S106 theorem.** On every finite linear HP string, the deterministic
polynomial algorithm [solve.best](solve.py) constructs an injective
unit-step walk on the four-neighbor square lattice, with both ends
free, scoring
\[
                      V\ \ge\ \frac{35}{104}\,\mathrm{OPT}.
\]
Only adjacent H pairs at nonconsecutive indices score. There is no
additive loss. The fraction is \(1/3+1/312\). The proof is
computer-assisted. Three eighths remains open in general.

Write \(m\le M\) for the H counts on the two index parities. The
starting point is [S103](TARGET_COUNTS.md), which uses the absolute
score bound of [S101](PREFIX.md) and the tied-count construction
of [S102](OPEN_CYCLE.md). An exception would have both ends H
on the smaller parity and \(\mathrm{OPT}=2m+2\). It suffices to
exclude the five rows here, gaining **one more contact** than
the one-third guarantee in each.

| \(m\) | \(M\) | Required score | Assumed upper bound \(t\) on the algorithm |
|---:|---:|---:|---:|
| 29 | 30 | 21 | 20 |
| 29 | 31 | 21 | 20 |
| 32 | 33 | 23 | 22 |
| 35 | 36 | 25 | 24 |
| 38 | 39 | 27 | 26 |

We use **all** H sites in the new comparisons, including all 31 in
the second row. The solver keeps earlier candidates, including
[S105](INSERTS.md). In the five rows if still needed it also runs
[the combined construction](marked_inserts.py) and the S94 candidates
[with the full counts](matched_edges.py), requesting \(t+1\).
An earlier exit with three eighths of an upper bound or an exact
score suffices. So does reaching 35/104 of the degree bound.
For the contradiction suppose the target fails and all the scores
used below are at most \(t\).

## 1. Two products on the same cuts

Call the parities X and Y, with \(N,L\) sites, respectively. Pad to
an even circle by four or five P's. Form units at spacing two as in
[S94](INNER_TURN.md), putting a singleton first in each odd cluster
in its own reading. Write \(a,b\) for the numbers of units, \(x=N-a\),
\(y=L-b\) for the numbers of doubles and \(k=2b-L\) for Y singletons.
Choose the names so \(a\ge b\). Use both readings, X forward and
Y backward, then the reverse. Equivalently exchange the two names
and arms in the algorithm. All six counts are unchanged.

Let \(u\) count backbone HH edges. Write \(G\) for the total S94
extra credit in **one** reading. These credits consist of the S91
bonuses on ordinary nonopening pairs, the S92 credit on ordinary
openings, and the net S94 credits on overlaps. All weights and
credits are in half contacts. Put
\[
 J=NL+2ab-(2t+1)(a+b),\qquad K=2u-J,\qquad
 \delta=(a+b-(N-2x)k)_+ .
\]
By S94 and [S99](SHORT_RUNS.md), \(G\le K\) in each reading,
\(\max(G_+,G_-)\ge2u-10\) and \(J\le10\).

Use the circular H list and its parity runs of S105. Call an H
isolated when it has no immediate H neighbor in the linear word.
Write \(E,F\) for the numbers of isolated X and Y sites, \(P,Q\)
for the numbers of runs containing these sites. With isolated
counts \(e_i,f_j\) in those runs put
\[
 Z=\sum_{i,j}\min(e_i,f_j).
\]
For \(P,Q>0\) subtract one from each run length. Summing minima
of two residual lists gives at least the smaller total, by summing
first against the larger side. Thus
\[
                  Z\ge PQ+\min(E-P,F-Q).                        \tag{1}
\]
If either count is zero, \(Z=0\) and (1) still holds.

The first necessary inequality is
\[
                         2Z+2PQ+\delta\le K.                    \tag{2}
\]
Indeed use the product of [S105 Section 2](INSERTS.md#2-an-extra-product-of-runs).
Each inserted block has even nominal charge. Overlaps delete even
charges, and cap deductions are even. An odd cut requires at least
one singleton against a singleton. There are only \((N-2x)k\)
such pairs in the entire product. A cut consisting just of one
reversed pair has nominal charge four, safely below \(2t\).
Consequently the allowance of \(a+b\) for flooring can be reduced
by \(\delta\).

### Retaining the consecutive-H credits

For a given reading let \(R,S\) be upper bounds on the counts of
marked units of X,Y, respectively, whose incoming gaps can contain
an isolated site. The second necessary inequality is
\[
                  G+2Z-\min(Q,R)\min(P,S)\ \le\ K.             \tag{3}
\]
This is the main new comparison. Here and throughout a mark on
a site means that one step **before** it in its own reading
lies an H of the other parity.

Take the S105 cuts including both sorts of end insertions. Give a
block of \(h\ge1\) reversed matches **\(2h+1\)** half contacts,
three for its first and two thereafter. Give each ordinary base
pair its S94 price, with the following rules.

* After a reversed block use only the basic price \(2+|g||t'|\)
  on the returning pair of units \(g,t'\). Returning advances
  are odd and at least three. On all subsequent base pairs retain
  the S91 bonuses.
* If the list opens with an ordinary base pair, retain the S92
  outside credit when applicable. If it opens with a reversed
  block the original opening pair may lose this credit.
* For an overlapping last base pair keep only the two first sites.
  After a base pair use the S94 terminal charge. After a reversed
  block pay three and deduct the cap as usual. This loses at most
  one half contact from the S94 net credit, since the latter was
  two at distance one and at most four at distance three. A sole
  overlapping pair without insertions contributes at most four
  to the comparison, less than \(2t\).

The drawing certificate is below. The S85 deductions for the
original overlaps and caps still suffice, since every inserted
site is isolated and the overlap prices are accounted for net
as in S94. The loss of an old bonus is at most one per inserted
block **plus** at most one more if both following units are
marked. This uses the S91 bonus table and the two required
marks for S92. A final block with no following pair loses nothing.

The following X and Y units, when present, are the successors
of the two occupied gaps in their respective readings. This also
holds for an opening insertion moved to the cut at an X to Y
boundary. Each gap has just one successor on its arm, and each
unit has one preceding gap. By S105 every ordered pair of occupied
gaps occurs once. Therefore at most \(\min(Q,R)\min(P,S)\) blocks
can lose the second credit. This proves (3) by summing the new
charges, paying at most one half contact per cut for flooring.

### Drawing certificate

Use the S83 interfaces and the two pending advances per arm of
[S105](INSERTS.md#1-a-rule-for-repeated-changes-of-orientation).
At an ordinary opening or on returning to base use the unmarked
opening alphabet of [S91](MATCHED_EDGES.md#1-the-symmetric-estimate),
substituting the odd advances for the switch. For consecutive
base matches use the full S91 alphabet, including the incoming
and internal marks. Reversed matches use the singleton feeds of
S105 at the revised price. On switching, discard a record whose
preceding block has not started physically, then use three plus
twice the number of skipped pending sites on each side. No mark
is requested in an advance reset this way.

Close under [the S91 moves](check_coupled_marks.py) on even
advances and [the S83 moves](check_swing.py) on odd advances.
The decision uses the **first pending advance**, which need not
be from the most recent feed. Even horizontal single-partner moves
can use the marks along the actual path as in S91. All other moves
use the unmarked geometric lower bounds. At a terminal feed following
a base match, keep just the first advances and use the S94 rule.
At a terminal feed following an insertion use an ordinary switch
into two singles. The scheduler uses the same rules with actual
lengths. The cap and outside-credit arguments use the same empty
regions as in S85 and [S92](OUTER_CAP.md).

The two finite inductions check that every nonempty prefix has a
record with balance at least \(-1\), where balance is twice the
number of contacts minus the charges so far, before cap costs.
Both use the covering argument of S83 with the last orientation
retained. The first uses the physical move generators and S94's
requested terminal labels. The replay uses a distinct signed-gap
encoding, independent move tables, recursive closure and all
sixteen S94 terminal choices. It rechecks closure after pruning.

| Calculation | States including root | Regular transitions | Terminal checks |
|---|---:|---:|---:|
| [Forward](check_marked_inserts.py) | 1,176 | 36,406 | 20,904 |
| [Replay](replay_marked_inserts.py) | 885 | 25,677 | 9,600 |

The cuts, the run assignments, and scheduling have polynomial
cost, just as in S105. The finite proof searches are offline.

## 2. Mapping the two readings back to the same H sites

In a reading use [S94 Section 2](INNER_TURN.md#2-how-the-two-marks-constrain-each-other).
There are \(q\) directed edges marking one X and one Y each.
Their two directional counts sum to \(u\). Classify marked X
units as \((f,c,i,A)\), respectively fully marked, first-only
with short entry, second-only, and first-only with long entry
(including singletons). The Y classes are \((g,d,j,B)\).
Let \(n,w\) count fully marked units of long entry on X,Y.
Define
\[
     l_X=A+n,\quad l_Y=B+w,\qquad R=l_X+i,\quad S=l_Y+j .
\]
These \(R,S\) suffice in (3). Indeed an occupied incoming gap
must be long. Every marked unit with a long entry is either
first-marked with that entry or second-only. Including all
second-only units is safe.

For a long marked first site on X, the preceding Y is immediately
adjacent to this X and has no X at its other neighbor. Conversely
a Y with exactly one H neighbor gives such a mark on X in exactly
one reading. That X starts a cluster in its reading because the
X position two steps earlier is absent. Thus \(l_{X,+}+l_{X,-}\)
counts degree-one Y sites in the graph of backbone HH edges.
All other nonisolated Y sites have degree two. Interchange X
and Y to get the exact formulas
\[
  E=N-\frac{u+l_{Y,+}+l_{Y,-}}2,\qquad
  F=L-\frac{u+l_{X,+}+l_{X,-}}2.                              \tag{4}
\]
In particular both isolated counts are at least \(m-u\).

There is a useful direct drawing if \(P=1\). All \(E\) isolated
X sites lie on a single parity run. At least \(E-x\) can be
chosen at mutual spacing at least four, by taking the fixed
alternate X sites from S94 and intersecting with these \(E\)
sites. All Y units lie in the complementary arc. Their sites
are at least three steps from each of the chosen centers.
Use any \(\min(E-x,y)\) such centers and Y doubles in reverse
order when this number is positive. With both caps long,
[S85's directed drawing](UNIT_SWITCH.md#2-the-directed-drawing-lemma)
gets two contacts per double. Its interval search includes this
plan, so a failure requires
\[
                 P>1\quad\text{if}\quad
                 2\min(E-x,y)\ge t+1.                          \tag{5}
\]

## 3. Finite exclusion

Here are the details of both integer calculations. They use the
S94 finite comparison on the **full counts**, with the two changes
from [S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs).
These comparisons refer to drawings for a fixed selection, so
they apply to unequal counts including the difference of two.
The full-count call needs the S94 symmetric cuts, S93 directed
plans, fixed-center plans and S85 interval search, all available
at these sizes.

1. Enumerate \(0\le x\le N/2,\ 0\le y\le L/2\) on both assignments
   of \(N,L\), taking \(a\ge b\). Test \(J\le10\). All remaining
   choices have \(a>b\). Enumerate \(0\le u\le\min(N+2y,L+2x)\).
   Apply [S94 Section 3](INNER_TURN.md#3-finite-comparison),
   including the \(D,Q\) bounds there, the incident-center test
   and the two flag counts. Here the \(Q\) in S94 is a numerical
   expression independent of our run count. Let \(p_0\) be the
   minimum required number of HH edges incident to the fixed
   spaced X centers, as in S94. Split \(u\) into the two directed
   counts \(q_+,q_-\).

2. From (1) we have \(Z\ge\min(E,F)\). Add (2) to twice (3)
   for a single reading. Since the product subtracted in (3) is
   at most \(PQ\), we need
   \[
      3K\ge 6\min(E,F)+2G+\delta .
   \]
   First replace \(\min(E,F)\) by \((m-u)_+\). Thus each \(G\)
   must be at most
   \[
          C=\min(K,\lfloor(3K-\delta)/2\rfloor-3(m-u)_+).
   \]
   Also \(C\ge2u-10\). For each reading require S94's
   \(7q^2/16-2q\le C\). Through \(q=17\) also use S94 (6),
   with the S99 restriction that the incident-center count
   in that direction cannot exceed \(q-\max(f,g)\).
   The two capacities must sum to at least \(p_0\).
   Only cases with \(u<m\) and both \(q\le12\) remain.
   In particular \(E,F>0\).

3. For each remaining reading use the full S94 (4)–(6) profiles.
   In its notation \(z\) counts second-second edges and \(h\)
   paired mixed overlaps. Require \(f+c+i\le x\) and
   \(f+i-z-h\le k\). The latter counts mixed edges that must
   use distinct Y singletons. Try
   \((d-A)_+\le n\le f,\ (c-B)_+\le w\le g\), substituting
   these actual long-entry counts for \(n_X,n_Y\) in S94 (5)–(6),
   as in S99. This substitution is valid because both the extra
   credits and the short-entry exclusions were proved by counting
   these same units. Record the smallest resulting lower bound on
   \(G\) for each tuple
   \[
           (q-\max(f,g),\,l_X,\,l_Y,\,R,\,S).
   \]
   Keeping the smallest value can only make a failure easier.

4. Combine the two rows requiring total incident capacity at
   least \(p_0\). Use (4), discarding noninteger results. Reapply
   the inequality of step 2 with the actual \(E,F\). For each
   \(1\le P\le E,\ 1\le Q\le F\) allowed by (5), use the lower
   bound (1) for \(Z\) in (2) and in **both** instances of (3).
   No tuple survives.

[The first calculation](check_five.py) enumerates unit types before
edges. It uses S94's exchange symmetry for the initial table,
tests ordered flag counts up to exchange, and splits \(p_0\)
across the readings. It stops the inner run loop after (2) fails
because \(4PQ+2\min(E-P,F-Q)\) increases in \(Q\) at fixed positive
\(P\). [The replay](replay_five.py) enumerates edge types first,
derives unit counts, enumerates short fully marked counts instead
of long ones, maximizes directional capacity separately, tests both
orders of the readings and runs the full rectangular run loop.
The first inventory total below includes both names for ties
before \(J\le10\) is applied. The replay keeps one name for ties.

| Check | First calculation | Replay |
|---|---:|---:|
| Unit inventories | 1,593 | 1,511 |
| Initial profiles | 1,212,747 | 2,410,049 |
| Comparisons reaching detailed profiles | 82 | 123 |
| Detailed profiles generated | 2,474,922 | 2,474,922 |
| Distinct cached run tests | 7,880 | 9,899 |
| Run pairs reaching the final credit comparison | 61,154 | 75,902 |
| Unresolved | 0 | 0 |

This excludes all five rows, proving the theorem in conjunction
with S103.

## Reproduction and scope

Run in SquareFold with assertions enabled.

~~~sh
python3 check_marked_inserts.py
python3 replay_marked_inserts.py
python3 check_five.py
python3 replay_five.py
python3 audit_marked_inserts.py
~~~

[The audit](audit_marked_inserts.py) rebuilds the unaugmented
product and counts the eligible runs from the H list. It checks
the augmented inequality on 136,040 lists from 8,561 words with
both parities, including all such words through length 12 and
800 seeded examples at the five count pairs. It draws 6,842 walks
and checks injectivity, unit steps and scores by index pairs,
counting 65,077 contacts. It separately exercises the one-run
fallback and the combined solver at each pair of counts.
[S105's checks](INSERTS.md#checks) and the earlier proofs,
including the prefix computations in S101 and S103, are separate
dependencies. This is a human-readable proof with computational
checks. It has not undergone external review or Lean verification.

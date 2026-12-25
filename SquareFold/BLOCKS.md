# Using whole units on both sides of a long run

**S108 theorem.** For every finite linear HP string, the deterministic
polynomial algorithm [solve.best](solve.py) returns an injective
unit-step walk with free ends in the ordinary four-neighbor square
lattice, scoring
\[
                  V\ge \frac{21}{62}\,\mathrm{OPT}.
\]
Only nonconsecutive adjacent H pairs score. There is no additive loss.
A failure of \(V\ge17\,\mathrm{OPT}/50\) requires both \(m\le31\)
and \(\mathrm{OPT}\in\{56,59,62\}\), where \(m\) is the smaller H
count by index parity. These three scores are open cases. The general
three-eighths goal remains open. This proof is computer-assisted.

## 1. Reducing to three capacities

Write \(M\) for the larger count, \(n=m+[M>m]\), \(U=m+n+1\).
Use [S107](CONCENTRATION.md) for \(17/50\) at \(m\ge34\), and for its
exception list \(\{56,59,62,65,68\}\). We prove \(17/50\) for \(m=32,33\).
At \(U=67\), [S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs)
already gives \(\lfloor(9U-1)/26\rfloor=23\) contacts on the ordinary
selection. The surplus alternative and any earlier exit with three
eighths of the degree bound also suffice. The other comparisons are

| \(m\) | \(n\) | \(U\) | Target \(t+1=\lceil17U/50\rceil\) |
|---:|---:|---:|---:|
| 32 | 32 | 65 | 23 |
| 32 | 33 | 66 | 23 |
| 33 | 34 | 68 | 24 |

[The solver](concentration.py) keeps the first \(m,n\) H's on the two
parities, treating further H sites as P and preserving all positions.
It uses both insertion constructions of S105 and S106, the nested
matching of S83 and the S94 candidates including the directed search
of S85. These are the same polynomial steps as at \(U=74\) in S107.
The score cannot decrease on restoring H's. No assumption about H ends
is needed. Suppose all these candidates score at most \(t\).

Since \(U\le64\) at \(m\le31\), the two largest possible exceptions
are thereby removed. At the three remaining scores \(56,59,62\), S107
gives at least \(19,20,21\) contacts, respectively, by rounding \(23/68\)
up after multiplying by the score. The smallest of the resulting three
fractions is \(21/62\).

## 2. Two blocks of X units

Use the S107 conventions. The selected word is padded with four or
five P's to an even circle. Group the two parities separately at
spacing two, taking doubles with one singleton first in each odd
cluster. Name the parities X,Y with site counts \(N,L\), double counts
\(x,y\) and unit counts \(a=N-x\ge b=L-y\). Put \(k=L-2y\).
Consider runs in the cyclic H list of constant index parity. A selected
H is isolated when neither immediate neighbor is a selected H.
Let \(e,f\) bound the number of isolated sites in any one X,Y run
respectively. Keep all three bounds in [S107 Section 2](CONCENTRATION.md#2-three-drawings-limiting-a-single-run).

**Whole-unit lemma.** At any size, if
\[
     H=\left\lceil\frac{2(t+1)+k+2}{4}\right\rceil,\qquad
     a\ge 2H,\qquad t+1\ge3x,
\]
then a Y run with \(r>0\) isolated sites satisfies
\[
                       r\le 2t-L-x+1 .                            \tag{1}
\]
Here failure of just the S83 matching bound suffices.

Start the cyclic order of X units after the specified isolated sites.
No X double straddles an isolated Y. Divide the X units into two
consecutive blocks, each with at least \(H\) units. In each block
take the span from the first X site to the last and enlarge it by one
step at each end. The enlarged intervals overlap in at most one site.
In the gap through the isolated Y's they are disjoint, and at the
other division the end X sites are at least two steps apart. Thus
if \(s_i\) counts Y sites outside interval \(i\), then
\[
                         s_1+s_2\ge L+r-1.
\]
Indeed every isolated Y in the given run is outside both intervals.

Take a block with \(B\) units including \(d\) doubles, and \(s\) outside
Y sites. Group the outside sites afresh on their arc. The number of
singletons is at most \(k+2\), since restricting the old units cuts
at most two doubles and regrouping maximizes the number of doubles.
The two arms have no consecutive selected sites between them. We can
match any equal numbers of whole units in reverse order by
[S83](SWING.md#1-the-drawing-theorem), skipping whole units at will.
The charge in half contacts is 3 for two singles, 4 for a single and
a double, and 6 for two doubles. There is one rounding down at the end.

* If there are at least \(B\) outside units, match all X units.
  Even treating each X as a single, the charge is at least
  \(4B-(k+2)\ge2(t+1)\).
* Otherwise suppose \(s+d\ge t+1\). The number of outside units
  is at least \(\lceil s/2\rceil\ge d\), since \(t+1\ge3x\ge3d\).
  Match all outside units, including all \(d\) X doubles on the
  other side. Each match pays at least twice its number of Y sites
  plus two if X is double. The total is at least \(2(s+d)\).

Both conclusions contradict failure, so \(s+d\le t\) on each block.
Their X double counts sum to \(x\), proving (1). The use of all
X doubles is what improves the two-center-block estimate of S107.

**Counting omitted X sites.** Take alternate X sites starting with the
first in each forward cluster, as in S94. These give \(a\) fixed centers,
omitting \(x\) sites. For a reading with \(q\) directed HH edges, let
\(v\) be an upper bound on the number incident to the centers. At least
\(q-v\) distinct omitted X sites are nonisolated, since each X has at
most one incoming edge in a reading. Take the larger such lower bound
\(D\) over the two readings. Every spacing-two pair of isolated X sites
uses one omitted isolated X, regardless of how the isolated sites are
grouped. Thus if \(2y>t\), S107's first drawing improves to
\[
                       e\le\lfloor(t+x-D)/2\rfloor .               \tag{2}
\]
Indeed for \(r\) isolated X sites in one run, the old drawing gives
either at least \(2\lceil(t+1)/2\rceil\) contacts, or at least
\(2r\) minus their number of doubles, now at most \(x-D\).

## 3. Fully marked X doubles opposite unmarked Y doubles

Use [S94 Section 2](INNER_TURN.md#2-how-the-two-marks-constrain-each-other)
in one reading. A site is marked if immediately preceded by a selected
H in its arm's reading. Let \(F_X,F_Y\) count fully marked doubles,
and \(n_X\) count the fully marked X doubles whose first site has
long entry, with no selected X two steps before it. There are \(q-F_Y\)
marked Y units, so at least
\[
                    Y_0=(y-q+F_Y)_+
\]
Y doubles are unmarked. **Add** the following to the lower bound for
the directional credit \(G\) in S94 (6),
\[
                     (n_XY_0-n_X-Y_0)_+.                          \tag{3}
\]

To prove this, select exactly \(Y_0\) unmarked doubles. Against any of
them a fully marked long-entry X double earns one half contact at a
noninitial match by [S91](MATCHED_EDGES.md#drawing-lemma). Use type
8 weakened to type 4 against type 1 or 2. An overlap would mark a
member of the Y double, so none occurs. The cyclic opening bound of
S91 loses at most \(n_X+Y_0\) of the product pairs. S94 (6) counts
only pairs marked on both sides, hence no pair has paid twice.
The S106 insertion comparison still applies, since the implementation
already assigns this bonus. In particular a return to a pair with
an unmarked Y can cost at most one half contact in that comparison.

## 4. Finite exclusion and checks

Apply [S107 Section 5](CONCENTRATION.md#5-finite-proof-and-replication)
to the three rows of Section 1 without the unpadded-cycle test.
All surviving inventories after \(J\le10\) have \(a>b\). The initial
tables through 22 directed edges use the old lower bounds. After
the initial tests we have \(u<m\) and at most 14 directed edges in
either reading, where \(u\) counts the selected HH edges.

In the detailed table, take \(v=q-\max(F_X,F_Y)\) by S99, use (3)
with the actual long-entry count, and impose (1) and (2) when their
hypotheses hold. The bound in (2) is monotone in each \(v\), so the
dominance reduction in S107 still makes failure easier. Preserve both
S107 insertion inequalities with their minimum over run sizes. No
inventory survives.

The forward program enumerates units first and minimizes credit for
given lower bounds on incidence capacity and long first-mark counts.
The replay enumerates edges first, keeps the missed-incidence count
fixed during pruning and tests the run minima by level counts.
It processes both orders of the two readings and both assignments
of double counts when the site counts tie.

| Calculation | [Forward](check_blocks.py) | [Replay](replay_blocks.py) |
|---|---:|---:|
| Inventories | 781 | 884 |
| Initial profiles | 8,016,588 | 15,978,665 |
| Comparisons reaching detailed profiles | 798 | 1,857 |
| Detailed profiles generated | 35,592,382 | 35,592,382 |
| Unresolved | 0 | 0 |

Run in SquareFold with assertions enabled.

~~~sh
python3 check_blocks.py
python3 replay_blocks.py
python3 audit_blocks.py
~~~

[The audit](audit_blocks.py) uses 7,981 words with both parities,
including every such word through length 12 and 220 structured inputs.
It counts 1,281 extra product credits and 315 openings directly.
It checks 10,222 X run comparisons and 294 positive Y comparisons
with explicit blocks against the S83 search. It draws 90 such block
walks, tests the solver step on 35 inputs and exercises the full
solver on three. The 128 walks pass checks for distinct vertices and
unit steps, with 3,447 contacts counted by index pairs. S107 and
its dependencies remain necessary. The result has not undergone
external review or Lean verification.

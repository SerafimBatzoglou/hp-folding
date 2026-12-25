# Pairing incoming HH edges in square HP folding

**S88.** For a finite linear word over H and P let \(m\le M\) be the
two H counts by index parity. Use the four-neighbor square lattice, an
injective unit-step chain with both ends free, and one point per adjacent
pair of H's at nonconsecutive indices.

**Theorem.** The deterministic polynomial algorithm [solve.best](solve.py)
has score \(V\) satisfying
\[
 V\ge \frac{34297}{100000}\mathrm{OPT}-
 \begin{cases}
  43/25 & m<24,\\
  13/10 & m\ge24.
 \end{cases}
\]
With no subtraction, it gives
\[
 V\ge (53/158)\mathrm{OPT}\quad(m\ge60),\qquad
 V\ge (17/50)\mathrm{OPT}\quad(m\ge181).
\]
HH is unrestricted. The earlier three-eighths results remain in force.
The general three-eighths problem is open. The proof uses finite checks.

The two symmetric cuts in opposite directions can use the same spaced
set of centers. Each adjacent H pair at one of these centers marks a
unit on each arm. In a cut we can collect a whole extra contact for
many pairs of marks. This pays for the end losses that grew with the
number of HH edges in [S85](UNIT_SWITCH.md).

## 1. A drawing with an extra contact

Use the symmetric cuts of [S85, Section 1](UNIT_SWITCH.md#symmetric-cuts-with-endpoint-charges).
Append four or five P's to make an even circle. Select \(N\) H's of
parity X and \(L\) of parity Y. In one direction read X forward and
Y backward. In the other reverse the word and use the same names
for the reflected selections. On each arm a cluster has steps of
two between successive selected sites. Group each cluster into
doubles with one singleton **first** in its reading when the cluster
size is odd. Let \(x,y\) count doubles, \(a=N-x,\ b=L-y\) count units,
and \(u\) count backbone edges between the two selections.

In either reading take every cut of the cyclic list of first sites
of units. Pair the X units in the next \(b\) entries with the Y units
in the remaining entries in reverse order. Each ordered X,Y unit
pair occurs once, by the [product lemma](BILATERAL.md#units-cuts-and-weights).
Drop the last match if the two units overlap in circular order, as in
S85. The retained matches run inward on disjoint arms.

Charge \(2+|A||B|\) half contacts for a match of units \(A,B\).
In the current coordinates X advances forward. **Add two half contacts**
when all three conditions hold.

* The match is after the opening.
* \(A=(s)\) is a singleton and \(s-1\) is selected Y.
* Some \(j\in B\) has \(j+1\) selected X.

These neighboring residues need only be H's for the drawing. They need
not be used as selected sites on their own parity arm. All advances
between used sites on one arm are even. The incoming advance into a
singleton is at least four because the singleton starts a cluster.
The marked step before the singleton is therefore interior. On the
opposite arm the second mark lies either just before the first site
of its unit or midway through a double.

**Drawing lemma.** For a retained list of total half charge \(w\) there
is a fold with at least \(\lfloor w/2\rfloor-c\) contacts, where \(c\)
is the number of length-one caps. The empty list costs nothing.

### Finite induction

Use the six interfaces of [S83](SWING.md#finite-induction). A horizontal
rung has a mask of its free exterior rays. A vertical rung has a specified
lower arm. All sites above the interface remain free. In the following
alphabet a bar marks the final interior residue of a gap as H. A 2 is
exact, and a 4 allows any even length at least four. An unmarked
residue may also be H.

The four possible openings have a singleton or double on each arm.
Their first sites are already placed. Each later ordinary input uses
independently on each arm one of
\[
                     (4),\quad(4,2),\quad(2,2).
\]
For the bonus input take \((\bar4)\) on X and one of
\[
          (\bar4),\quad(\bar4,2),\quad(\bar2,2),
          \quad(4,\bar2),\quad(2,\bar2)
\]
on Y. When more than one mark is available choose just one on Y.
If the first Y advance was at least four its first interior site
is not needed. No incoming marks are required at the opening.

A record is a complete drawing up to the interface together with two
pending lists of advances, and a lower bound on twice the score before
cap deductions minus the charge fed so far. Each state is a collection
of alternative records. Implement the following rules.

1. Open on both first sites with a lower U, score one and both rays
   clear. Alternatively consume a double on either side with score
   two and the horizontal or vertical opening of S85. The advances to
   the remaining sites are pending. Subtract the opening charge.
2. Append the two input lists and subtract the charge. Consume nonempty
   prefixes on both sides using either reflection. Use the last site on
   one side and on the other side either the last alone or that site
   together with any earlier site of the prefix. Sum the advances to
   obtain the lengths in this move. Add twice the gain.
3. When consuming one destination on each side from a horizontal
   interface use the marked moves of [S44](MARKED.md#moves). For a
   combined gap of length two use its middle mark. For a longer gap
   its first interior site is marked if the first advance was a
   marked two, and its last interior site is marked if the last
   advance was marked. These are lower bounds on available H sites.
   For all other moves use the ordinary even rules of S83. A gain
   uses the old rung endpoints and newly drawn sites, with the old
   rung itself excluded. Thus consecutive moves cannot claim the
   same edge twice. An internal cross-arm edge has a backbone path
   through each cap, and only the edge across a unit cap can be
   covalent. The same-arm marked bonuses span at least three steps.
4. Close under these moves. At a boundary keep at most two pending
   advances on each arm. Retain the greatest balance for each key
   of interface and pending lists. Extra rays may be forgotten and
   a balance may be decreased. A successor can use an earlier state
   if it supplies every record in that state with at least its rays
   and balance.

All allowed exact lengths in a move follow from exact short advances.
Enlarging a long advance by an even number preserves the move and
the indicated first and last positions relative to its endpoints.
The forward check discards records below −10 and clips each remaining
balance \(v\) at \(2+(v\bmod 2)\) from above. The independent replay
uses signed lengths, recurses on prefixes, includes weaker masks,
discards below −12, clips above 1 and rechecks every final transition.

| Calculation | States including root | Closed transitions |
|---|---:|---:|
| [Forward](check_coupled_marks.py) | 216 | 3,014 |
| [Independent replay](replay_coupled_marks.py) | 177 | 2,468 |

Every nonempty successor has a record with balance at least −1.
Close using the S83 cap with unused sites incorporated. Stopping
before the end of an arm can only lengthen the cap. Unit caps are
handled as in S85. Removing the padding gives the assertion. The
[scheduler](swing.py) retains actual gains without the clipping.
Its [position-dependent transitions](coupled_marks.py) use the
literal H flags and include all the certified moves.

## 2. Counting usable bonuses

Fix a set \(K\) of X centers by taking the first, third and subsequent
alternate sites in each X cluster in the original forward order.
There are \(a\) of them with mutual spacing at least four. In **either**
reading each X unit has exactly one site in \(K\). This holds because
a double consists of consecutive cluster sites and the singleton
of an odd cluster is at an odd position even after reversal.

Let \(p\) count the selected HH edges incident to \(K\). Then
\(p\le L\), since a Y has at most one center neighbor, and
\(u\le p+2x\). In the current reading let \(v\) count the centers
\(z\) with \(z-1\) selected Y. The two values of \(v\) sum to \(p\).
Mark the Y unit containing \(z-1\) with the name \(z\). These \(v\)
units are distinct because the centers have spacing at least four.
Each has representative \(z-1\) or \(z+1\), the first site in
backward reading.

At least \((v-x)_+\) of these centers occupy singleton X units.
Fix one such singleton \(s\). It faces each named Y unit in exactly
one cut. We bound how many of those pairs can be lost to the opening
or to an overlap. When \(v\le3\) use the trivial zero bound. Otherwise
let \(r\) be the preceding X representative and use cyclic coordinates
from \(r\) to \(s\).

* For \(s\) to open, the cut must follow \(r\) and precede \(s\).
  The first Y is the last Y representative before the cut. Outside
  \((r,s)\) there is only one possibility, the last Y representative
  before \(r\). Within \((r,s)\) a named representative has its
  center in \([r,s]\). The only possible centers there are the one
  in the X unit at \(r\) and \(s\) itself.
* To overlap \(s\), a Y unit must be a double at \(s+1,s-1\).
  If named, its name is \(s\), since \(s+2\) cannot be in \(K\).

Thus the union of exceptions costs at most **three names**, including
the possible overlap. Every other such pairing earns the bonus. Put
\[
 h(v)=(v-x)_+(v-3)_+,\qquad
 B(p)=h(\lfloor p/2\rfloor)+h(\lceil p/2\rceil).
\]
The first differences of \(h\) are nondecreasing. Its sum in the
two directions is therefore at least \(B(p)\).

The S85 base charge summed in one direction is \(NL+2ab\).
Losses for overlaps and covalent caps together are at most \(2u\)
half contacts in that direction, and rounding costs at most \(a+b\)
more. We awarded bonuses only on retained matches after the opening.
Sum the two directions and divide by two to obtain
\[
 2(a+b)V\ \ge\ NL+2ab-(a+b)-2u+B(p).                         \tag{1}
\]
In particular
\[
 B(p)\ge \max(0,4(u-4x-6)).                                    \tag{2}
\]
Indeed \(h(v)\ge4(v-x-3)\) since for \(t=v-x\ge 3\) the difference
between \(t(t-3)\) and \(4(t-3)\) is \((t-3)(t-4)\ge0\) on integers.
For \(t<3\) the right side is negative. Sum and use \(p\ge u-2x\).

## 3. Combining the two constructions

Name the selections so that \(a\ge b\), choosing smaller \(N\)
at equality. Set \(k=2b-L\) and
\[
 Q=2aL-2b^2+k^2,\qquad T=3Q+k(2a-L)-4a.
\]
Use the directed comparisons of [S85](UNIT_SWITCH.md#1-two-inequalities),
[S86](LONG_ENTRY.md#2-grouping-separately-in-each-reading) and
[S87](RESTORE.md#4-splitting-and-paying-the-ends), respectively,
\[
 \begin{aligned}
 2aV&\ge Q-2p,\\
 6aV&\ge T-6p,\\
 6aV&\ge T-6u-3x+\tfrac23\min(x,b)^2.                         \tag{3}
 \end{aligned}
\]
The first two inequalities use this same fixed set \(K\) of thinned
centers. Their proofs charge only selected adjacencies at those
centers, at most twice per edge over the shifts. Keeping \(p\)
in place of its upper bound \(L\) is valid even when Y units are
grouped separately in the two rows.

For \(m\le16\) use [S16](UNIVERSAL.md). Otherwise select the first
\(m\) and \(n=m+[M>m]\) H's of their two respective parities. Write
\(U=m+n+1\). Each H has two free edges plus one if terminal. Each
contact needs one of each parity, so \(\mathrm{OPT}\le U\), including
when the counts agree.

### Finite ranges

For \(17\le m<128\) test all claims that apply. For \(181\le m\le218\)
test the 34 percent claim. Take \(t\) to be one less than the ceiling
of the largest requested score using \(U\). Under \(V\le t\), the first
two inequalities of (3) require
\[
 \max(0,\lceil(Q-2at)/2\rceil,\lceil(T-6at)/6\rceil)\le p\le L .
\]
For every such integer the check verifies
\[
       NL+2ab-(2t+1)(a+b)-4x+B(p)>2p,
\]
contradicting (1) with \(u\le p+2x\). No restoration estimate is
needed for these finite ranges. The [first check](check_coupled_counts.py)
enumerates 860,742 ordered inventories and tests 483,910 residual
incidence counts. It skips an interval if the inequality holds
already with zero bonus and \(p=L\). The [second check](replay_coupled_counts.py)
takes the two unit counts independently before ordering them and
tests 1,130,644 inventories. It maximizes the possible loss over
the two directions explicitly for small \(p\) and uses concavity
for larger \(p\).

### All larger sizes

For \(m\ge128\) divide site and incidence counts by \(m\), reusing
their symbols. Set \(z=1/m\), \(N=1+iz,\ L=1+jz\), where
\((i,j)\in\{(0,0),(1,0),(0,1)\}\). The requested score per \(m\) is
\[
 R=34297(N+L+z)/100000-13z/10.
\]
Use \(h_0=1/12\) and replace \(\min(x,b)^2\) by \(2h_0x-h_0^2\).
This is valid by the square tangent inequality and
\(2h_0x\le h_0N<1/4\le b^2\). Put \(u_*=4x+6z\) and
\(\delta=2z(u-u_*)_+\).

For (1) first put \(u=u_*\) and omit \(B\). At lower \(u\) this
weakens the bound, and at higher \(u\) equation (2) improves that
comparison by at least \(\delta\) after normalization. For the last
line of (3), divided by three, the same substitution costs at most
\(\delta\). Subtracting the requested score on the two scales, it
therefore suffices to prove one of
\[
                  P-Da+\delta>0,\qquad Ea-F-\delta>0,
\]
where
\[
\begin{aligned}
 P&=NL-(8N+12z)z-(2R+z)(L+k)/2,\\
 D&=2R-7z-L-k,\\
 w&=9z-4h_0/9,\\
 E&=2L+2k/3-4z/3-2R+w,\\
 F&=(L+k)^2/2-k^2+kL/3+12z^2+wN+2h_0^2/9 .
\end{aligned}
\]
The certificates check throughout \(0\le k\le129/128\),
\(0\le z\le1/128\) that
\[
              E>0,\quad E-D>0,\quad 2P-D(L+k)>0,\quad PE-DF>0.
\]
For \(D\le0\) the first comparison holds at \(a=b=(L+k)/2\)
and can only improve. Otherwise take the sum of the two differences
with positive multipliers \(E,D\). It is at least \(PE-DF>0\).

The first check uses the [S86 cubic Bernstein transform](LONG_ENTRY.md#3-from-the-counts-to-the-ratios)
in \(k,z\), covering the three cases in order \((0,0),(0,1),(1,0)\)
with 65, 53 and 93 boxes visited. The second uses \(b,z\), forms
the two differences at \(\delta=0\) directly and uses the
[S87 interpolation test](RESTORE.md#elimination-of-the-center-count).
With the second difference scaled by an extra nine, the new slope
test is its slope plus nine times the first slope. The three
searches in order \((0,0),(1,0),(0,1)\) visit 161, 209 and 145 boxes.
Both computations use exact integer arithmetic.

Finally \(34297/100000-1.30/U\) exceeds \(53/158\) at \(U\ge257\)
and exceeds \(17/50\) at \(U\ge439\). This proves all the claims.

## 4. Algorithm and audit

[The new routine](coupled_marks.py) takes the best net charge over
the two sets of cuts. It tests both marks on the original index
lists, allowing any selected neighbor in the bonus test. Only the
proof needs the restriction to \(K\). It reconstructs the winning
drawings with the S83 scheduler and the S44 marked horizontal paths.
The new work costs quadratic time in the selected site count plus
linear time in the input length. At most two sites remain pending
on each arm, so the number of pending choices per boundary is bounded.

The [combined algorithm](solve.py) retains all earlier constructions.
When one of the earlier algorithms already guarantees three eighths
on the input, the new claims follow. Otherwise the S85 and S86
optimizers include the directed lists for this selection, and S87
tries the restored-center construction on this selection. The S87
surplus branch itself gives three eighths. Without any HH the symmetric
score is already included in S85 because all bonuses vanish.

[Physical audit](audit_coupled_marks.py) examined 4,516 selections
and 59,196 cuts, including all words of lengths 4 through 10, random
nonconsecutive selections and long periodic cases. It checked
the per-direction bonus and the sum inequality, verified 14,545
walks directly and recounted 85,379 nonconsecutive contacts. The
S44 physical test checked 16,544 local moves. The combined algorithm
passed the exact optimum comparison for all 65,520 words of lengths
4 through 15. Its smallest observed ratio there for positive optimum
was 1/2. The tests on words are evidence about the implementation.
The proof for unbounded words uses the finite inductions and the
count comparisons. External review and formal verification are pending.

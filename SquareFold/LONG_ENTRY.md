# A third of a contact for each singleton partner

**S86.** Let \(m\le M\) count H's on the two index parities of an
arbitrary finite linear HP string. A fold is an injective unit-step
walk on the ordinary square grid with free ends. Only H pairs at
lattice distance one and sequence distance greater than one score.

**Theorem.** The deterministic polynomial algorithm [solve.best](solve.py)
returns a fold with score \(V\) satisfying
\[
                   V\ \ge\ \frac{12}{35}\mathrm{OPT}-\frac95 .
\]
The following multiplicative bounds hold without subtracting contacts.

* For \(m\ge90\), \(V\ge (73/218)\mathrm{OPT}\), strictly better
  than one third for positive optimum.
* For \(m\ge315\), \(V\ge (17/50)\mathrm{OPT}\).
* For \(M\ge\lceil127m/100\rceil+11\), \(V\ge (3/8)\mathrm{OPT}\).

HH is allowed throughout. The additive estimate improves the leading
coefficient of [S85](UNIT_SWITCH.md), whose smaller subtraction can
still help on shorter inputs. The algorithm retains both. Together
with [S16](UNIVERSAL.md) and [S83](SWING.md), this leaves only words
containing HH with \(17\le m\le89\) for a uniform improvement on
one third. The three-eighths goal still includes unbounded balanced
inputs. This proof is computer-assisted.

## 1. The geometry

Take a circle padded by four P's at even length and five at odd
length. Use the nested lists of [S85, Section 2](UNIT_SWITCH.md#2-the-directed-drawing-lemma).
Each match uses one X center on one arm and one or two Y partners
on the other. X and Y are opposite index parities. A double consists
of two Y's two steps apart. Read both disjoint arms inward in opposite
directions. Measure advances from the last site of the previous unit
on that arm to the first of the next. Either arm can hold the new X.

For \(d\) the advance to X, \(e\) the advance to the first Y, and
\(k\) the number of partners, require the following seven labels.

| Orientation | \(k\) | \((d,e)\) |
|---|---:|---|
| unchanged | 1 | (4,4) |
| unchanged | 2 | (4,2), (4,4) |
| switched | 1 | (1,5), (3,5) |
| switched | 2 | (1,3), (3,3) |

Here 1 and 2 denote exact distances. Larger labels denote lower
bounds with unchanged parity. A double has the additional advance
2. Either size is allowed at the opening. With \(K\) partner sites,
\(s\) singleton partners and \(c\) caps of length one, we claim a
score of at least
\[
                         K+\lfloor s/3\rfloor-c .                  \tag{1}
\]

The key condition is the entry into a singleton. An advance from
an old Y takes at least four steps, and one from an old X takes
at least five. The opposite advance can still be just **one**.

### Finite proof of (1)

Use the moves of [S83](SWING.md#finite-induction) and
[S85](UNIT_SWITCH.md#the-new-moves), implemented by
[unit_options](hook_pairs.py). A horizontal contact has a mask
of the two free exterior rays on its row. A vertical contact
specifies its low arm and promises both exterior rays on that side.
In each case the region above the contact is clear. The cited
constructions give the paths, output promises and guaranteed gains.
Both reflected versions are available. Only the two caps may turn
claimed contacts into backbone edges.

Charge **four thirds** per singleton and **six thirds** per double.
A record consists of the interface, the pending advances on each
arm, and a lower bound on three times the number of contacts drawn
so far less all charges in thirds. Ignore covalent caps until the
end. A state lists alternative realizations of the same prefix.

* Open on the first sites with a lower U and both rays clear, gain
  one. For a double, also allow the horizontal and vertical openings
  of S85 using both Y's for gain two. A deferred second site is
  pending with advance 2.
* Feed a label, subtracting its charge. For unchanged orientation
  append the advances. At a switch discard any record with an odd
  leading pending advance on either arm. For all other records skip
  the pending sites, adding their lengths to the new incoming
  advances. This keeps the correct parities and arm orientations.
* Close under all moves on nonempty prefixes of the two pending
  lists. On one arm take the last site as local center. On the other
  use its last site alone or with any earlier site in its prefix.
  Sum the advances between used sites. Orient the mask relative
  to the local center, interchanging the roles of the old arms at
  an odd step as in S83. For gain \(w\) add \(3w\) to the balance.
  Each move shortens both lists. The lower bounds on lengths are
  valid for every allowed increase by two, since distances used as
  exact 1 or 2 can only come from exact advances.
* At a label boundary keep at most one pending site per arm. Keep
  the greatest balance for each key. A stronger horizontal mask can
  witness a weaker one at equal or smaller balance. At a fixed
  orientation, a new state witnessing every record in an earlier
  state can use that state's continuations. Every record has a
  witness on the current input, so these replacements are safe.

The [forward proof](check_long_entry.py) works in physical arm
coordinates. It drops balances below −15 and clips the others at
\(3+(v\bmod 3)\) if smaller than \(v\). The
[separate replay](replay_long_entry.py) normalizes to the current
center arm, uses the independent S82 and S83 tables with explicit
one-step moves, and closes recursively. It drops below −11, clips
above 2, retains weakened masks and rechecks every final transition.
It uses 2 as the lower bound for any nonempty skipped even advance.
Neither procedure increases a guaranteed balance.

| Check | States including root | Transitions |
|---|---:|---:|
| Forward | 110 | 765 |
| Independent final closure | 21 | 142 |

Every nonempty state has a stopping record with balance at least
−2. The unused sites go into the closing cap. Integrality thus
gives (1), including the deduction for covalent caps. Cutting away
the added P's leaves the whole linear chain with free ends. The
actual [scheduler](swing.py) allows two pending sites per arm and
retains the highest actual score for each key, so it includes every
certified continuation.

## 2. Grouping separately in each reading

Select \(N\) X sites and \(L\) Y sites, with no restriction on HH.
On each parity separately partition into maximal clusters of sites
spaced two apart. Write \(x,y\) for the sums of the floors of half
the respective cluster sizes. Set
\[
                    a=N-x,\quad b=L-y,\quad \ell=2b-L.
\]
Assume \(a\ge b>0\). Keep the first, third and subsequent alternate
sites of each X cluster as centers. The \(a\) centers are spaced
by at least four. Put the circle on two rows in opposite readings.

**In each row separately**, partition each Y cluster into doubles,
putting a singleton first when its size is odd in that reading.
Thus both rows have \(b\) partners, including \(\ell\) singletons,
and may pair **different sites**. Each singleton has no selected
Y two steps before it in its own reading. Order the center and
partner tokens along the row, placing a center inside a double
immediately before that double. Equivalently order tokens by their
last site in that reading.

Use the prefix construction of [S85, Section 3](UNIT_SWITCH.md#3-why-the-dangerous-advance-has-only-one-direction).
Here are the details needed with different partitions. For \(a=b\)
align all first-row centers with all second-row partners at every
shift. For \(a>b\), cancel each partner against the last uncanceled
center in its own row, starting after a minimum partial sum with
centers positive. Each surviving center gets a plain slot. Each
partner ends a marked slot containing all centers since the preceding
slot. A cancellation cannot straddle a surviving center. Consequently
each run of \(v\) marked slots contains \(v\) centers and its first
\(i\) slots contain at least \(i\) centers.

Align the two rows of \(a\) slots at all \(a\) relative shifts.
Pair a single mark with the opposite plain center. For a maximal
overlap of \(h\) marks on both rows use the first \(h\) centers of
a row whose marked run starts there, against the opposite \(h\)
partners in order. Break ties by choosing the first row. These
centers all belong to this overlap by the prefix property. This
gives cyclic order in each row. Whenever a center in a marked slot
is used, the partner of that same slot is unused in that row.
Indeed the center of ordinal \(i\) is in a slot of rank at most
\(i\), and the row supplies centers only on an initial overlap
of length at least \(i\).

### Why singleton entries are long

In either row a used center cannot be inside a used double or one
step before a used partner. In both cases the center is immediately
before that partner in token order, so it is canceled with the
partner and lies in its marked slot. In the second case another
center inside the partner would violate center spacing.

Suppose now a used center is **three** steps before a singleton
in the same row. No other center can lie between them. A partner
token in between would have its last Y one step after the center,
two steps before the singleton. The singleton-first convention
rules this out. Hence the center and singleton are consecutive
tokens and cannot both be used. The singleton also cannot be two
steps after a previous Y. This proves all seven entry conditions.
For \(a=b\) only the same-orientation conditions are needed.

### Why different partitions split correctly

Represent each used token by its **first physical site in its own
reading**. There is no need to identify a common set of tokens on
the two rows. The used units within each row are disjoint, so the
representatives preserve order. Each pair joins representatives of
opposite index parities.

Interpolate the correspondence by a decreasing circle homeomorphism.
For a nonempty matching there are two fixed points, since a decreasing
lift minus the identity drops strictly by two circumference lengths
in one turn. Neither fixed point is a paired representative. The two
open arcs between them are exchanged. The pairs starting in each
arc of the first row thus form one nested list, in forward order
there and backward order on the other arm. Each list uses its own
copy of the original word. These lists can have different sizes,
including zero.

Expand the representatives toward the inside of each list. The arm
orders proved above put all sites in order up to the last site of
each arm. Only one of the two innermost units can extend, by at most
two steps. Therefore the only overlap is at inner distance one with
a double. Drop that last match, losing two contacts of charge. The
center lay between its two Y's, supplying two backbone adjacencies.
When a preceding pair exists the new distance is at least five,
since the removed center was at least one step after its predecessor
and the removed double started at least two steps after its predecessor
on the other arm, with the two advances of equal parity and one
advance at least three if both are odd. For a remaining cap of length
one deduct one contact, again using an adjacency in the matched pair.
The padding prevents charging the same edge at both ends.

For fixed choice of the row supplying X, each given center and
partner are matched at most once over the shifts. A plain center
uses its own slot. A center of ordinal \(i\) in a marked run uses
the alignment of slot \(i\) in that run, even when it physically
belongs to an earlier slot. This specifies a unique shift against
each opposite partner. In the equal-size case use the direct shifts.
Each Y belongs to one unit in its row and is adjacent to at most one
center. Summing the cap and overlap losses over both directions thus
costs at most \(2L\) contacts, even with different partitions.

### Total charge

In thirds, each row starts with \(3L+\ell\) available partner
charge. Over the shifts a double mark occurs \(b^2\) times and
loses at most six thirds. In \(\ell^2\) columns both partners are
singletons and the loss is only four thirds. The same count works
at \(a=b\), where all columns have two marks. Put
\(Q=2aL-2b^2+\ell^2-2L\). Subtracting at most \(6L\) thirds at
the ends and at most two thirds for rounding on each of the \(2a\)
lists, (1) gives
\[
 \begin{aligned}
 6aV &\ge 2a(3L+\ell)-6b^2+2\ell^2-6L-4a\\
     &= 3Q+\ell(2a-L)-4a .                                       \tag{2}
 \end{aligned}
\]
The earlier [S85](UNIT_SWITCH.md#1-two-inequalities) estimates are
\[
 \begin{aligned}
 2(a+b)V &\ge NL+2ab-(a+b)-2\min(L+2x,N+2y),                     \tag{3}\\
 2aV &\ge Q.                                                       \tag{4}
 \end{aligned}
\]
The symmetric estimate (3) also works when \(a<b\).

## 3. From the counts to the ratios

For \(m\le16\) use [S16](UNIVERSAL.md). For \(m\ge17\) select \(m\)
sites on the smaller parity and \(n=m+[M>m]\) on the other. The
degree bound \(U=m+n+1\) is valid for the original word since a
contact uses both parities, an internal H has at most two available
edges and there are two free ends. For the surplus result select
\(n=\lceil127m/100\rceil+11\) instead. In that case use \(2m+2\)
as the upper bound and aim at \(3(m+1)/4\) contacts.

For \(17\le m<128\) check the two double counts from zero to half
the respective selected sizes, rounded down. Take the maximum of
the rounded-up lower bounds (2) and (3), using (2) in each eligible
direction. In the surplus case include (4) also.

* On 358,826 ordinary inventories the largest \(12U-35V\) allowed
  is 63, and the last \(m\) permitting \(3V\le U\) is 89. All
  inventories at \(m\ge90\) in this range give \(218V\ge73U\).
* All 249,224 surplus inventories give \(4V\ge3(m+1)\).

These are worst cases of the inequalities and need not be attainable.

### A cubic certificate for all larger sizes

Take \(m\ge128\) and choose the names so \(a\ge b\). In the surplus
case take X as the majority. If it gives \(a<b\), use the argument
for that case below. Normalize counts \(N,L,a,b,x,y,\ell\) by \(m\),
set \(z=1/m\), \(k=\ell=2b-L\). Write \(T/70\) for the score
per \(m\) to be certified. The four cases are

* \(N=1+iz,\ L=1+jz\) for \((i,j)=(0,0),(1,0),(0,1)\), with
  \(T=24(N+L+z)-126z\).
* \(N=127/100+11z,\ L=1,\ T=35(3/2+z)\) for surplus.
  Here use at first the **actual** \(N=\lceil127m/100\rceil/m+11z\).
  An integer score below \(3(m+1)/4\) is at most \(3m/4+1/2\).
  It suffices to beat that latter value strictly.

After clearing factors, the differences in (3) and (2) from
the comparison have signs given by \(P-Aa\) and \(Ea-F\), where
we charge \(L+2x\) in (3) and set
\[
 \begin{aligned}
 P &=70(NL-2zL-4zN)-(T+35z)(L+k),\\
 A &=2[T-105z-35(L+k)],\\
 E &=420L+140k-280z-6T,\\
 F &=105(L+k)^2-210k^2+70kL+420zL .
 \end{aligned}
\]
In the surplus case decreasing the actual \(N\) to \(127/100+11z\)
only decreases \(P\), since \(L>4z\). The other coefficients stay
fixed. There is no need to change \(a\).

On \(0\le k\le129/128,\ 0\le z\le1/128\), the certificate checks
\[
                  E>0,\qquad 2P-A(L+k)>0,\qquad PE-AF>0 .          \tag{5}
\]
For \(a\ge b\) and \(A\le0\), the first difference is positive
already at \(a=b\) and is nondecreasing. For \(a\ge b\) and
\(A>0\), take \(E\) times the first difference plus \(A\) times
the second. The result is \(PE-AF>0\), so one inequality suffices.

For surplus with \(a<b\), if \(A\ge0\) then \(P-Aa\ge P-Ab>0\)
as well. If \(A<0\) use \(a\ge N/2\) and \(b\le1\). For fixed
\(a=N/2\) the coefficient of \(b\) in \(P-Aa\) is
\(70(N-3/2-2z)<0\), since the actual \(N\le127/100+12z\).
Thus it suffices to use \(b=1\), giving the condition
\[
             (5/4-3z)N>3/2+4z .
\]
This is true at \(N\ge127/100\) and \(z\le1/128\). This case
uses (3) alone.

**Verification of (5).** The [first proof](check_long_counts.py)
uses exact integers on successively quartered rectangles. The three
polynomials have degree at most three in either variable. Given
samples \(w,x,y,z'\) at the endpoints and trisection points, six
times the cubic Bernstein coefficients on that interval are
\[
       6w,\quad18x-9y-5w+2z',\quad18y-9x-5z'+2w,\quad6z'.
\]
This follows by evaluation of the Bernstein basis at the four sample
points. Apply the transform in both coordinates. Positive coefficients
suffice since the basis functions are nonnegative and sum to one.
The four searches visit 73, 141, 53 and 33 boxes.

The [second proof](replay_long_counts.py) tests integer failure
thresholds directly in the small cases. For the large cases it uses
\(b,z\) on \([1/2,129/128]\times[0,1/128]\). It evaluates the two
affine differences \(f,g\) directly at \(a=b\) and one scaled unit
higher. It verifies positivity of \(f(b),g'\) and
\(f(b)g'-g(b)f'\), equivalent to the three comparisons in (5)
on the corresponding domain. These polynomials have total degree
at most three. Half the pure second partials are affine, so their
positive parts are bounded by the largest positive corner values
or zero. They are evaluated exactly by centered second differences.
To bound each polynomial below on a box take its smallest vertex
value minus the sum of those bounds times the squared corresponding
half-widths. This follows by linear interpolation in one coordinate
at a time, since the interpolation excess is at most the bound on
half the second derivative times the squared half-width. The four
searches visit 137, 425, 129 and 53 boxes.

For \(m\ge128\) use \(U\ge257\) and \(12/35-9/(5U)>73/218\).
For \(m\ge315\), \(U\ge631\) gives \(12/35-9/(5U)>17/50\).
The surplus result or an earlier exact or three-eighths return
also implies every stated ratio. This finishes the count proof.

## 4. Reconstruction and validation

[long_entry.py](long_entry.py) maximizes the net charge in thirds.
It needs no particular choice of sample or alignments. Try both
center parities on the padded circle. Compress P stretches keeping
parity and at least three P's from stretches of length at least
three. Thus all distance tests up to and including three are
preserved, and every longer lower bound of four or five follows
by parity. Retain the original site indices for drawing.

Consider intervals in order of increasing width. Skip either end
or match both H endpoints of opposite parity. The partner may take
a second H exactly two steps inward provided the center stays
distinct and outside that double. Leave three steps after the
center and one after the last Y before the new interval begins
on each side. This guarantees all center advances and all advances
to a double. To enforce the additional condition for a singleton,
block the first **position** of parity Y encountered at either
new boundary, for singleton use only. After an X it is at distance
three, after a Y it is at distance two. Skipping such a position
clears that side's bit, even when its residue is P. The next such
position is far enough. A new match resets both bits. The initial
intervals have full width and no bits set.

Charge four for a singleton and six for a double, subtracting
three for each unit cap. A unit outer cap requires a match on a
full-width interval. The inner cap can have length one only if
the last sites in the current pair have that spacing, which leaves
no continuation. At a larger spacing a continuation cannot lose
more than its own charges, and the empty continuation is allowed.
These choices exhaust the admissible lists. The table uses four
states per interval and bounded branching. Backtracking gives
a maximizing list. Apply (1) to the original distances. Time and
space are quadratic in the number of H's plus linear input and
output time. The solver compares the certificate with (3), retaining
the S85 directed option if needed for the surplus threshold.
For example, at m=18, n=34 with four majority and eight minority
doubles, (2) and (3) alone only guarantee 14, and (4) gives 15.

The [audit](audit_long_entry.py) uses an independent interval
recursion with actual site indices and explicit minimum advances.
It directly assembles both rows by cyclic parenthesis deletion,
tries cuts by testing cyclic orders, and counts lost and earned
charges. Physical checks reconstruct the walks and examine claimed
edges, unit steps and distinctness. It includes every input through
length 11, long polar runs, random and dense inputs, and 80 larger
threshold tests.

| Quantity | Count |
|---|---:|
| Direct optimal plan comparisons | 7,784 |
| Row tests with differing partitions | 939 |
| Alignments | 16,468 |
| Overlapping innermost pairs removed | 2,468 |
| Drawings | 28,172 |
| Drawings with at least three singletons | 656 |
| Noncovalent claimed edges checked | 57,453 |

The combined solver also passed all 65,520 binary words at lengths
4 through 15 against the exact tables in [S16](UNIVERSAL.md).
The worst observed positive-optimum ratio there was 1/2. This
finite comparison gives no asymptotic guarantee. These proofs and
checks have yet to receive external review or formal verification.

Run the S86 checks from this directory with

```sh
python3 check_long_entry.py
python3 replay_long_entry.py
python3 check_long_counts.py
python3 replay_long_counts.py
python3 audit_long_entry.py
```

# Paying for one-step switches at run ends

**S89.** Consider any finite linear HP string. Its fold is an injective
unit-step walk in the ordinary square lattice with four neighbors and
both ends free. Each pair of H's at lattice distance one and sequence
distance greater than one scores one contact. Write \(m\le M\) for
the H counts by index parity.

**Theorem.** The deterministic polynomial algorithm [solve.best](solve.py)
returns a fold with score
\[
 V\ge \frac{5-\sqrt5}{8}\,\mathrm{OPT}-
 \begin{cases} 91/50 & m<24,\\ 3/2 & m\ge24.\end{cases}
\]
The coefficient is approximately 34.54915 percent. The following are
multiplicative guarantees with no additive loss, allowing HH everywhere.

| Sufficient condition | Fraction of OPT |
|---|---:|
| \(m\ge57\) | \(47/140\) |
| \(m\ge112\) | \(17/50\) |
| \(m\ge1526\) | \(69/200\) |
| \(M\ge\lceil5m/4\rceil+11\) | \(3/8\) |

[S16](UNIVERSAL.md) also gives three eighths at \(m\le16\).
The unrestricted three-eighths problem remains open.

The key is to distinguish a change of roles with just one step to
a new center. Charging for that possibility on every singleton partner
loses too much. Here we locate each actual loss at a run end. When
the charge would exceed the saving from the two partners' ranks, we
can insert an extra match at an alignment of the ends of those runs.

## 1. A drawing with two prices for a singleton partner

Use a circle padded with four P's at even length or five at odd length.
Read a nested matching inward on its two disjoint arms, forward on
one and backward on the other. Each match uses one H of parity X as
center and one or two H's of the other parity Y as partners. Within
a double the advance is exactly two. The arms may interchange roles.

Write \(d,e\) for advances from the last site of the previous unit on
the same arm to the new X and to the first new Y, respectively. A
2 or 1 denotes the exact length. Entries 3, 4, 5 denote lower bounds
of the indicated parity. Allow the following charges in **half contacts**.

| Orientation | Partners | \((d,e)\) | Charge |
|---|---:|---|---:|
| Same | 1 | (4,4) | 3 |
| Same | 2 | (4,2), (4,4) | 4 |
| Switch | 2 | (1,3), (3,3) | 4 |
| Switch | 1 | (3,5) | 3 |
| Switch | 1 | (1,3) | 2 |
| Switch | 1 | (3,3) | 1 |

At an opening allow 3 for a single, 4 for a double. A charge can
always be reduced. Use the stronger price for a single at (3,5) when
available. The check includes (1,5) at the same price as (1,3).

**Drawing lemma.** With total charge \(H\) and \(c\) closing arcs
of length one, there is a fold of the whole chain with score at least
\(\lfloor H/2\rfloor-c\).

Use the [S85 moves](UNIT_SWITCH.md#the-directed-drawing-lemma) and
the [S86 induction](LONG_ENTRY.md#finite-proof-of-1), with the following
precise changes. A record has a horizontal rung with two free-ray
bits or a vertical rung with indicated lower arm, a pending list
on each arm, and a lower bound on twice the score before cap
deductions minus the charges fed so far. A state contains alternative
records for the same prefix.

* Open on the first sites for one contact with both rays clear.
  For a double one can instead use both partners in the horizontal
  or vertical opening for two. A deferred second partner is pending
  with advance 2.
* Subtract the indicated charge. At unchanged orientation append
  the new advances and the internal 2 for a double. At a switch
  retain records with no odd pending advance, skip their pending
  sites by adding the advances to the new incoming lengths, then
  append the internal 2 if present.
* Close under all moves on nonempty prefixes on both sides. The
  local center can be on either side. Use the last site of the
  prefix there. On the other side use the last alone or with any
  earlier site in the prefix. Sum the advances between sites used
  and add twice the gain of the move. This strictly reduces both
  list lengths. At a label boundary keep at most one pending
  advance per arm. Sums involving a lower bound of three or more
  can never require a move using an exact one or two.
* Take the largest balance at each key, and allow weakening of
  horizontal ray promises and balances. A successor supplying
  every record of an earlier state can use that state's continuations.
  The forward check drops balances below −10 and clips the others
  above at \(2+(v\bmod2)\) for balance \(v\). The replay reflects
  to center coordinates, uses independent move tables, retains
  weaker masks, drops below −9 and clips above 1. At a switch it
  uses only two steps as the lower bound for an even pending gap.

| Check | States with root | Closed transitions |
|---|---:|---:|
| [Forward](check_switch_ends.py) | 174 | 1,559 |
| [Independent replay](replay_switch_ends.py) | 26 | 227 |

Every noninitial state has a record of balance at least −1. The
induction is on arbitrary finite lists, since returning to a covered
state only weakens witnesses. Close as in S85. Unconsumed sites
lengthen the final arc. The only possible covalent edges among the
claimed contacts are across unit caps. Removing the padding proves
the lemma. [swing.schedule](swing.py) optimizes over the actual
moves with a larger buffer and without clipping.

## 2. Charging the switches

Select \(N\) sites X and \(L\) sites Y, of opposite index parities.
Selections can contain HH. In each parity let a cluster consist of
successive selected sites two steps apart. Use the same spaced set
\(K\) of X centers as in [S88](COUPLED_MARKS.md#2-counting-usable-bonuses),
taking the first, third and subsequent alternate sites of each X
cluster. Use the original forward order for this choice throughout.
In each reading separately group Y sites in doubles, with a singleton
first in every odd cluster. Put
\[
 a=|K|,\quad b=\#\text{Y units},\quad x=N-a,\quad y=L-b,\quad
 k=2b-L .
\]
Thus there are \(k\) Y singletons and \(y\) Y doubles in each
reading. Let \(p\) count the selected backbone adjacencies between
\(K\) and Y. Assume \(a\ge b>0\). We prove
\[
 \boxed{4aV\ \ge\ 2a(L+2b)-4b^2-4p-2a.}                       \tag{1}
\]

### Slots and base matches

First suppose \(a>b\). Use the [S86 two rows](LONG_ENTRY.md#2-grouping-separately-in-each-reading)
in opposite cyclic orders. Order the centers and Y units in each
row by their last site in that reading. A center inside a Y double
is just before it in token order. Cancel each Y unit against the
latest uncanceled X, starting after a minimum of the running sum
with X positive. The surviving centers occupy separate plain slots.
Between them end a marked slot at each Y unit, including any centers
since the preceding slot. There are \(a\) slots and \(b\) marks.

A run here means a maximal stretch of **marked slots**, which can
wrap across the seam. A run of length \(v\) contains \(v\) centers
with at least \(i\) in its first \(i\) slots, because no cancellation
straddles a surviving center. Number centers by ordinal, partners by
slot rank, both from one. A center can lie earlier than its ordinal
slot.

Align the rows at every one of the \(a\) shifts. In a singly marked
column use the partner against the opposite plain center. In a
doubly marked column of ranks \(i,j\) use the center of the smaller
ordinal against the partner of the larger rank. Try both fixed row
priorities for ties and **average** over them. Equivalently each
overlap of \(h\) marks uses the first \(h\) centers from a row
whose run starts at the overlap. This gives cyclic order. A
marked run supplies centers only on an initial overlap. Whenever
it supplies its center of ordinal \(i\), all its partners through
rank \(i\) are unused.

As in S86 a center cannot be used with the very next token when
that token is Y. They would be in the same marked slot. This
excludes a used center inside a used double or one step before
a used partner. Three steps before a used singleton is also
impossible. No other center intervenes by spacing, and an
intervening Y token would end two steps before that singleton,
contrary to singleton-first grouping. These facts prove the
base entry conditions of Section 1.

Initially credit 4 to every used double and 3 to every used
single. The only possible overcharge is **one** on a singleton
at a switch with \(d=1\). In that case the center just follows
a used Y in its row. It must be plain, because a marked center
would leave the preceding Y of its run unused. The preceding
Y therefore ends a run. Flag each run whose final Y is followed
one step later by the next plain center. Charge the loss whenever
this final Y is used and the plain center faces a singleton,
even if the list is subsequently split there.

### Insertion at common ends

Suppose two runs end at the same aligned column. Call the row
supplying the center there V, the other U. If the V run is flagged,
insert its unused final Y **site** against the next plain U center.
Both next slots are plain. The V run ends with its last center
used and its last partner unused. That partner follows the last
center in token order. Its last site is one step before the next
plain V center. The two V centers are at least four steps apart,
so the advance to the inserted Y is odd and at least three.

On U the advance is one exactly if that run is flagged. Thus
the insertion earns **two** if both are flagged and **one** otherwise.
On V the skipped plain center puts the next used X at least five
steps after the insertion, and the next Y has its ordinary entry.
On U the inserted center is plain. It cannot be immediately followed
in token order by a partner, giving the usual X-to-Y conditions.
All insertions use disjoint following doubly plain columns and
can be made together. They introduce no further loss.

### Count for one pair of runs

At every shift the two rows start with partner charge
\(2(3b+y)=2(L+2b)\). Across all shifts there are \(b^2\)
double marks. Deduct four for each. Each time the discarded
partner is a singleton we have saved one relative to this
deduction. We show that these savings and the insertions
together cover every switch loss, on average over the two
priorities.

Fix one V run of length \(v\) and one U run of length \(u\).
Here V and U are fixed row names. A loss at the plain V center
following the run requires a V flag and an opposite singleton
of rank \(j\) in U. It happens for at most one shift per \(j\).
If \(j>1\), the preceding column has ranks \(v,j-1\), and its V
partner must have been used. Thus the loss has weight at most
one for \(j\le v\), at most one half for \(j=v+1\), and zero
otherwise. This includes \(j=1\) with the first bound. Exchange
rows for the losses at the U flag.

Assign each such V loss to the comparison of the **final V
partner** at rank \(v\) with that U singleton at rank \(j\).
This comparison occurs at a possibly different shift.

* If the final V partner is a double, then for \(j<v\) the
  discarded singleton saves one. At \(j=v\) it saves one half
  on average. The only remaining costs are at most one half
  each for \(j=v,v+1\). In particular they vanish for \(v>u\),
  total at most one half for \(v=u\), and at most one for \(v<u\).
  When run ends align, V supplies the center with probability
  zero, one half or one in exactly these three cases. Its flag
  gives at least that much insertion charge.
* If the final V partner is a singleton, the comparison saves
  one whichever partner is discarded. The only comparison that
  could be charged from both rows is the pair of **two final
  singletons**, with both flags present. In that case the common
  end always supplies an insertion worth two, sufficient even
  without the saving there.

The two double-end arguments, when both apply, use disjoint
comparisons. At equal lengths their insertion payments refer
to different priorities. At unequal lengths only the shorter
run can need that payment. The two-final-singleton exception uses
neither double-end payment. Each insertion belongs to one pair
of runs. This proves the required average net charge of at least
\(2a(L+2b)-4b^2\) over all shifts.

### End costs

Split each alignment into two nested lists by the decreasing circle
correspondence of [S86](LONG_ENTRY.md#why-different-partitions-split-correctly)
on first sites in the respective row orders. Each list uses its own
copy of the original word. Only the innermost match can overlap
after expanding a double. In that case drop the match. Its charge
of four is paid by two backbone edges, since its center is between
the Y sites. A remaining unit cap costs two half contacts, paid
by its backbone edge. A fixed center and opposite partner are
matched at most once over shifts in each supplying direction for
each priority. Indeed the ordinal slot or actual plain slot
determines the shift. This bounds base end costs by \(4p\).

An insertion cannot cost an end edge. Its Y site is one step
before a skipped plain V center. The only center of \(K\) adjacent
to it is this same center, by spacing. But in U order that center
would then immediately precede the Y unit in token order, and
would have been canceled. Thus it cannot be the plain U center
used in the insertion. This argument uses the fixed \(K\) in
both readings.

Rounding loses at most one half contact per list, hence \(2a\)
half contacts per priority. The best list proves (1). For \(a=b\)
directly shift all first-row centers against all second-row partners.
The total charge is \(a(L+2b)\ge 2a(L+2b)-4b^2\) since \(L\le2b\).
The same split and end bounds apply. This finishes (1).

## 3. From the two bounds to the ratios

Use S16 for \(m\le16\). Otherwise select the first \(m\) minority
sites and \(n=m+[M>m]\) majority sites. The original optimum
satisfies \(\mathrm{OPT}\le U=m+n+1\), because every contact
needs both parities and an H has two available edges plus one if
terminal. For the surplus assertion select
\(n=\lceil5m/4\rceil+11\) majority sites and use \(U=2m+2\).
At \(m=18\) this surplus threshold is 34, already covered by
[S87](RESTORE.md).

In addition to (1) use [S88](COUPLED_MARKS.md#2-counting-usable-bonuses).
The same \(K\) and \(p\) work in both. Write \(u\) now for the total
number of backbone edges between the selections. We have
\[
 \begin{split}
 2(a+b)V&\ge NL+2ab-(a+b)-2u+B(p),\\
 p&\le L,\qquad u\le\min(p+2x,N+2y),\\
 B(p)&=h(\lfloor p/2\rfloor)+h(\lceil p/2\rceil),\qquad
 h(v)=(v-x)_+(v-3)_+,\\
 B(p)&\ge 4(p-2x-6)_+ .                                      \tag{2}
 \end{split}
\]
The last line follows directly from \(h(v)\ge4(v-x-3)\) as in S88.
Equation (2) works also for \(a<b\).

### The finite calculation

For \(17\le m<256\) take all possible double counts and choose names
so that \(a\ge b\), using the smaller site count as X at equality.
Let \(t\) be one less than the ceiling of the largest requested
ordinary score using \(U\), or \(\lfloor(3m+2)/4\rfloor\) in the
surplus case. Under \(V\le t\), (1) implies
\[
 \max\left(0,\left\lceil\frac{2a(L+2b)-4b^2-2a-4at}{4}\right\rceil\right)
 \le p\le L .
\]
For every integer in this interval verify
\[
       NL+2ab-(2t+1)(a+b)+B(p)>2\min(p+2x,N+2y),
\]
contradicting (2). A comparison at \(p=L\) with zero bonus
can exclude the entire interval.

[The first check](check_switch_counts.py) uses the exact integer
square root to take the floor of the irrational target. It tries
both naming orders where possible and visits 2,153,806 ordinary
and 1,868,783 surplus inventories, testing 360,983 residual
incidence counts. [The second](replay_switch_counts.py) iterates
over the two unit counts and uses the slightly larger rational
coefficient 345492/1000000. It checks all splits of each remaining
\(p\) up to exchange of directions, with 4,694,074 inventories
and 12,250,390 split counts.

### Why the square root occurs

First ignore end costs, normalize counts by \(m\), and take
\(N=L=1,\ s=2b\). The two comparison scores per \(m\) are
\[
        \frac{1+as}{2a+s},\qquad
        \frac{1+s}{2}-\frac{s^2}{4a}.
\]
At \(s=1\) they meet at \(a=(1+\sqrt5)/4\), with common
value \((5-\sqrt5)/4\). The following calculation shows that
larger \(s\) is harmless and includes the end costs and integer
rounding.

### All sizes from 256 on

Divide counts by \(m\), reusing their symbols, and let \(z=1/m\),
\(s=2b=L+k\). For the ordinary result name X so \(a\ge b\)
and set
\[
 q=(5-\sqrt5)/2,\quad
 N=1+iz,\quad L=1+jz,\quad
 R=q(N+L+z)/4-3z/2,\quad t=2R+z,
\]
where \((i,j)=(0,0),(1,0),(0,1)\). Here \(R\) is the requested
score per \(m\). For surplus take the majority as X regardless
of unit counts, so
\[
 5/4+11z\le N\le 5/4+12z,\qquad L=1,\qquad
 R=3/4+z/2,\qquad t=3/2+2z .
\]
It suffices to beat \(mR\) strictly since an integer below
\(3(m+1)/4\) is at most \(3m/4+1/2\).

Put \(\delta=4z(p-2x-6z)_+\). For (2) the normalized end and
bonus term in twice the inequality satisfies
\[
             -4zu+2B_{\rm norm}\ \ge\ -(16x+24z)z+\delta ,
\]
where \(B_{\rm norm}\) is the original bonus divided by \(m^2\).
Indeed substitute \(u\le p+2x\) and use the last line of (2)
above \(p=2x+6z\). In (1) the incidence cost \(4zp\) is at
most \((8x+24z)z+\delta\). Thus with
\[
 \begin{aligned}
 P&=2NL-(16N+24z)z-ts,& D&=t-s-8z,\\
 E&=L+s-t+4z,& F&=s^2+(8N+24z)z,
 \end{aligned}
\]
it suffices that
\[
               P-2Da+\delta>0\quad\text{or}\quad
               2Ea-F-\delta>0.                               \tag{3}
\]
Only the first comparison is used if \(a<b\).

For \(0<z\le1/256\), we have \(E>0,\ E\ge D\) from \(s\ge L\)
and \(t\le q\) in the ordinary case or \(t=3/2+2z\) for surplus.
Also
\[
 P-sD=(s-t+4z)^2+2NL-(16N+24z)z-(t-4z)^2>0.
\]
In the ordinary case the constant after the square is at least
\(2-(16\cdot257/256+24/256)/256-(1.382)^2>0\).
In surplus replace 2 by 2.5, \(257/256\) by \(5/4+12/256\)
and 1.382 by 1.5 for another positive lower bound.

If \(a\ge b\) and \(D\le0\), the first comparison is positive
already at \(a=b\). If \(a<b\) and \(D\ge0\), the same argument
uses \(2a<s\). In the remaining surplus case \(a<b,\ D<0\),
we have \(2a\ge N\). Then
\[
 P-2Da\ge P-DN=(2-t+s-8z)N-ts-24z^2 .
\]
Its coefficient of \(s\) is \(N-t<0\), so substitute \(s=2\).
The result is at least
\((5/2-10/256)(5/4)-3-4/256-24/256^2>0\).

It remains to handle \(a\ge b,\ D>0\). Multiply the two differences
in (3) by \(E,D\) and add. The result is
\[
                     PE-DF+(E-D)\delta .
\]
For surplus, \(PE-DF\) is increasing in \(N\), since its slope
is \((2L-16z)E-8zD>0\). Set \(N=5/4+11z\) there.

For completeness the expansion \(PE-DF=C_0+C_1 k+C_2 k^2+k^3\)
is given below. Each tuple lists coefficients in **ascending**
powers of \(z\). Use \(q^2=5q-5\).

| Case | \(C_0\) | \(C_1\) | \(C_2\) |
|---|---|---|---|
| 0,0 | \((0,5q/2-3,(5q-117)/4,96)\) | \((0,13-11q/2,(43-11q)/4)\) | \((3-2q,12-q)\) |
| 1,0 | \((0,3q-4,11q-45,80+8q)\) | \((0,10-3q,-1-3q)\) | \((3-2q,12-2q)\) |
| 0,1 | \((0,2q-2,-20-4q,94-6q)\) | \((0,16-8q,36-8q)\) | \((3-2q,15-2q)\) |
| Surplus | \((0,3,-96,272)\) | \((1/4,18,-92)\) | \((0,4)\) |

All three coefficients are positive for \(0<z\le1/256\).
For instance in case 1,0 use \(1.381<q<1.382\) to bound
\(C_0/z\) below by \(0.143-30/256>0\). The other rows follow
by the same endpoint substitutions, dropping positive higher
terms. [The coefficient check](check_switch_counts.py) also
verifies these signs by exact arithmetic. This proves (3).

For \(m\ge256\), \(U\ge513\) and \((5-\sqrt5)/8-3/(2U)\)
exceeds both \(47/140\) and \(17/50\). For \(m\ge1526\)
use \(U\ge3053\) and \(\sqrt5<2.236068\) to obtain at least
\(69/200\). Together with the finite ranges this proves the theorem.

## 4. Construction and checks

[switch_ends.py](switch_ends.py) uses the S87 slot constructor
on the fixed \(K\), with a flag at every marked end just before
a plain center at distance one. It tries every shift and both
priorities, splits as in S87 and records the best net score.
It takes the better of this plan and the two S88 readings. For
surplus it also tests both choices of X for the symmetric comparison.
The work is quadratic in the selected count plus linear input and
output time. The combined solver keeps the earlier results. Its
early returns already supply three eighths and S87 supplies the
one small surplus case excluded above.

[The adversarial audit](audit_switch_ends.py) checks all 258,064
pairs of marked runs of lengths one through seven with arbitrary
types and flags. For 1,727 pairs the switch charges exceed the
comparison savings alone. It also reconstructs the slots by
cyclic deletion, checks the actual orders, prices, end losses and
sums over 18,664 alignments and 3,310 insertions, and checks
28,249 distinct noncovalent claims across 19,166 drawings. The full solver passed the exact comparison on all 65,520 words
of lengths 4 through 15. The smallest observed positive-optimum
ratio was 1/2. Those tests supplement the proof for arbitrary lengths. Formal verification
and external review remain pending.

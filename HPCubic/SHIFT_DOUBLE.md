# Moving a double branch for a 39.8% cubic HP guarantee

**Theorem.** For every finite linear HP word on the six-neighbor
simple cubic lattice, [portfolio.certified](portfolio.py) returns
an injective unit-step walk in polynomial time with at least
\[
                     \frac{199}{500}\,\mathrm{OPT}
\]
nonconsecutive nearest-neighbor HH contacts. There is no additive
loss. For k the smaller number of H's on odd and even indices, the
linear-time geometric construction alone earns at least
\(1.5921k-2427\) contacts. The fixed exact fallback is impractical.
The [closed Lean theorem](Lean/CubicHP/Verified.lean) proves the
polynomial-time all-word guarantee for the mathematical algorithm.
See [verification and scope](Lean/README.md) for the precise model
and the separate comparisons with the Python implementation.

Use **every.SHIFT_WINDOW** of [every.py](every.py) with near and
protect, and the four circular tables of [ROW_BANDS](ROW_BANDS.md)
in both directions. Take the better actual walk. The portfolio also
retains the earlier candidates. The new mixed candidate uses its
own meeting and the 228-site threshold. It trades some single branches
for more profitable doubles. All comparisons below use this candidate
throughout, even on pieces where the older candidate could do better.

## 1. A geometric choice at the point of collision

Use the marker lists, blocks of four, two tracks per list, and
ordinary intervals of [EVERY](EVERY.md). Call a rank the index of a
marker on its list, starting at zero. Each list after clipping has
\(2n\) markers where \(n=4\ell\), split into two tracks of n each.
A branch begins at a marker and ends at the next marker on its
track. A direct credit uses an ordinary interval. Active branches
on a track have starting indices separated by at least two, after
the usual boundary repairs. All doubles begin at rank two modulo
four. In this construction every single outside rank two modulo
four has a gross credit of at most **eight** contacts.

Recall a double of [TURN_CONTACTS](TURN_CONTACTS.md). In local track
coordinates at index i, before changing orientation, its start is
\((i,i,0)\), its last corner is \(X=(i,i+1,0)\), and it ends at
\((i+1,i+1,0)\). The strip has local endpoints \((0,0,0),(0,0,1)\)
and an unused upward ray above the second. The standard embedding is
\((x,y,z)\mapsto(i-1-y,i+2+x,z-1)\), interchanging x and y
first on the descending track.

**Displacement lemma.** If the two preceding intervals on the track
are ordinary, we may move the exterior of this double back by one
rank, subject to the opposing-track check below. No timing or
contact credit is lost.

Indeed, retain the entrance through \(L=(i-1,i+1,-1)\), the
penultimate vertex before the strip in [BRANCHES](BRANCHES.md).
Use instead
\[
              (x,y,z)\longmapsto(i-2-y,i+1+x,z-1)
\]
with the same interchange on descent. One step from L still reaches
the start. The strip now ends at \(Y=(i-2,i+1,0)\).
For the old exit length \(3+2d\), exit by the polyline
\[
     Y,\ (i-2,i+1,d),\ (i-1,i+1,d),\ (i-1,i+1,0),\ X,\ (i+1,i+1,0).
\]
Use unit steps and suppress zero segments. The entrance and exit
share the projection \((i-1,i+1)\) only at disjoint heights, at
most \(-1\) and at least zero respectively. The strip has coordinate
difference at most \(-3\), since its local \(x+y\ge0\). The free
exit ray, center, corner and their private rays work as before.
All strip contacts and any contact of X with the start are preserved.

Every exterior point of difference at most \(-2\), including the
connector at L, has sum of its first two coordinates in
\([2i-2,2i+1]\) on ascent and \([2i-3,2i]\) before the descending
map on descent. This follows from \(-1\le x-y\le2\) in the local
strip. The remaining points are on private ordinary projections.
The bounds \(x\le n-2,\ y\ge1\) on the excursions still hold
before and after the descending map, using \(2\le i\le n-2\)
and the local strip bounds \(x\ge0,\ y\ge-1\). Hence the turns,
side exchange and closure of BRANCHES are unaffected. On the
same track the moved exterior has the sum interval of a branch
at \(i-1\). No earlier branch starts later than \(i-3\), and
a later one starts no earlier than \(i+2\). Two moved doubles
on one track were at least four ranks apart.

**Opposite track.** Now let i be the index on the full list. Put
\(m=2n-2-i\), a multiple of four. By the sum intervals of EVERY,
the only possible conflicts with an unmoved double occur at
\(m-1,m,m+1\) on the other list, restricted to the opposing track.
All are singles when present. If there is at most one, leave the
double in place and replace that single by an ordinary interval.
If there are two, they must be at \(m-1,m+1\). When both preceding
intervals of the double are ordinary, move it as above. Its possible
conflicts now occur at \(m,m+1,m+2\). The single at \(m+1\)
excludes the other two by separation. Remove just this single and
retain the one at \(m-1\). Without two preceding ordinary intervals,
keep the original rule and remove both.

These repairs work simultaneously. The original conflict triples
on one opposing track are disjoint. A double that moves had both
odd singles opposite, excluding any opposing double at distance two
in spatial rank. The next possible opposing double is at distance
at least six, since the two sets of double ranks in spatial order
are 0 and 2 modulo four. Even if both move, their exterior intervals
remain disjoint. At the ends a move is made only when both odd
starts exist on the opposing track. Replacing a single by an ordinary
interval introduces no exterior points. Thus a double with two
reserves costs **at most eight** opposing contacts. Every other
double costs at most sixteen.

## 2. Scheduling the branches

Keep the two balanced readings, shortest nonnegative suffix
partition with weights \(+5,-3\), signed entries, loans, and
prices of [AFTER](AFTER.md). A site is a primary H. Its entry
counts the secondary H's following it until the next site or the
end. Work with actual physical times. A mark is an entry of size
at least three. On the original pieces, each nonempty entry of
size y earns \(\min(y,2)\), plus \(2/3\) if it is marked, follows
at least two consecutive primary sites and the preceding nonempty
entry on this reading is absent or is not a singleton. Let \(Y_c\)
sum these prices on the piece, a count its secondaries and l count
its sites including any loan.

For fewer than 228 original sites use the signed optimizer of
[LOCAL_PREFIX](LOCAL_PREFIX.md) with the following changes.

* At rank zero modulo four allow the same menu as at odd ranks.
  In particular plain and tipped singles have size at most four
  and the longer odd-contact arms starting at nine contacts are
  allowed only at rank two. All coupled, boosted, five-contact,
  seven-contact and timed octet offers remain available.
* Keep the old rank-two double with one ordinary reserve. Also
  allow two consecutive ordinary reserves immediately before the
  same start. With q omitted sites after the start and \(h+2\)
  of these sites preceding \(h+4\) secondary witnesses before
  the next marker, TURN_CONTACTS gives \(3h\) gross contacts.
  The two net payments in doubled units, besides ordinary direct
  credits, are respectively
  \[
                   6h-32-3q,\qquad 6h-16-3q .                  \tag{1}
  \]
  The additional move consumes both reserves in its own input.
  It emits three markers, starting at rank zero modulo four.
  The two reserves stay in the very block of the double through
  clipping. A middle-turn change makes both predecessors ordinary
  as well.

Take only positive branch payments. The extra pointer in
[every.optimize](every.py) maximizes h at each endpoint, since
using the first primary and last secondary witnesses tests feasibility
and an endpoint extension preserves feasibility. The ordinary moves
and both offers include their own direct credits. In fact on a small
piece a positive one-reserve double can always be improved. It has
\(q\ge h+2,\ h\ge13\). Move its start forward by four sites, leave
the preceding sites ordinary, and use \(h-4,q-4\) in the second
offer. The remaining witnesses suffice and the payment increases
by four. Keeping the old offer simplifies comparisons. Large prescribed
pieces keep their original one-reserve action and fee.

## 3. Uniform rectangles and a phase restriction

For nonnegative integer t let I and J have the following values.

| t | \(I(t)\) | \(J(t)\) |
|---|---:|---:|
| 0 | 2 | 2 |
| 1 | 3 | 3 |
| 2, 3 | 3 | 4 |
| 4 | 4 | 5 |
| 5 through 17 | \(t+3\) | \(t+3\) |
| 18, 19 | \(t+2\) | 20 |
| at least 20 | \(\lfloor(t+28)/3\rfloor+6\) | \(I(t)-2\) |

More than I available sites followed by more than J secondary H's
permit payment greater than t in every incoming phase. Both columns
are nondecreasing. Through four this follows from the previous
short offers. For 5 through 17 take the last \(I+1\) sites, numbered
from zero, and the rank-two start at a position from one to four.
The omission count q ranges from \(t-1\) to \(t+2\).
For the first two counts the long single on \(q+3\) secondaries
pays \(q+2\), and for the last two the tip on \(q+2\) pays q.

For 18 and 19 the same choice gives q from \(t-2\) through \(t+1\).
For \(q=t-2\) there are four sites before the start, so use the
second double of (1) with \(h=q-2\), paying \(3q-28>t\).
For the other q use the better of the long single, tip and the
two-reserve double where available. Explicitly at \(t=18\) the
remaining q are 17, 18, 19 with payments 19, 20, 19 by singles.
At \(t=19\) use the long single for 18, the two-reserve double
with \(h=17\) for 19, and in the phase giving 20 advance the
start by four to position five. Then \(q=16,\ h=14\) in the
two-reserve double gives 20.

From 20 onward put \(q_0=I(t)-5\). Choose the rank-two start
among positions two through five. Then
\(q_0\le q\le q_0+3\) and \(J+1=q_0+4\). Take
\(h=\min(q-2,q_0)\). At the first three omission counts the
payment is \(3q-28>t\). At the last it is \(3q_0-25>t\).
All offers extend to supplies spread over e additional sites at
extra omission cost at most \(3e\). Use the rectangle at budget
\(t+3e\) and stop at the last nonempty supply. Long singles of
size through 28 with positive payment never need more than 37
omissions, as in LOCAL_PREFIX. The double has no omission cap.

**Three consecutive marks.** Write \(b_j,y_j,v_j\) for the site
position, secondary count and optimal signed doubled payment
through the jth mark in the actual incoming phase. Write
\(E_j=\sum_{i=1}^j3(y_i-p_i)\) for the excess over the original
prices of the marks, and \(R_j\) for the number of gaps of size
at least two, counting from position zero. Then
\[
 b_3-b_2=b_2-b_1=1,\quad v_3=6
                  \quad\Longrightarrow\quad E_3\le57.            \tag{2}
\]
Indeed, if \(E_3\ge58\), the AFTER prefix capacity
\(E_3+18+2R_3\le3\lfloor5b_3/3\rfloor\) gives \(b_3\ge16\).
Hence \(b_1\ge14\), and all three lengths are at most nine
by the rectangle at six. For any length nine, if an omission
count of 5, 6 or 7 gives a rank-two start, take respectively a
long single, long single or tip. The payments 7, 8 and 7 are
all impossible. This test starts **from the beginning**, making
every site before the chosen start ordinary. The rank is therefore
the incoming phase plus \(b_i-1-q\) modulo four. Only one residue
of \(b_i\) can fail all three tests. The three consecutive positions
have distinct residues, so their total length is at most
\(9+8+8=25\). Even paying only two per mark gives \(E_3\le57\),
a contradiction.

## 4. The mixed inequality

We prove for each piece of doubled payment v that
\[
                v>0 \quad\Longrightarrow\quad
                 3(a-Y_c)+1\le10v.                              \tag{3}
\]
Without a mark the prices already sum to a. With a mark the
proper suffix arguments of LOCAL_PREFIX Section 3 apply, including
the loan from the preceding piece. For \(l\ge228\) the old offer
gives \(D_+(l)=6\lfloor5l/8\rfloor-3l-53\).
The minimum of \(10D_+(l)-3\lfloor5l/3\rfloor-1\) for l from
228 through 243 is zero, and adding 16 increases it by at least
\(120-81>0\).

For smaller l use the final double with q omissions and the last
\(q+2\) sites. The last \(q+2\) retained letters give at least
\(m_q=\lfloor5(q+2)/8\rfloor+1\) secondary witnesses with at
least that many of those sites before them. Use \(h=m_q-4\)
when the payment is positive. If \(q\le l-3\), the site immediately
before the usual reserve is available as a second reserve.
The starting rank fixes one residue of q, independent of which
fee is applied. Thus a uniform payment is
\[
 B(l)=\min_{d\bmod4}\max\bigl(\{0\}\cup
 \{6(m_q-4)-3q-16-16[q=l-2]:
                 1\le q\le l-2,\ q\equiv d\bmod4\}\bigr).
\]
On \(191\le l\le227\) the least
\(10B(l)-3\lfloor5l/3\rfloor-1\) is 115. This proves (3)
in both large ranges.

If (3) fails at \(l\le190\), the capacity and excess bounds of
[AFTER](AFTER.md) give at most 316 secondaries, at most 105 marks
and \(v\le94\). Indeed \(E_n\ge10v\) at the final mark n, and
\(E_n\le3(316-2)\). Since \(R_n\ge1\), for every \(j\le n\)
we have \(10v+2\le3(\lfloor5l/3\rfloor-2j)\). Define
\[
 c_j(l)=\left\lfloor\frac{3(\lfloor5l/3\rfloor-2j)-2}{10}\right\rfloor,
 \quad C_j=\max\bigl(\{0\}\cup
 \{c_j(l):1\le l\le190,\ \max(B(l),D(l))\le c_j(l)\}\bigr)
\]
where \(D(l)\) is the old even whole-piece payment of AFTER,
dominated by the first double in (1). Hence \(v_j\le v\le C_j\le68\).

Use the three-score induction of LOCAL_PREFIX Sections 2–3 with
these ceilings, the rectangle table of Section 3, and (2).
All other hypotheses hold. The short coupled and skipped offers
are available at every rank. A prefix optimizer may leave further
sites ordinary. The extra offer has both reserves within its own
input, hence any uniform rectangle still applies after any earlier
optimum. In particular we never assume a free reserve from an
already optimized prefix for the cheaper double. The zero-score
argument of AFTER needs only the one-level tip. The earlier tests
on a pool, on individual targets and at the first crossing use
only the stated rectangle implications and price capacities.

[sharp_bound.cpp](sharp_bound.cpp) with **-DSHIFT_DOUBLE** keeps
the last three scores and latest site gap capped at four. It
maximizes the upper excess bound over the incoming transitions,
keeping also the two conditional last-target bounds and minimum
wide-gap count from LOCAL_PREFIX. [sharp_audit.hpp](sharp_audit.hpp)
enumerates the transitions separately, challenging the first excluded
excess and the claimed minimum count. For (2) it tests whether
the required length would exceed 25 once all three positions
are at least ten. The audit also enumerates the rank choices in
each rectangle and the keep counts for each suffix. There are
1,267,776 source states and **68,146,759 transitions** checked
in both calculations. Here are the resulting upper bounds on
\(E_j\) at \(v_j=0,\ldots,68\).

~~~text
  1   8  16  22  28  43  58  69  78  87  96 108
116 125 136 145 156 165 174 185 196 207 216 227
238 247 256 265 274 285 293 302 312 321 332 340
344 351 359 365 371 380 380 383 390 390 397 403
401 394 403 396 401 408 386 375 381 366 372 376
357 339 347 306 307 310 242 175 181
~~~

The bound 58 at six includes histories other than (2).
At positive scores the largest \((E_j+1)/v_j\) is 10, at seven.
At zero the excess is at most one. Applying these bounds at n
and using \(v\ge v_n,\ v>0\) contradicts failure, proving (3).

## 5. Completing the all-word bound

The marker and clip accounting of [TAPER_BOUND Section 2](TAPER_BOUND.md)
and LOCAL_PREFIX Section 4 remains valid, with the following checks.

* The first site of each original chunk survives even with a loan.
  Each loses at most \(b-1\le3a/5\) of its b original sites.
  Each side has at least as many primary as secondary H's, so retains
  at least two fifths of its primary count. Both scans have the same
  update bound as before the change of menu, since they use at most
  227 net markers on a small chunk and at most five on a large one.
  Thus for \(k\ge11000\) the near crossing has discrepancy at most
  114 and smaller count at least \(k/5-114\ge2086\).
* The cheaper double in (1) has \(q\ge h+2\), so positivity
  implies \(h\ge8\). It still uses at least **twelve** secondary
  witnesses, exactly what is needed to exclude doubles from blocks
  with fewer than twelve. Protect \(h\ge18\), using at least 22
  secondary witnesses. The per-side priority and protection counts
  are unchanged. An unprotected double earns at most 51 contacts.
  The older double is still offered at the same endpoint, so the
  rank-two single bound of 62 and unprotected block bound of 94
  still hold. For \(r\ge32\) a single of size r loses to the
  old double with \(h=r-3\), since \(6r-50>4r\).
* The dummy may cost one secondary, and the middle turn may use
  three primaries of a protected branch. The corresponding shortening
  costs of three and at most nine contacts remain valid since even
  the smallest positive double permits a dummy shortening. Both
  reserves for the cheaper fee precede the start within the block.
  The Section 1 displacement is chosen **after** the turn and
  boundary repairs. A changed ordinary direct credit is charged
  at the same boundary as before.

The mixed loss is consequently bounded by
\[
        34\cdot22+2\cdot94+8\cdot62+46\cdot16+24+6+6+220=2424.
\]
As in AFTER, a zero-payment piece has excess at most one third,
and a loan rules out positive excess at zero payment. A positive
piece can pay that third on the next stretch by (3). Allow one
unmatched third on each reading. With \(Y=\sum_cY_c\), meeting
height \(d\ge0\) and total doubled payment \(v_*\), we get
\[
 \begin{aligned}
 k-d &\le Y+10v_*/3+2/3,\\
 V_M &\ge 3(k+d)/2+v_*/2-2424
       \ge 3k/2+\tfrac3{20}(k-Y-2/3)-2424 .
 \end{aligned}
\]

Apply [TAPER_BOUND Section 3](TAPER_BOUND.md) at
\(\tau=921/10000,\ z=1/24,\ x=1/12\) with
\(D=1-20\tau/3=193/500\). If the provisional circular gain
reaches \(\tau k\), the circular walk earns at least
\((3/2+\tau)k-232\). At \(0<k<11000\) its basic bound
\(3k/2-232\) already suffices. Otherwise the three ranges of the
balancing parameter give \(Y\le18+C_i k\) as follows.

| Range | \(C_i\) | \(D-C_i\) |
|---|---:|---:|
| \([0,z]\) | \(960\tau/233\) | \(761/116500\) |
| \([z,x]\) | \(48(19\tau-z)/216\) | \(863/135000\) |
| \([x,\tau]\) | \((3\tau-x)/(6x)\) | \(1/15000\) |

The circular graph certificates, prices and deletions are unchanged.
The tile inequalities are checked at both endpoints for the new
slope, and \(5(1/2+\tau)/(1/2-\tau)^2<2(1/6-\tau)/x^2\)
still bounds the derivative as required. All margins are positive
and \(3(18+2/3)/20<3\). Thus the better walk yields at least
\[
                         1.5921k-2427 .
\]
The extra branch pointer and the collision pass preserve the linear
time and space bounds for the geometric construction since piece
optimization is bounded by a fixed threshold.

Finally \(\mathrm{OPT}\le4k+2\) by index parity, allowing the
two chain ends a fifth noncovalent neighbor. Put \(r=199/500\).
For \(k\ge25000000\) the surplus
\((1.5921-4r)k=k/10000\ge2500>2427+2r\).
At zero k every walk is optimal. Otherwise below the cutoff accept
a score reaching \(r(4k+2)\), or use the exact bounded-minority
algorithm of [SMALL](SMALL.md). Its running time is polynomial
in word length at a fixed cutoff. This removes the additive loss.

## 6. Reproduction

Run **python3 -B check_shift_double.py** in HPCubic with assertions
and Clang C++17. The option **--quick** skips only the finite
induction. Run **python3 -B check_turn_contacts.py** for the
underlying strip and the unshifted turn templates. The graph
certificates remain those of ROW_BANDS.

The test suite exercises 286,225 pairs of twelve-marker track
layouts, including simultaneous moves, and 40 forced complete
walks with 220 actual displacements. It checks 3,840 shifted
drawings, including 1,476 tight examples. A separate optimizer
enumerating the split between the witness lists and remembering
the preceding ordinary interval agreed on 256 signed inputs with
phase. The checks on actual prefix optima include 3,052 signed
prefixes and 16,488 recent-prefix comparisons. A 95,362-letter
word with 320 planned doubles gave an injective walk with 54,357
contacts. Other checks include 21 threshold walks, 60 further
mixed walks, 5,760 circular rows, 76,112 tile drawings and all 255
words through length seven against exhaustive optima. These are
regression checks. The unbounded conclusion uses the placement
argument, (3), the circular comparison and the fixed cutoff.

## 7. What limits this proof

Suppose the last circular comparison and the same mixed price
are kept. Its strict margin requires \(K<7/(4\tau)-9\), and
absorbing a constant loss by slope needs \(\tau>4r-3/2\).
For 39.9% this requires \(K<9.22917\), and for 40% it requires
\(K<8.5\). For orientation, **36 of the 68** positive payment
columns above have \((E_{\rm bound}+1)/v\) at least the limiting
39.9% threshold, and **45 of 68** are at least 8.5. These are
upper estimates in a relaxation. They are neither examples of
words attaining the estimates nor a lower bound on the difficulty
of the problem. Changing K also requires recomputing the ceilings
and the large-piece bounds.

One possible tightening uses the defining shortest suffix.
If the full original chunk has weight \(w=5b-3a\), every nonempty
proper prefix before a loan has weight **strictly larger** than w,
as its complement is a shorter suffix of negative weight. The
current capacity test uses only nonnegativity. For instance,
three sites with five secondaries can be the whole chunk but
cannot be a proper prefix.

An exploratory sensitivity check gave little encouragement for
using just this extra inequality. In a temporary copy of the
three-score step, replace all eight site capacity expressions
\(\lfloor5b/3\rfloor\) by \(\lfloor(5b-\delta)/3\rfloor\),
fix the payment limit at 28 and stop at 47 marks. Examine the
direct bounds before replay. At \(\delta=1\) the maximum ratio
was still 10 at seven. Even at \(\delta=5\) it was \(69/7\)
at seven. This deliberately assumes the extra restriction at
**every** mark, including final marks where it need not hold.
It is a diagnostic only and is excluded from the proof.

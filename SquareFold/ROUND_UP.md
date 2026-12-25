# Rounding a weighted matching up on the square lattice

Let a finite linear HP word have no consecutive H's, and let the
H's of one index parity X be spaced at least four indices apart.
The H's of the other parity Y have arbitrary spacings. Write
\(x,y\) for the counts and \(m=\min(x,y)\).

**Theorem.** [The polynomial solver](solve.py) always draws at least
\(\lceil3m/4\rceil\) nonconsecutive H–H contacts. In particular
it attains at least \(3\,\mathrm{OPT}/8\) with both ends free in
each of the following cases.

* \(x=y\), with no restriction on endpoints.
* \(m\equiv3\bmod4\), with arbitrary counts.
* \(x>y=m\) and \(x-y\ge1+(m\bmod4)\).
* \(y>x=m\) and \((y-x)^2\ge3m\).

Also the degree bound \(U\le2m\) always suffices. The first two
cases remove the last balanced residue and a whole residue of
unequal counts in [S41](CLOSING.md). The proof includes two finite
inductions with independent implementations. It leaves open the
unrestricted theorem.

## A quantitative statement for arbitrary words

More generally, keep all Y's and choose X's greedily spaced at
least four and nonadjacent to Y, as in [S51](CHANGES.md).
In this section only, \(x,y\) are the **selected** counts. Every
physical index, including all unselected H's, is kept in the fold.

Within each maximal cluster of Y sites two steps apart, pair
consecutive sites greedily from the beginning. A pair gives an
S unit, an unpaired site an L unit. Write
\[
  s=\#S,\quad \ell=\#L,\quad y=2s+\ell,\quad
  A=x,\quad B=s+\ell,\quad P=A-B.
\]
Match X sites to units in nested order on the token circle.
Use **half-contact units** for all matching weights, so S is worth
four and L three. Let \(H\) be the maximum total weight.

Suppose \(A>B>0\). Use the recovery count \(E\) of
[S47](RECOVER.md) and mixed-rank credit \(M\) of [S50](RANKS.md).
Define
\[
   Q=2A(4B-\ell)-4B^2+\ell^2 .
\]
For the actual integer contact score \(V\) of the weighted candidate
we prove
\[
                  A(4V+1)\ \ge\ Q+M+2E-P .                     \tag{1}
\]
In particular it suffices for any desired integer score \(G\) that
\[
                       Q+M+2E-P>A(4G-3).                        \tag{2}
\]
Take \(G=\lceil3U/8\rceil\) for the original degree bound. The
earlier weighted estimate with downward rounding only required
a comparison of \(Q+M+3E\) to \(A(4G-2)\). Both tests remain
available. The new test is especially useful when \(E+P<A\).

There are two ingredients. Better choices at a single center let
us round **up** in almost every type of matching. We then bound
the number of circular alignments for which the other type could
be needed.

## The two drawing lemmas

Use the inward blocks of [S40](FLOOR.md). Within each block all
centers are on the same arm. The partners on the other arm consist
of whole S and L units, read in order. Deletions do not join two
different two-step clusters. Each remaining cluster has at most
one L, and its length determines the counts of L and S. In each
reading we may put the lone Y first in an odd cluster, since we
can reassign sites within the block.

**Lemma 1 (a switch).** For every matched plan with at least two
blocks and weight \(h\), one of its two readings gives at least
\(\lceil h/2\rceil\) contacts.

**Lemma 2 (an extra L).** Suppose one arc supplies \(q\) centers
and the complementary arc supplies \(q+1\) units including an even
positive number of L's. If the units weigh \(w\), the one-block
drawing gives at least \((w-2)/2\) contacts.

The second lemma is used when an odd matching of weight \(h\)
can include one more L on its partner arm. Then \(w=h+3\), so
the score is at least \((h+1)/2\).

### Moves and finite proof

Use the [S40 positions and moves](FLOOR.md#available-moves),
including the ordinary lower opening and the final cap. Add the
following option to the choices of partners at one X. Consume
three successive Y's of a block, and draw a double to the last
Y and **either** of the first two. The first advance and the gap
between scoring partners are the actual sums over skipped sites.
Thus skipping the first Y makes a switch advance at least five
or an ordinary advance at least four. Skipping the middle Y makes
the gap to the last Y at least four. These are ordinary doubles
at their new lengths. Their path and clearance proofs are exactly
those in [S39](PRICED.md#drawing-rules) and [S36](PIVOT.md#transition-rules).
Every physical residue is drawn. As before, one pending Y may
be passed over on leaving a block.

Here are the full changes to the [finite induction](FLOOR.md#first-finite-induction-one-block).
The state records, orientation conventions, charges, initial
conditions and the interpretation of every output entry are those
of S40. Recall the record \((f,i,g,z)\), with interface \(f\),
\(i\) pending X's, list \(g\) of pending Y gaps and lower bound
\(z\) on twice the number of contacts less all charges read.
Starting at each of N, C, V, O, feed one X and either L (one Y,
charge three) or S (two Y's, charge four). A continuation T
within a cluster is an S with both gaps two. Take the closure
of available moves, including the new three-Y option. For every
remaining number of X's the preceding level has already been
processed, since a move uses exactly one X. Retain
\[
            i\le1,\qquad |g|\le2+i,\qquad z\ge-4-4i.
\]
Cap entries at \(2+(z\bmod2)\). These operations only discard or
weaken attainable guarantees. At a block boundary require \(i=0\)
and \(|g|\le1\), with the S40 output convention N, C, or V.
The state set is finite, and equal states have identical future
updates. There is no length cutoff.

For Lemma 1 use the forward and reversed block matrices, then
the two vectors of [S40's second induction](FLOOR.md#second-finite-induction-a-list-of-blocks).
From forward start O and reverse terminal values zero, append a
block to the forward word and prepend its reversed block to the
reverse word. Keep gains capped at four and discard gains below
minus six. At every step **after the first block**, require the
better of the forward terminal maximum and reverse O entry to be
at least zero. Integral scores give the claimed ceiling.

For Lemma 2 start at O and distinguish three cases in addition
to the records. There have been zero, odd, or positive even many
odd clusters. Only at the **first** odd cluster feed its initial
L with no X and charge one instead of three. Append its actual
gap to the pending list, deferring moves until the next feed.
This supplies exactly \(q\) centers in total and reduces the
total charge by two. At every completed cluster in the positive
even case the largest permitted terminal value is at least zero.
To cover unbounded cluster lengths, after starting with one or
two Y's successively append T until a state repeats. Each new
cluster starts from every previously reached boundary state.
Each record still represents a possible partial drawing, including
when the reduced L is pending. This proves the assertion.

| Finite calculation | Python | C++ |
|---|---:|---:|
| Raw block states | 4,405 | 4,405 |
| Distinct matrices | 65 | 65 |
| Possible forward and reverse matrix pairs | 215 | 215 |
| Matrix pairs used in the second induction | 9 | 215 |
| Vector states | 299 | 740 |
| Transitions checked | 2,691 | 159,100 |
| Least balance from two blocks onward | 0 | 0 |
| Lemma 2 states | 499 | 499 |
| Lemma 2 cluster extensions | 3,014 | 3,014 |

[The Python verifier](check_round_up.py) minimizes the block
automaton by partition refinement, passes through the reverse
arrows, and discards pairs dominated entrywise by weaker ones.
[The independent C++ replay](audit_round_up.cpp) recursively tries
the skipped indices, retains the raw states and precomposes
reverse vectors for all initial states. It keeps all pairs. In
both programs the two directions are joined only after processing
the *same* sequence of clusters in opposite orders.

## Counting the shifts that could need rounding down

We always have \(2V\ge H-1\) by S40. If \(2V\ge H\) then (1)
already follows from \(2AH\ge Q+3E+M\) by S50. Otherwise
\(H=2V+1\) is odd. By Lemma 1 **every** maximum matching has
a single block, provided we try a maximum with a switch whenever
one exists. The algorithm below does that.

Such a matching takes \(q\) centers on one arc and \(q\) units
on the other. It uses an odd number of L's since \(H\) is odd.
If any unit on its partner arc is unused, it cannot be S, since
replacing a chosen L with that S and re-pairing in order would
increase \(H\). An unused L would give Lemma 2 and \(2V>H\).
Thus **every partner on that arc must be used**, for any split
into arcs realizing the matching. This uses the additional search
below.

Form the two oppositely read compressed rows U and R of
[S47](RECOVER.md). Each has \(A\) slots, \(B\) marked with a
final partner and \(P\) plain with a single X. For each relative
shift construct the S50 matching on two copies. At shifts with
no recovery event, retain the partner in the row of higher rank
on a doubly marked column, **favoring U at a tie**. This is a
valid prefix matching on the entire overlap since the difference
of ranks is constant there. In a singly marked column keep its
partner. At shifts with events use the S47 recovery construction.
Let \(h_j\) denote the resulting total half-weight at shift \(j\).
Then
\[
           \sum_j h_j\ge Q+3E+M,\qquad h_j\le2H .
\]
The first inequality is [S50's overlap count](RANKS.md#the-rank-comparison).
The second follows by the [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle)
since each of the two nested matchings has weight at most \(H\).

Call a shift full if \(h_j=2H\). At most \(E\) shifts have an
event. We claim that **at most \(P\) further shifts can be full**.

At a full shift each of the two matchings at the cut is maximum.
Recall that the two fixed points of the order-reversing map divide
the original circle into two arcs. First-copy positions on each
arc match second-copy positions on the other. The fixed points
can be chosen off all token positions by interpolation within
the unmatched gaps. Each matching has just one block. They
cannot both have all their partners on U, or both on R. Indeed
then every mark of the other row would have to face a mark,
since a singly marked column always retains its own partner.
The equal-sized sets of marks would coincide, forcing a
simultaneous marked-run end, an event since \(A>B>0\).

Consequently the two matchings put their partners on the **same
original arc**, one reading it forward on U and the other backward
on R. By the preceding necessity they take precisely the same
partner set, in opposite orders. In the cyclic list of emitted
pairs there is one change from a U partner to an R partner.
The last U partner and the first R partner there represent the
**same original token** \(z\), at the same end of the arc.

Index the columns by U. Suppose that last U partner occurs at
column \(i\) and the next R partner at \(j\), with any intervening
columns doubly plain. The U mark at \(i\) must end its marked run.
If U remained marked at the next column it would still be kept.
Indeed R either is plain, begins a run, or continues a run with
its rank difference unchanged. Also U is plain at \(j\). This
is immediate for consecutive columns. If a doubly plain column
intervenes, two marks at \(j\) would tie and favor U. Therefore
\(j\) lies in the plain stretch of U immediately after \(i\).

Charge this shift to the **single plain U slot at \(j\)**.
That slot determines the previous marked U slot \(i\) and thus
the token \(z\). The unique R slot ending in \(z\) must be at
\(j\), determining the relative shift. The charge is injective,
as claimed.

Every other shift loses at least one half-unit by integrality.
Hence
\[
   Q+3E+M\le\sum_j h_j\le A(2H-1)+E+P=A(4V+1)+E+P.
\]
This proves (1). The same proof allows \(3E\) on the lower side
to be replaced by \(3E_*\) from [S54](MULTIPLE.md), since the
set of shifts with any event does not change.

## Passing to the whole H list

Take all sites under the hypotheses at the start. Let \(m\)
again be the smaller original parity count. If \(m=0\) there
are no contacts. To prove the score bound at \(m>0\) we can
use [S40](FLOOR.md) and [S41](CLOSING.md) in all residues except
\(m\equiv3\bmod4\). If \(B\ge m\), the balanced-token argument
of [S49](JUNCTION_WEIGHT.md#enough-units) supplies the score
bound and the ratio. For \(s=0\) use the [sparse case](SPARSE.md)
or directly the balanced-token lower bound
\(W\ge3(m+1)/4\) in S41, where \(W=H/2\).

For \(B<m\), substitution gives
\[
 Q=3xy+(x-y)(3y-4s).
\]
If \(x=m\le y=m+d\) then \(P=s-d>0\), \(2B\ge x\), and
\[
            Q=3mx+d(4s-3d)\ge3mx+d^2 .
\]
Since [S47](RECOVER.md#a-lower-bound-independent-of-the-run-counts)
gives \(E>PB/x\), we have \(2E-P>0\). Thus the right side of
(1) strictly exceeds \(3mx+d^2\). In particular \(4V+1>3m\),
which gives \(V\ge\lceil3m/4\rceil\). If \(d^2\ge3m\), the
strict inequality \(4V+1>3m+3\) handles even the largest possible
target \(\lceil3(2m+2)/8\rceil\).

If \(x=m+d>y=m\), then \(P=s+d\) and
\[
               Q=3mx+d(m+2\ell).
\]
Here \(2E-P>-P\) and \(dm\ge P\) for \(m\ge2\), so again
\(4V+1>3m\). The tiny case \(m=1\) has \(s=0\).
This proves the score bound in all cases. The early return
in [solve.best](solve.py) on the [three-arm family](THREE_ARMS.md)
is exact with \(4k-1\) contacts at \(m=2k\), enough as well.

It follows immediately that three eighths holds at \(U\le2m\)
and also at \(m\equiv3\bmod4\) even with \(U=2m+2\).
When \(x=y\), only opposite H endpoints could give \(U>2m\),
and [S48](EITHER.md) settles them.

For the remaining excess-X claim assume \(m\ge19\) by [S14](CHAIN.md),
and \(B<m-4\) by [S49](JUNCTION_WEIGHT.md). We may exclude
\(\ell=0\) by [S36](PIVOT.md). Write \(r=m\bmod4\in\{0,1,2\}\),
\(c=r+1\). The target for \(2m+2\) satisfies \(4G-3=3m+c\).
It is enough to prove
\[
                   d(m+2\ell)+2E-P>c(m+d)
\]
when \(d\ge c\). Here \(P\ge2\), so the proof of [S52](STRICT.md)
gives \(E>PB/(x-1)\), or
\[
                    2E-P>\frac{P(\ell-d+1)}{x-1}.
\]
At \(d=c\), \(\ell\ge2\) in the even residues and
\(\ell\ge1\) in the odd one. Thus \(\ell-d+1\ge0\) and
\(2\ell\ge d\). At \(d>c\) we have \(2E-P>-(d-1)\)
since \(P\le x-1\). Now
\((d-c)m-(c+1)d+1>0\), as is seen at \(d=c+1,\ m=19\)
and by monotonicity. This proves all the stated consequences.

## Finding the witness

[priced.fold](priced.py) first finds a maximum and tries the old
drawing. When the half-weight \(H\) is odd and rounding still
matters, [round_up.py](round_up.py) tries the following plans.

* Among maxima, maximize the number of switches. The circular
  interval recurrence remembers the preceding orientation and
  multiplies each half-weight by one plus the token count. Add
  one for each switch. The freely chosen initial orientation adds
  the same bonus one to every nonempty optimum. The multiplier
  exceeds the total possible bonus, so weight remains primary.
* If no maximum has a switch, enumerate each X and every prefix
  of the cyclic list of X's starting there. For a prefix of \(q\)
  centers test for \(H-3q\) S's and \(q+1-(H-3q)\) L's on
  the complementary arc, requiring at least two L's. This is
  exhaustive for the spare case. Trim the center arc to its
  first and last used center and take the first \(q\) centers
  starting there. Its complement can only grow. Counts update
  in constant time per token, and only one witness is needed.

Try both readings with the enlarged choice of up to three Y's
per center. In each block the table remembers the current center,
the number of Y's consumed and the interface. Each new step has
boundedly many choices. At a boundary only the final or penultimate
Y of the previous block can be the last used one. All certified
paths are included. The computations take quadratic time and
space including reconstruction. The earlier unpadded endpoint
candidates are retained.

## Verification

~~~sh
python3 check_round_up.py
clang++ -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_round_up.cpp -o .scratch/upcheck
.scratch/upcheck
python3 audit_round_up.py
python3 check_priced.py
python3 check_readings.py
python3 check_closing.py
python3 check_small.py 15
~~~

[The separate audit](audit_round_up.py) checked 30,086 eligible
circles through length 11. It compares the switch optimizer to a
recursion storing sets of used orientations, checks the spare
condition by arc enumeration, and tests the injective charge
directly on 8,366 shifts with 1,015 plain-slot charges. In 1,864
circles (1) improves the integer estimate from S50's weighted
inequality alone. The audit also verifies 1,024,419 count
comparisons, 93,184 claims in 2,350 prescribed drawings and 320
balanced folds. It reconstructed the raised score on 13,647
optimal matchings, including 1,277 cases requiring a different
choice between tied optima. Every rotation and reversal of
the token circle SXXSLLSXXXXXXXLLS (34 tests) forced the
spare-unit branch. The three-Y option was needed to reach the
specified target in 38 of the prescribed plans using the tested
optimizer. The earlier priced, two-reading and closing checks
passed again. The combined solver passed all 65,520 exact
comparisons through length 15 with minimum positive-optimum
ratio 1/2. These checks supplement the proofs, pending external
review and formal verification.

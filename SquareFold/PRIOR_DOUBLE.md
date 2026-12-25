# Using the preceding partner in a square HP fold

**S93.** On the ordinary four-neighbor square grid consider any finite linear
word on H and P. Its fold must be an injective unit-step walk with both ends
free. The score counts adjacent H pairs at nonconsecutive indices. Let
\(m\le M\) be the two H counts by index parity.

**Theorem.** The polynomial algorithm [solve.best](solve.py) achieves
\[
 V\ge0.34622\,\mathrm{OPT}-
  \begin{cases}
   1.234 & m=21,\\
   1.225 & m\ne21.
  \end{cases}
\]
With arbitrary HH and **no subtraction** it gives at least the following
fractions of optimum.

| Minimum \(m\) | Ratio |
|---:|---:|
| 502 | 34.5% |
| 1,914 | 34.59% |
| 2,784 | 34.6% |
| 30,625 | 34.62% |

For \(m\ge512\) and \(M\ge\lceil1.223m\rceil+9\) it gives
**three eighths**, also with no additive loss. All previous
[S92](OUTER_CAP.md) conclusions remain in force. The unrestricted
three-eighths theorem is open.

The gain comes from a local memory in the drawing and a count of how
often the ranks in the two rows make it usable. A second observation
uses certain obstructions in the directed matching to obtain extra
contacts in the opposite reading of a symmetric matching.

## 1. Directed score

Make the [S90](FLAG_PAIRS.md) selection and two rows. We recall the
data. Append four or five P's to give an even circle. Select \(N,L\)
sites of the two parities X,Y. Use both readings and partition each
parity separately into units. Pair consecutive sites in each cluster
of gaps two, leaving a singleton first when the cluster is odd. Put
\[
 x=\#\text{X doubles},\quad y=\#\text{Y doubles},\qquad
 a=N-x,\quad b=L-y,\quad k=b-y .
\]
Thus \(k\) counts Y singletons. These counts agree across the two
readings. Write \(u\) for the number of backbone edges joining selected
X and Y. As in [S85](UNIT_SWITCH.md), \(u\le L+2x\), by retaining
alternate sites of each X cluster and using their spacing.

Suppose \(a>b>0\). Place units in order of their last site in each
reading. Cancel each Y against the latest available X, starting after
a minimum of the cumulative X minus Y count. Each surviving X makes
a plain slot. End each other slot at a Y. A run of \(v\) consecutive
marked slots between plain slots contains \(v\) X units and their
first \(i\) occur by the end of slot \(i\). Assign these X units to
ranks by ordinal in the run. The last site of an X unit is its center.
Flag a run when its last Y is one step before the next plain center.
Write \(i,j\) for the two numbers of flags.

Define \(r_v=(x-k-v)_+\), \(\ell_v=(k-v)_+\), with positive part
denoted by a subscript plus. The new estimate is
\[
\begin{split}
4aV\ \ge{}& 2a(L+2b)-4b^2-2a-4u-2x+\ell_i\ell_j+ij\\
           &+\min\{2r_i r_j,\ (y/2)r_i,\ (y/2)r_j\}.             \tag{1}
\end{split}
\]

### A drawing with one bit of memory

All charges are in half contacts. Use the S90 directed rules for a
single center X, including both low-price insertions. These are the
[S89 table](SWITCH_ENDS.md#1-a-drawing-with-two-prices-for-a-singleton-partner).
Retain the price four for a double partner, three for an ordinary
singleton and two at a one-step switch into a single center with
singleton partner. An insertion can use two at that switch or one
at a switch with both advances at least three.

For a double X with internal gap two the following table suffices.
Both partners in a double Y are also two steps apart. Incoming
advances \(d,e\) are to the new X and first new Y respectively.
Values 1,2 are exact and 3,4 are lower bounds of the indicated parity.

| Situation | \(d,e\) | X double vs Y single | X double vs Y double |
|---|---|---:|---:|
| Opening | irrelevant | 4 | 6 |
| Same roles, preceding Y double | \(2\) or \(4\) on each arm | 4 if \(e\ge4\) | 6 |
| Same roles, preceding Y single | \(2\) or \(4\) on each arm | unused | 5 |
| Switch | \(1\) or \(3\), then \(3\) | unused | 5 |

For a nested list of total charge \(H\) the drawing scores at least
\(\lfloor H/2\rfloor-c\) where \(c\) counts caps of length one.
Here is the computer-assisted induction. Keep S89's interface records,
each with a horizontal rung and two free-ray bits or a vertical rung
and the identity of the low arm. Allow a pending advance on each arm.
A balance lower bounds twice the achieved score less charges fed.
A state is a set of alternatives with common roles and a bit saying
whether the last **fed** Y unit was double.

Open with one contact between first sites. Alternatively use both
sites on a double arm and the first on the other, for two contacts
and the corresponding horizontal or vertical interface. Leave unused
second sites pending. On each further feed deduct the charge, append
the advances, and at a switch first skip pending advances into the
incoming gaps, discarding records with odd pending gaps. Such a
record has not yet begun its former orientation block physically.
Close under consuming any nonempty prefixes of both pending lists.
Take the last site on one arm as local center and the last alone
or with an earlier site on the other. Add twice the earned score
from the [S85 moves](UNIT_SWITCH.md#2-the-directed-drawing-lemma).
Summed advances preserve exact lengths one and two whenever required.
These drawings work at all increases by two of a long label.

Retain at most one advance per arm at a boundary and the best
balance per key. Greater balances and stronger ray promises can
witness weaker records. A state covering every alternative of a
previously checked state with the same label bits may therefore
use all its continuations. Both finite checks start from the empty
list, cover all feeds and find a balance at least \(-1\) at every
nonempty stopping point. The closing arc takes any pending advances.
As in S85 only a unit cap can cost a covalent edge. Removing the
padding gives the desired walk. [The scheduler](swing.py) allows
two pending sites and uses the actual advances and unclipped gains.

| Induction | States with root | Edges |
|---|---:|---:|
| [Physical arm order](check_prior_double.py) | 311 | 4,798 |
| [Center coordinates](replay_prior_double.py) | 51 | 790 |

The first retains balances from \(-10\), clipping above at
\(2+(v\bmod 2)\) for balance \(v\). The replay uses the independent
move table and recursive closure, discards below \(-12\), clips
above 1, includes weaker masks explicitly and rechecks the final
family. At a switch it uses just two for a skipped even advance.

### Counting when the preceding double can be used

Use all \(a\) relative shifts of the rows and average the two fixed
priorities for ties. As in S90 a plain center faces a marked Y in
a singly marked column. In a doubly marked column the smaller rank
supplies the X center and the larger rank supplies the Y partner.
At an aligned end where the supplying row is flagged, keep S90's
insertion of its last Y against the opposite next plain center.

Give each base pair its single-center price first. S90's order
and end-insertion arguments, before any restoration, give at least
\[
                 2a(L+2b)-4b^2+\ell_i\ell_j+ij
\]
over the shifts. In particular, every mixed overlap costs at most
four. Saving one when a singleton is discarded and using the
insertions pays for the one-step losses. This keeps the comparisons
of two unflagged singletons and one extra for each pair of flags,
as detailed in [S90, Section 3](FLAG_PAIRS.md#3-directed-comparison).

Restore the earlier site of a double center facing a double partner
as in S90, except when the preceding used Y ends one step before
that center. Also restore a double center facing a **singleton**
when the immediately preceding column supplied X from the same
row against a double Y. In this latter situation the X centers
were at least four apart, leaving at least two after restoration.
An entering Y singleton has gap at least four. No insertion can
intervene, since one would require a doubly plain column. No
restoration changes the final site of the match on either arm.
Thus the full prices in the table apply in this situation with
either size of new Y. Other restored matches keep five. The
[implementation](prior_double.py) tests the prior column cyclically.
After the split the opening allows every resulting charge.

Count only X doubles in marked runs or in plain slots not following
a flag. An X double in a marked run is never blocked, since using
its center leaves the partners through its ordinal unused. This
is the prefix argument of S90. There are at least \(x-i\) counted
doubles in the first row and \(x-j\) in the second. In each row
call the counted doubles that are plain or at rank one early.
Let \(p,q\) be their respective counts.

* Every early double earns at least \(y/2\) extra over the shifts
  on average over priorities. A plain one supplies its center
  against every double Y. A rank-one center supplies against
  every higher rank and at least half the time against rank one.
  Each restoration earns at least one.
* For each remaining counted double at rank \(t\ge2\), put a
  weight on its **own** slot equal to the number of double Y's
  at ranks \(t-1,t\) in that run. Compare one such double in
  each row. The smaller ordinal supplies its X against the
  opposite partner. The preceding ranks are both positive and
  have the same comparison, including the priority at equality.
  Consequently the preceding column has the same roles. The
  gain is at least the weight of the receiving slot. With two
  doubles it is two. With only the current Y double it is at
  least one. With only the preceding Y double the new
  singleton restoration gives one. In either ordering the
  gain is at least half the product of the two weights, each
  of which is at most two.

Distinct comparisons here use distinct center and partner pairs
in the shifts. The center determines its own ordinal slot and the
partner determines the other slot. Early uses have different
supplying centers. Each of the \(k\) singletons in a row reduces
its weight sum by at most two. Thus the total extra is at least
\[
       (y/2)(p+q)+2(r_i-p)_+(r_j-q)_+ .
\]
Truncate \(p,q\) at \(r_i,r_j\) respectively, which can only
decrease this expression. On the resulting rectangle it is
affine in each variable separately, so its minimum occurs at
a corner. The minimum is the one in (1).

Split each cyclic matching into at most two nested lists by the
[S87 decreasing correspondence](RESTORE.md#4-splitting-and-paying-the-ends)
on first sites. As in S90 drop an overlapping innermost match.
The new double against a singleton costs four and has two
backbone adjacencies at an overlap. Two doubles cost at most six
and have three. The same uniqueness of center and partner units
pays at most \(4u\) over all shifts for these drops and unit caps
of base matches. Each direction has fixed groups, even when the
center uses only its last site in some shifts. The unchanged
insertions cost at most \(2x\) in unit caps by S90. Rounding
costs at most \(2a\). Comparing each nested score with \(V\)
now proves (1).

## 2. An obstruction in one reading gives gains in both

Use both orientations of the [S91 cuts](MATCHED_EDGES.md#1-the-symmetric-estimate).
The X units read forward against backward Y in one, with both readings
reversed in the other. For each orientation let \(G_i\) count the
additional S91 charge on nonopening, nondropped pairs. The subscript
indicates the reading with \(i\) flags on the X row, even if the two
flag counts coincide. The score obeys
\[
  2(a+b)V\ge NL+2ab-(a+b)-2u+(G_i+G_j)/2 .                    \tag{2}
\]
The solver also counts S92 cap contacts. Denote by \(\tau\) the
number of the \(i\) flags followed by a plain X **singleton**. We have
\[
 \begin{split}
 G_i &\ge \max\{i^2-3i,\ i\min(2i,x+2\tau)-8i\},\\
 G_i+G_j &\ge
  \max\{23i^2/16,\ \min(2i^2,xi+7i^2/16)\}-11i .              \tag{3}
 \end{split}
\]
The same bounds hold with readings exchanged.

Indeed a flag names the plain X unit after it and the Y unit
starting at its last partner site in the **reverse** reading.
[S90, Section 4](FLAG_PAIRS.md#4-symmetric-comparison) proves
distinctness in each list, the first bound \(i^2-3i\), and the
long marked entry of each such Y. A named X has a mark on its
last site. Use all \(\tau\) named X singletons and up to
\(2(i-\tau)\) X doubles, including every named double. Take as
many as possible, giving \(d=\min(x,2(i-\tau))\) doubles.

Check the [S91 prices](matched_edges.py). A named Y singleton
earns two against every named X. A named Y double has type 4 or
8, earning two against each named X singleton and at least one
against **every** X double. Thus both kinds of Y earn at least
\(\min(2i,d+2\tau)=\min(2i,x+2\tau)\) over this X set in the
full product. For at most \(2i\) X units and \(i\) Y units,
S91's cyclic count excludes at most \(3i\) openings and \(i\)
overlaps, costing at most \(8i\). This proves the first line.

For every named X double, the last Y of the flag lies between
its two X sites. The edge to the earlier X therefore contributes
to the **opposite** oriented HH count. These edges are distinct.
That count is at least \(i-\tau\). The S91 bound there is at
least \(7(i-\tau)^2/16-3(i-\tau)\), since the quadratic is
increasing from four onwards and the bound is trivial below four.

Before the linear deductions, the per-flag total in the present
orientation is also at least \(i+\tau\), since \(x\ge i-\tau\).
Adding the opposite credit yields at least \(23i^2/16\), by
\(i\tau+7(i-\tau)^2/16\ge7i^2/16\). Using the minimum in
the first line instead gives at least
\(\min(2i^2,xi+7i^2/16)\) by the same calculation. This proves
(3). We will also use the S91 estimate
\[
                 G_i+G_j\ge 7u^2/32-3u .                       \tag{4}
\]
It follows by summing the two oriented estimates and using the
sum of the oriented HH counts equal to \(u\).

## 3. Sizes and targets

Every contact uses both parities, with capacity two per H plus
one for a free end. Thus \(U=2m+1+[M>m]\) bounds optimum.
For \(m\le16\) use [S16](UNIVERSAL.md). For \(17\le m<288\)
the additive assertion follows from S92 by integrality. With
\(U=2m+1,2m+2\), compare the ceilings
\[
  \left\lceil\frac{34622U-122500}{100000}\right\rceil,\qquad
  \left\lceil\frac{34601U-c}{100000}\right\rceil ,
\]
where \(c=122500\) through 31 and \(110000\) thereafter. The
first exceeds the second only at \(m=21,U=44\), giving 15
versus 14. There \(0.34622(44)-1.234=13.99968\) suffices.
For \(32\le m<288\) the comparison also follows immediately
from \(21U\le21\cdot576<12500\).

For ordinary sizes \(m\ge288\) take the first \(m\) minority
and \(m+[M>m]\) majority H's. For the surplus case \(m\ge512\)
with enough H's, take the first \(m\) minority and
\(\lceil1223m/1000\rceil+9\) majority H's. This latter case
implies all ordinary claims against optimum. It includes the
previous surplus range since \(4m/1000\ge2\).

Normalize all site counts and the desired score by \(m\), all
product credits by \(m^2\). Keep the same symbols and put
\(z=1/m\). We seek a normalized score strictly exceeding \(T\).

| Case | \(N,L\) after normalization | \(T\) |
|---|---|---|
| Ordinary | \(1,1\) or \(1+z,1\) or \(1,1+z\) | \(0.34622(N+L+z)-1.225z\) |
| Surplus | \(1.223+9z\le N\le1.223+10z,\ L=1\) | \(3/4+z/2\) |

An integer above \(3m/4+1/2\) is at least \(3(m+1)/4\).
Use the parity with more units as X in the ordinary comparison.
For surplus name the majority X. The two symmetric readings are
available in either naming order.

Put
\[
 s=L+k=2b,\quad t=2T+z,\quad D=t-s,\quad P=2NL-ts .
\]
The doubled symmetric difference from the required score is at
least \(P-2Da-42z^2\) by S92. If \(D\le0,\ a\ge b\) or
\(D\ge0,\ a\le b\), substitute \(a=b\) to get
\[
            (s-t)^2+2NL-t^2-42z^2>0 .
\]
Indeed \(t\le1.385,\ NL\ge1\) ordinarily and
\(t=1.5+2z,\ NL\ge1.223\) in surplus. In surplus with
\(a<b,\ D<0\) use \(2a\ge N\), \(N<t,\ s\le2\) to get at least
\(1.223(2.5-2z)-3-4z-42z^2>0\). We may now assume
\(a>b,\ D>0\), so \(0\le k\le9/16\).

## 4. Exact verification of the remaining inequalities

The following reduction leaves two size variables and two flag
counts. Write
\[
 C=2NL-ts-2DN,\quad B=L+s-t+z,\qquad
 F=2N(B-z)-s^2.
\]
Take the lower endpoint of \(N\) in surplus. Both \(C\) and \(F\)
increase with \(N\), since \(L>D,\ B>z\). All other expressions
below are independent of \(N\) at fixed \(x\). If the score fails,
(1), \(u\le L+2x\) and nonnegative credits give
\[
                     (2B+8z)x\ge F-4Lz .                        \tag{5}
\]

### Three possible restoration costs

By exchange of the flag variables, it suffices to check the product
alternative \(2r_i r_j\) and one linear alternative
\(\beta r_i,\ \beta=(L-k)/4=y/2\) in (1). The check ranges over
both orders of the flag counts. Suppose the specified alternative
gives the minimum. Let \(g=(i-j)/2\). For \(h\ge0\) we have
\[
 (v-i)_+(v-j)_+\ge h(2v-i-j-h)-g^2 .
\]
This follows from the square of \(v-(i+j)/2-h\) if both
factors are positive. If just one is positive their untruncated
product is nonpositive, and if neither is positive the right
side is nonpositive. Use \(v=x-k\) with \(h\) in the product
alternative, and \(v=k\) with parameter \(w\) for the light
partner term. When \(w=0\) drop that term entirely.

In either branch, failure implies
\[
             J-2E x-4uz-pi-qj+ij-rg^2\le0 ,                     \tag{6}
\]
with the following choices. The last row simply drops the two
positive-part terms.

| Choice | \(E\) | \(J\) | \(p,q\) | \(r\) |
|---|---|---|---|---:|
| Product | \(B-2h\) | \(F-4hk-2h^2+2wk-w^2\) | \(2h+w,2h+w\) | \(2+[w>0]\) |
| Linear | \(B-\beta/2\) | \(F-\beta k+2wk-w^2\) | \(\beta+w,w\) | \([w>0]\) |
| Drop | \(B\) | \(F\) | \(0,0\) | 0 |

For ordinary sizes use either \((h,w)=(0.053,0.070)\) or
\((0.020,0.020)\). For surplus use \((0.090,0.040)\) or
\((0.045,0)\), replacing \(0.040\) by \(0.015\) in the linear
branch. These choices all have \(E>0\).

### Eliminating the last two counts

Use \(c=85\) ordinarily and \(72\) in surplus, with \(\lambda=cz<1\).
Let \(H\) be any lower bound on \(G_i+G_j\) from (3).
Mix (4) with weight \(\lambda\) and \(H\) with weight
\(1-\lambda\) in the doubled symmetric inequality (2).
Failure gives
\[
 C+2Dx-(4+3\lambda)uz+7\lambda u^2/32+(1-\lambda)H\le0 .
\]
Multiply this inequality by \(E\) and (6) by \(D\) and add.
The \(x\) terms cancel. Minimize the resulting quadratic in \(u\)
by completing the square. Thus it suffices to prove strict positivity of
\[
 \begin{split}
 7c E\big\{E[C+(1-\lambda)H]+D[J-pi-qj+ij-rg^2]\big\}
       -8z\big((4+3\lambda)E+4D\big)^2 .                         \tag{7}
 \end{split}
\]

### Reproducing the positivity check

Work on \(0\le k\le9/16,\ 0\le z\le1/288\) ordinarily and
\(0\le z\le1/512\) in surplus. Both flag counts lie in \([0,1]\)
because they are at most \(b=s/2\) and \(s<t<2\) in the
remaining region. We may check larger boxes, since (7) is a
sufficient test where \(D>0\).

On a box in \(k,z\), choose a constant \(\alpha\in[0,1/2]\)
so that \(x\ge2\alpha\) by (5). If no positive choice is
certified, take zero. Choose the largest grid value passing
the coefficient test
\[
                 F-4Lz-2\alpha(2B+8z)\ge0
\]
on the box, using Bernstein coefficients in \(k,z\).
Round \(32\alpha/25\) down on the same grid to obtain \(d\).

For either flag count \(v\) the following table gives bounds
\(A(v)\le G_v\) and \(Q(v)\le G_i+G_j\). Endpoints may use either
covering interval.

| Range | \(A(v)\) | \(Q(v)\) |
|---|---|---|
| \([0,\alpha]\) | \(2v^2-8vz\) | \(2v^2-11vz\) |
| \([\alpha,d]\) | \(2\alpha v-8vz\) | \(2v^2-11vz\) |
| \([d,2\alpha]\) | \(2\alpha v-8vz\) | \((7v^2+25dv)/16-11vz\) |
| \([2\alpha,1]\) | \(v^2-3vz\) | \(23v^2/16-11vz\) |

These follow from (3) after dividing by \(m^2\). In particular
\(25d/16\le2\alpha\le x\), and \(25dv\le25v^2\) in the third
row. Try \(H=A(i)+A(j),Q(i),Q(j)\) and the two averages of
the first with either of the others. A single successful choice
of \(H\) and of a row of (6) with its parameters suffices on
each rectangle of the two flag counts, within the given branch.

[The first certificate](check_prior_counts.py) uses grid spacing
\(1/1000\). With the flags symbolic, (7) has degree at most five
in each of \(k,z\). Evaluate at six equally spaced nodes including
both ends, then expand in the tensor Bernstein basis by the
[S91 conversion](MATCHED_EDGES.md#exact-sign-certificates).
The coefficients are quadratics in \(i,j\). For each one test
the four corners of the flag rectangle, the minima in the
interiors of its edges, and any interior stationary minimum
with positive definite Hessian. A singular quadratic with an
interior minimum has the same minimum on the boundary. Since
Bernstein basis functions are nonnegative and sum to one, strict
positivity of all coefficients suffices. If a size box fails,
bisect both axes and verify all four children. Every computation
uses integers. In particular, when arguments are scaled by \(m_0\),
the square in the last term of (7) has scaled degree four, and
its product with the scaled \(z\) needs a further factor \(m_0\)
to match the common scale \(m_0^6\) in the program.

[The independent replay](replay_prior_counts.py) takes grid
spacing \(1/1024\) and starts from the scores before cancellation.
Denote the left sides of the symmetric and directed inequalities
by \(S(x),J_*(x)\), with all the flag terms included. Reconstruct
\(S(1)J_*(0)-S(0)J_*(1)\), a positive multiple of the desired
combination. Evaluating this determinant at \(u=0,1,-1\)
gives a constant and linear and quadratic coefficients. Divide
the latter two by \(z\) and check the cleared quadratic minimum,
which extends polynomially to \(z=0\). Evaluate at seven interior
nodes on each size axis and invert the degree-six Bernstein
evaluation matrix. For the flag quadratics use their values at
endpoints and midpoints to form a second tensor Bernstein test,
subdividing those rectangles when necessary. The size boxes
are split along one axis at a time.

| Normalized inputs | First product / linear boxes | Replay product / linear boxes |
|---|---:|---:|
| \(1,1\) | 25 / 13 | 25 / 9 |
| \(1+z,1\) | 29 / 13 | 25 / 9 |
| \(1,1+z\) | 25 / 13 | 25 / 9 |
| Surplus | 17 / 5 | 9 / 3 |

The two certificates close every box, proving the required score.
The four ordinary multiplicative thresholds follow from
\(0.34622-1.225/(2m+1)\) for the targets against \(U\).
In taking these ratios we use the score bound **against \(U\)**
in the ordinary comparison, or the earlier three-eighths
guarantee against optimum if the solver has already returned.

## 5. Algorithm and audit

[The combined candidate](matched_edges.py) still evaluates both
symmetric readings and the S90 scores. It adds the new directed
shifts when \(a>b\). The earlier tests and the new comparison
use the same ordinary selection. If the surplus threshold applies,
the three-eighths conclusion there suffices for all the claims.
The new search uses \(O(n)\) shifts and \(O(n)\) operations per
shift for a word of length \(n\), followed by the bounded-state
drawing on the best list. It draws every original site. The
combined algorithm remains polynomial.

[The audit](audit_prior_double.py) checks the two orders, spacing
and charges from literal indices. It recomputes both product gains,
flag counts and the end deductions. There were 2,583 ordered
selections, 24,624 shifts with priorities and 47,358 split lists,
including 73,137 full double charges and 34,524 restored doubles
against singletons. With 15 boundary examples the audit checked
19,455 physical drawings and 56,515 actual contacts.

The same audit compares the coefficient lists from both size
certificates up to their positive scale factors on 3,072 inputs.
This regression targets the missing scale factor in an exploratory
version of the first certificate. The final independent replay
and the direct coefficient comparison both agree. The full solver
passed exact comparisons on all 65,520 words of lengths 4 through
15. The minimum observed ratio with positive optimum was one half.
The finite audits supplement the unbounded proofs. External review
and formal verification remain pending.

Run in this directory, with assertions enabled.

```sh
python3 check_prior_double.py
python3 replay_prior_double.py
python3 check_prior_counts.py
python3 replay_prior_counts.py
python3 audit_prior_double.py
python3 check_small.py 15
```

# One-step entries and a joint bound from consecutive H runs

**S100.** For a finite linear HP string, let \(m\le M\) be the counts of
H sites by index parity. The score of an injective unit-step walk in the
four-neighbor square lattice counts the adjacent H pairs at nonconsecutive
indices. Both ends are free. Let \(V\) be the score of [solve.best](solve.py).
As before \(U=2m+1+[M>m]\ge\mathrm{OPT}\). Each contact uses both parities,
and the two ends have at most one extra contact apiece beyond the internal
degree bound of two. When the counts tie take the smaller capacity.

**Theorem.** In deterministic polynomial time, on every such input,
\[
 V\ \ge\ \max\{0.34803\,\mathrm{OPT}-1.94182,\quad
               0.34800\,\mathrm{OPT}-1.912,\quad
               0.34750\,\mathrm{OPT}-1.695\}.
\]
The following bounds have **no additive loss**.

| Minimum \(m\) | Fraction of optimum | Minimum \(m\) | Fraction of optimum |
|---:|---:|---:|---:|
| 474 | 34.60% | 2,738 | 34.77% |
| 507 | 34.62% | 3,353 | 34.775% |
| 596 | 34.65% | 4,090 | 34.78% |
| 711 | 34.67% | 6,946 | 34.79% |
| 915 | 34.70% | 11,243 | 34.795% |
| 1,106 | 34.72% | 21,094 | 34.799% |
| 1,517 | 34.74% | 28,023 | 34.80% |
| 1,718 | 34.75% | 42,210 | 34.801% |
| 2,103 | 34.76% | 84,646 | 34.802% |

Three eighths holds **without subtraction** in any of these ranges.

| Minimum \(m\) | Sufficient \(M\) |
|---:|---:|
| 256 | \(\lceil1.212m\rceil+10\) |
| 256 | \(\lceil1.208m\rceil+12\) |
| 512 | \(\lceil1.214m\rceil+8\) |
| 512 | \(\lceil1.212m\rceil+9\) |
| 1,024 | \(\lceil1.208m\rceil+11\) |

The unrestricted three-eighths goal remains open. Earlier guarantees,
including the exact small-count ranges, remain available.

There are two changes. First, a split may sit immediately before a
Y double. The corresponding one-step entry is safe if the preceding
match uses a lower price. Second, the losses from excluding splits,
discounting singletons and missing upgrades are correlated. We use
the same runs of consecutive H's to measure all three and to bound
them jointly by the extra contacts of a different construction.

## 1. Letting a split precede a Y double

We use the [S98 one-sponsor construction](ONE_SPONSOR.md#1-splitting-half-the-eligible-doubles).
Pad with four or five P's to an even circle, selecting \(N,L\) H sites
of opposite parities X and Y. All sites are drawn. In each direction
\(d=\pm1\) read **both** parities along \(d\). Within each parity group
each maximal cluster at spacing two into doubles, leaving a singleton
first if odd. Write \(a,b\) for the unit counts, \(x=N-a\) for X doubles,
\(k=2b-L\) for Y singletons, and \(u\) for selected backbone HH edges.
The center of an X unit is its last site \(p\). Centers are at least
four steps apart.

Count **all** X centers with Y at \(p-d\) by \(J_d\), and those among
them with no Y at \(p+d\) by \(B_d\). In this note put
\(J=J_++J_-\), \(B=B_++B_-\), so \(B\le J\le u\).
We reserve \(D\) below for S98's product bound. Our \(J\) is a site
count, distinct from S98's augmented credit.

An X double is now excluded from activation only if

* \(p-d\) is a selected Y, or
* \(p+d\) is a selected singleton Y in this direction.

Indeed, in the absence of \(p-d\), a selected \(p+d\) begins a Y unit.
Let \(\gamma_d\) count the excluded doubles and set
\(\gamma=\max_d\gamma_d\). For \(a>b>0\) take
\[
           t=\lfloor(x-\gamma)/2\rfloor,\qquad A=a+t.
\]
Activate any \(2t\) eligible X doubles per direction. Use the exact
[S98 grouping](three_sponsors.py) into \(t\) splits with one distinct
unsplit sponsor each. The grouping and rank proof use only the token
order and the set of active doubles. They are unchanged. Order units
by their last sites, replacing a split by two consecutive X tokens.
Balanced blocks assign equal ranks to the corresponding X and Y ordinals,
with rank zero for plain X. The sponsor's rank is at most that of the
second copy. Try all \(A\) shifts of the opposite rows. Ignore columns
with two plain tokens. Use X from the lower rank, breaking ties by a
fixed priority, and Y from the other row. In each block a prefix
supplies X and the complementary suffix supplies Y.

As before, when \(p-d\) is Y shorten an X double to its center.
No split or sponsor is shortened. Use S98's half-contact prices with
one modification. **When only one copy of a split supplies, charge
\(2+|Y|\)**, hence three or four. Keep all other prices, including
S98's upgrades on unsplit or twice-used doubles. Two uses retain
both singleton partners at price four, just the double of a mixed
pair at five, or both doubles at six. The mixed price may be upgraded.
Trim joined partners, handle overlaps and divide the cyclic correspondence
into at most two nested lists exactly as in [S97](PAIRED_SLOTS.md#entry-conditions-and-the-ends).

### Which new entries have to be drawn?

Use forward coordinates on the row in question. A used X center
\(p\) and the next used Y cannot overlap. An unsplit supplying token
immediately followed by a Y token precludes use of that Y. It is
cancelled by that Y in the stack, so no block cut intervenes, and the
ordinal of Y is at most the supplied X ordinal. This also applies to
a supplying **last** copy. In particular a Y double straddling \(p\)
cannot be used, since such an X cannot split.

If the next used Y starts at \(p+1\), its unit ends by \(p+3\).
No other X center can intervene, nor can an earlier Y end strictly
between \(p\) and the end of this unit. Thus the last token at \(p\)
cannot have supplied. Only a split supplying just its first copy is
possible. Eligibility then forces the new Y to be a **double**.
This can be an ordinary double, including one retained from a mixed
pair, or the start of a join of two doubles. At a switch an ordinary
double at this gap cannot receive S98's price-six upgrade, which
requires a Y advance of at least five. A final trim of two doubles
takes price five.

All other S97 entry restrictions persist. A singleton Y at \(p+3\)
has no Y at \(p+1\) and immediately follows the last X copy, so it
still requires a split supplying only once. In the reverse situation,
a used Y ending at \(p-1\) forces shortening at \(p\). If \(p+1\)
were also Y, the next Y would cancel this X before any possible next
center, even during the tentative splits of the grouping algorithm.
The X cannot be active, and no cut could separate it from that used Y.
This contradicts the prefix rule. Thus the discount at \(B_d\) still
pays for a unit X entry to two singletons. Even entries are unchanged.

### Drawing certificate

Add one physical move to [S85](UNIT_SWITCH.md). With horizontal
endpoints \((0,0),(1,0)\), both advances **exactly one** and no extra
partner, rise to \((0,1),(1,1)\). The next row is empty, so this
creates one adjacent pair with both outer rays free. We charge the
usual cap deductions for any covalent end pair. No such move is used
from a vertical state. A unit advance is always represented exactly.
Skipping any positive pending even advance changes it to at least
three, which uses the previous move table. No argument extends this
new move to longer advances.

Keep the two history permissions of S98. Add a third permission after
an ordinary double X with the reduced price three or four above.
It permits a switch with Y advance one to precisely the cases just
listed. A switch can set this permission again. The first bit still
permits a Y singleton at distance three after an ordinary, unupgraded
double X. The second records whether the preceding Y ends with a
double. An opening trim or last trim behaves as in S98.

The [forward induction](check_open_pairs.py) appends the new feeds to
the old alphabet and works in physical coordinates. The [independent
replay](replay_open_pairs.py) works in X coordinates, with its own
switch rules and enumeration of feeds. Each keeps balances equal to
lower bounds for twice the gain minus the price fed, the ray mask or
vertical orientation, and at most one pending advance on each arm at
feed boundaries. As in S98 a switch skips pending even advances,
discarding odd ones. Close under the physical moves, weaken ray promises
and discard or clip balances only downwards. At common history bits a
state covering another can realize all its continuations with at least
the same balances. Forward cutoffs are \(-10,2+(v\bmod2)\) for balance
\(v\), and replay cutoffs are \(-12,1\). Each successor has some balance
at least \(-1\). Thus every list of price \(W\) realizes at least
\(\lfloor W/2\rfloor\) contacts less the unit cap deductions.

| Check | States with root | Transitions |
|---|---:|---:|
| Forward | 647 | 31,630 |
| Replay, final closure | 120 | 7,723 |

### Counting the missed upgrades

The new directed estimate is
\[
\begin{aligned}
4AV\ge{}&2A(2L+k)-(L+k)^2+k^2\\
          &-Bk-5tk-(J-B)t-4A-8u.                         \tag{1}
\end{aligned}
\]
To check it, start from the provisional \(2+|Y|\) per supplied slot
in [S98 (2)](ONE_SPONSOR.md#accounting-for-the-sponsor). The reduced
price on one use is exactly this provisional price. The \(Bk\)
discount still applies only to centers that cannot split. For each
double use, pair its cost with the shift where the sponsor faces the
second Y partner \(h\), following partner \(f\). The sponsor must
supply by the rank inequality, and these payments are disjoint.

* For single \(h\) the unpaid cost is at most two per instance,
  totaling at most \(2k\) per split.
* For single \(f\) and double \(h\) at most one is unpaid. As in S98
  the mixed use earns the upgrade if the predecessor of \(f\) is
  double. At a switch the advance to the discarded singleton \(f\)
  is still at least three, giving at least five to \(h\). With
  unchanged roles the predecessor supplies a retained double.
  The exceptions use disjoint pairs of consecutive singletons,
  totaling at most \(k/2\) per split.
* For double \(f,h\), look at the sponsor shift. If \(f\) supplied
  Y it ends the previous retained Y in a double. Otherwise X at
  its slot supplied, with a center \(p\) strictly before the end
  \(i\) of \(f\). The next double starts at or after \(i+2\).
  Missing the upgrade requires \(p=i-1\) and first site \(i+2\).
  This is an X **center** with both neighbors Y in the opposing
  reading. For a fixed split the different \(h\)'s give different
  such centers. There is at most one unpaid point per instance.

Summing over \(t\) splits in each direction gives \(5tk+(J-B)t\).
The S98 end losses still suffice. Trimming and rounding each cost at
most \(2A\). A last overlap costs at most four with one double or six
with two, paid by two or three selected backbone edges. Unit-length
caps cost two each. An edge has fixed units in each direction and
can pay at most twice there, once per X token. This gives \(8u\).
The same shift enumeration and polynomial schedule realize (1) with
all sites present. Removing the P padding leaves a linear fold.


## 2. Bounding three counts from the same runs

Use the **symmetric** drawings of [S94](INNER_TURN.md) on the same
selection. For direction \(d\) group X along \(d\) and Y along \(-d\).
Mark both endpoints of each selected edge going from Y to X along
\(d\). Let \(q_d\) be the number of these edges, \(G_d\) the extra
S94 credit, and
\[
                     D=\max_d(G_d+4q_d).
\]
Define \(P_d\) as the full sum over the Cartesian product of **marked**
X and Y units using [S91](MATCHED_EDGES.md) bonuses. In order, types
3 through 9 are a marked singleton, first-only doubles with long and
short entry, second-only doubles with long and short entry, and fully
marked doubles with long and short entry. Short means a preceding
same-parity selected site two positions before the first member.
The bonus matrix is
\[
 C=\begin{pmatrix}
 2&2&2&2&2&2&2\\
 2&2&2&1&2&2&2\\
 2&2&1&0&1&2&1\\
 2&1&0&1&1&1&1\\
 2&2&1&1&1&2&1\\
 2&2&2&1&2&2&2\\
 2&2&1&1&1&2&2
 \end{pmatrix}.
\]
Every pair occurs exactly once. Overlaps pay at least these bonuses
by S94, including its convention of comparing against \(\max(V,2)\).
With \(r,s\) marked units the S91 cyclic opening count loses at most
\(r+s\) pairs, each worth at most two. Thus \(P_d\le G_d+4q_d\le D\).

**Product lemma.** Write \(\bar d=-d\). For either choice of \(d\),
\[
\begin{aligned}
 \gamma_d^2 &\le \tfrac67 (P_d+2P_{\bar d})/3,\\
 J^2 &\le \tfrac{13}4 (P_d+P_{\bar d})/2,\\
 (10\gamma_d+2J+3B)^2 &\le 235 (2P_d+3P_{\bar d})/5.       \tag{2}
\end{aligned}
\]
In particular all three weighted averages on the right can be
replaced by \(D\), taking \(\gamma_d=\gamma\). The third inequality
is useful even given the first two since it prevents simultaneous
large losses.

### A finite generating set, with arbitrary run lengths

Work in forward coordinates along \(d\), calling them \(+\).
Decompose the selected sites into maximal runs at **spacing one**.
Skip runs of length one. For a run with \(n\ge1\) edges, index its
sites \(0,\ldots,n\). Write \(c=0\) if it starts on X, 1 otherwise.
Let \(l,r\) be the numbers of successive selected sites at spacing
two extending the left and right endpoints outwards. Retain zero,
positive odd or positive even, coded by \(0,1,2\).

The vector of a run consists of the two marked type histograms on
each of the two symmetric readings and the directed counts
\(\gamma_d,J,B\). Add these vectors over runs **before** forming the
products. Here is why this is exact.

* Both marks in a doubly marked unit belong to one run, since the
  intervening site is selected. A unit with only one mark belongs
  to that mark's run, even if its unmarked partner lies outside.
  Each contributing center lies on a selected edge, so it also
  belongs to a unique run.
* In coordinates along the arm under consideration, the number of
  later members of the same spacing-two cluster at position \(i\) is
  \(\lfloor(n-i)/2\rfloor+[n-i\text{ even}]r\). An odd count starts
  a double, an even count ends a unit. For an even count the unit
  is a double just when \(i\ge2\) or \(i=0,\ l>0\). The site at
  offset 1 has no predecessor at distance two.
* For marks on this arm read offsets \(i\ge1\) of its parity. A
  starting double has two marks if \(i+2\le n\) and first-only
  otherwise. Its entry is long exactly at \(i=1\). An ending site
  at \(i=1\) is a singleton. At \(i=2\) it is a second-only mark,
  with short entry exactly when \(l>0\). At \(i>2\) it was counted
  with its marked first site. Reverse the endpoints and parities
  as appropriate for the other arms.
* A center on X at \(i\ge1\) contributes to \(J_d\), to \(B_d\)
  just at \(i=n\), and to \(\gamma_d\) if it ends a double.
  At \(i=0\) a double center contributes to \(\gamma_d\) just
  when Y at 1 is a singleton in the **same** reading. Its cluster
  has size \(\lfloor(n+1)/2\rfloor+[n\text{ odd}]r\), which must
  be odd. Reverse this argument to count \(J_{\bar d},B_{\bar d}\).

These rules use just the indicated flank information. Equivalently,
place a synthetic run with the two short continuations and no other
selected sites, and compute the vector by literal grouping. The
continuations introduce no new adjacent edges.

At fixed \(c,l,r\), increasing \(n\) by four for \(n\ge9\) adds
one type 9 to each of the four histograms and adds \((1,2,0)\) to
\((\gamma_d,J,B)\). Indeed the early offsets through 2 and the
last two offsets keep their classifications, since tail counts
change by two or zero. Interior starts in \(3\le i\le n-2\) use
the fixed parity and alternating tail parity. Four more indices add
one start with short entry and both marks. The same period gives
one further double center among \(2\le i<n\) on each X reading.
The increments follow, including no new \(B\). It suffices to use
\(1\le n\le12\) and this one increment vector. The proof permits
arbitrary nonnegative combinations of the vectors, even combinations
that cannot come from a string.

### Exact quadratic checks

For each inequality write \(w_i\) for the count before squaring on
generator \(i\). Remove \(w_i=0\) rows, since they can only increase
the right side. If none remain the inequality is automatic. For
histograms \(X_i,Y_i\) in a reading, polarize its product to
\((X_i^t C Y_j+X_j^t C Y_i)/2\). Take the weighted combination in
(2), including its prefactor, and divide this entry by \(w_iw_j\)
to obtain a symmetric matrix \(Q\). Weighting each generator's
multiplicity by \(w_i\) and normalizing the sum gives a probability
vector \(z\). We need \(z^t Qz\ge1\) on the simplex.

Both programs may remove a row \(i\) if another row \(j\) is
componentwise no larger on the remaining columns. Moving mass from
\(i\) to \(j\) has nonpositive derivative throughout the transfer.
This leaves at least one minimizer on the reduced simplex.

The [first certificate](check_open_products.py) groups literal sites.
When an entry falls below one it subdivides along the smallest
entry \(Q_{ij}\), checking \(i\ne j\). The two subsimplices replace
either \(i\) or \(j\) by their midpoint. They cover the simplex by
comparing the two coordinates. At a leaf every coefficient is at
least one. All matrix operations use rational arithmetic.

The [replay](replay_open_products.py) uses the offset formulas and
the displayed matrix. Take a minimizer of smallest support. Within
its support \(2Q_{ij}<Q_{ii}+Q_{jj}\) for each distinct pair.
Otherwise the restriction to their mass-transfer segment is concave
or affine, so an endpoint also minimizes. Enumerate all nonempty
supports satisfying the strict tests. For each solve
\(Qz=v\mathbf1,\ \mathbf1^t z=1\) on that support by rational
elimination. A singular system cannot be necessary. If it has a
solution and a nonzero homogeneous direction \((y,s)\), symmetry
gives \(s=z^t Qy=y^t Qz=0\). The nonzero zero-sum vector \(y\)
then permits movement to a smaller support at the same value.
Every nonsingular solution with all coordinates positive has
\(v\ge1\), as checked by the replay.

| Count | First active vectors | Subdivision nodes | Depth | Replay active vectors | Supports |
|---|---:|---:|---:|---:|---:|
| \(\gamma_d\) | 150 | 5 | 2 | 145 | 3 |
| \(J\) | 164 | 15 | 3 | 158 | 16,383 |
| \(10\gamma_d+2J+3B\) | 166 | 105 | 10 | 160 | 63 |

The first calculation keeps separate directional counts, including
\(\gamma_{\bar d}\), giving 169 distinct vectors before filtering.
The second combines \(J,B\) and omits the unused direction of
\(\gamma\), giving 163. The audit compares both representations on
the same runs. This proves (2).


## 3. Combining the bounds at every size

Use [S98 Section 3](ONE_SPONSOR.md#3-combining-the-scores), with the
following replacements. We include the reduction so that the new
tests can be read directly. An earlier exit attaining three eighths
against a valid upper bound already gives all the asserted ratios.
Assume we reach [the last candidate](matched_edges.py). Normalize
counts and scores by \(m\), products by \(m^2\), put \(z=1/m\le Z\),
and use the same letters for the normalized quantities. Here \(Z\)
is the reciprocal of the minimum \(m\) of the row under consideration.

For ordinary selection take the first \(m\) minority and
\(m+[M>m]\) majority H's with X the side having more units. At
\(a=b\) the S95 score \(\sqrt{(m^2-11)/2}-1/2\) in original units
suffices for all the rows below, by squaring for \(m\ge160\).
For \(a>b\) suppose the normalized score is at most \(T-z\).
The symmetric allowance from S98 is
\[
\begin{aligned}
 a_0&=1-x,\quad b_0=(1+k)/2,\quad H=4-4T,\\
 P&=2T(a_0+b_0)-1-2a_0 b_0,\qquad
 C(w)=P+Z(w-a_0-b_0)_+,\\
 E&=a_0H-1-2xk,\qquad P_0=8u.
\end{aligned}
\]
The symbol \(C(w)\) now denotes a scalar allowance. As in S98, at
fixed \(x,k\) reducing \(N,L\) to 1 can only raise the symmetric
allowance, by the signs of \(2T-L-2b\) and \(T-N-a\).

For surplus take \(N_0,o\) from a sufficient condition
\(M\ge\lceil N_0m\rceil+o\). Select that many majority H's as X
and all minority H's as Y. Thus \(N_0+oz\le N\le N_0+(o+1)z\)
and \(L=1\). Assume a normalized score at most \(3/4+z/2\).
If \(a\le b\) the symmetric comparison alone suffices, since
\(N+2ab-1.5(a+b)\) is at least \(N-1.125\) for \(a\ge3/4\)
and \(1.25N-1.5\) otherwise, minimizing first in \(b\). Both
exceed \(8z\ge z(2(a+b)+2u)\) since \(N\ge1.208+8z\).
One can interchange X and Y in the two symmetric drawings.
For \(a>b\) put
\[
\begin{aligned}
 a_0&=N_0-x,\quad a^+=N_0+(o+1)Z-x,\quad b=(1+k)/2,\quad H=1,\\
 P&=1.5(a_0+b)-N_0-2a_0 b,\\
 C(w)&=P+Z(2(a^++b)+w-o(0.5+k))_+,\\
 E&=(a_0-1)(1+2k),\qquad P_0=6(a^++x/2)+8u-o(1+2k).
\end{aligned}
\]

In either case [S98 (9)–(10)](ONE_SPONSOR.md#3-combining-the-scores)
gives
\[
\begin{aligned}
 0&\le C(2u),\qquad 7u^2/64\le C(3u),\\
 7q_d^2/16&\le C(2u+2q_d),\qquad D\le C(2u+4\max_d q_d),\\
 B&\le\min(u,2\sqrt{4D/7}),\qquad
 \sum_d B_d\min(2B_d,x)\le 2C(4.5u).                       \tag{3}
\end{aligned}
\]
Retain S98 (12) verbatim for surplus. This is the independent
unsplit flag test. From (1) the common directed test is now
\[
  2(E-Bk)+(x-\gamma)(H-3k-J+B)
       \le Z(2P_0+H-3k)_+\qquad(H\ge3k+J).                \tag{4}
\]
Indeed the coefficient of \(t\) is \(H-3k-J+B\).
For ordinary selection reduce \(L\) first using \(4A\ge2(L+k)\)
at the original value, then reduce \(N\). The \(4A\) loss cancels
against the assumed \(-z\) in the score. For surplus use
\(a\ge a_0+oz\) in the main term and \(A\le a^++x/2\) in the
correction. In both cases substitute \(2t\ge x-\gamma-z\).
The rounding cost is at most \(z(H-3k)\) in (4) because \(J\ge B\).
The earlier directed test using a split in three is unnecessary.

### How the joint inequality enters the computation

In a box let \(l\) be the lower endpoint of \(x\), \(k_1\) the
upper endpoint of \(k\), and \(D_1,u_1,B_1\) upper bounds obtained
from (3). Define
\[
 R=\sqrt{6D_1/7},\quad J_1=\min(u_1,\sqrt{13D_1/4}),\quad
 K=\sqrt{235D_1},\quad g=(l-R)_+.
\]
Apply (4) only if \(h=H-3k_1-J_1\ge0\). With
\(w=(2k_1-g)_+\), any \(0\le s\le\min(h/10,g/2,w/3)\) gives
the following lower bound on its left side, using a lower estimate
\(E_0\) for \(E\).
\[
 2E_0+gh-wB_1+s(10R+2J_1+3B_1-K)_+.                       \tag{5}
\]
To prove this, first bound \(x-\gamma\) below by \(g\). When \(g>0\)
there is an additional \(R-\gamma\) at coefficient at least \(h\).
Consequently the improvement over the first three terms in (5)
is at least
\[
 10s(R-\gamma)+g(J_1-J)+w(B_1-B).
\]
For \(g=0\) use \(s=0\). Each term is nonnegative and their sum
dominates the correction in (5) by (2). This proof also works with
outward rounding of all the radii and downward rounding of \(s\).

The [first program](check_open_counts.py) quarters rectangles and
bounds \(u\) and then the two \(q_d\)'s by five and four successive
substitutions in (3). The [replay](replay_open_counts.py) bisects
a longer axis and solves the quadratics separately on the two
branches of each positive part. It tests both zero and the chosen
multiplier before minimizing the affine expression over both
endpoints for \(J,B\). Both evaluations are by integers, at scales
\(300000\cdot2^{29}\) and \(375000\cdot2^{28}\), respectively.
As in S98 take corners for the separately affine part \(P\), upper
bounds on positive terms and lower bounds on deductions inside
\(C\). For \(Q=2C(4.5u)\) at its upper bound, use \(B\le\sqrt Q\)
also if \(2Q<l^2\). Then both \(B_d<l/2\) by (3), and
\(B^2\le2\sum B_d^2\). In (4) take the lower \(k\) in the rounding
term. For surplus the two endpoint values of \(k\) bound \(E\)
from below with \(x\) at its upper endpoint. The flag test uses
the S98 enclosures unchanged. Squares, roots and divisions round
towards the larger feasible region. Both programs terminate with
every rectangle excluded.

| Minimum \(m\) | Ordinary \(T\) | First boxes | Replay boxes |
|---:|---:|---:|---:|
| 160 | 0.69400 | 565 | 639 |
| 192 | 0.69450 | 853 | 931 |
| 256 | 0.69530 | 6,297 | 6,885 |
| 320 | 0.69550 | 6,641 | 7,295 |
| 512 | 0.69575 | 11,097 | 12,493 |
| 768 | 0.69580 | 4,437 | 5,209 |
| 1,024 | 0.69590 | 9,513 | 11,279 |
| 1,536 | 0.69597 | 20,217 | 23,817 |
| 2,048 | 0.69600 | 36,225 | 40,125 |
| 4,096 | 0.69604 | 100,865 | 108,659 |
| 8,192 | 0.69605 | 42,173 | 46,227 |
| 16,384 | 0.69606 | 53,277 | 61,029 |

| Minimum \(m\) | Surplus \(N_0\) | \(o\) | First boxes | Replay boxes |
|---:|---:|---:|---:|---:|
| 256 | 1.212 | 10 | 1,169 | 1,039 |
| 256 | 1.208 | 12 | 4,841 | 4,167 |
| 512 | 1.214 | 8 | 553 | 489 |
| 512 | 1.212 | 9 | 609 | 533 |
| 1,024 | 1.208 | 11 | 5,429 | 4,697 |

### Integer scores and selection

All tested upper scores exceed two in original units. The S94
single-overlap convention therefore causes no exception. Surplus gives
\(V>3m/4+1/2\), hence \(V\ge3(m+1)/4\) by integrality. Take the
smallest applicable surplus count. At \(m\ge256\) the first surplus
row already subsumes S94's \(\lceil1.227m\rceil+7\) and S98's
\(\lceil1.221m\rceil+8\). At \(m\ge512\) the third row subsumes
all the other S98 rows. Keep the earlier selection below 256.

Each applicable ordinary row gives \(V>Tm-1\), or \(V\ge\lfloor
Tm\rfloor\). Take the maximum with the two [S99 capacity
comparisons](SHORT_RUNS.md) \(\lceil9U/26\rceil-1\) and
\(\lceil0.34622U-1.05332\rceil\). These comparisons apply when the
last candidate is needed. Earlier exits attaining three eighths
of optimum already suffice. For each \(m\) test both possible
\(U=2m+1,2m+2\). Below 160 use the S99 affine bound with
\(\mathrm{OPT}\le320\). At and above 16,384 the last row at rate
\(T=0.69606\) gives loss at most \(1+2r\) for coefficient \(r\le T/2\).
For a no-subtraction comparison with \(r<T/2\) stop when that row
applies and \(m\ge(1+2r)/(T-2r)\). This is the finite integer
calculation in [ratios](check_open_counts.py). The separate
[integer replay](replay_open_counts.py) checks that an integer below
any claimed score violates an available bound at each of the 199,680
capacities from 321 through 200,000. From \(m=100000\) on, the last
ordinary row suffices for the whole table. This gives the theorem.

## 4. Validation

[The physical audit](audit_open_pairs.py) checks the two run
descriptions on 1,200 synthetic profiles, then uses both naming
orders on every binary string of lengths 3 through 14 and on 1,000
seeded longer strings. There were 65,780 nonempty two-parity
inventories with 135,478 runs. The full-string comparison includes
the case where the same spacing-two cluster enters multiple runs.

The audit reconstructed 159,256 shifts, 300,270 lists and 112,797
duplicate payments. It checked 13,306 one-step Y entries including
9,422 with both advances one. There were 233 unpaid double-double
instances requiring a center with two neighbors. It checked 6,867
actual drawings and independently counted 147,750 contacts before
ten additional surplus tests. The extended directed construction
improved the S98 directed score on 43 seeded examples. This compares
two particular constructions. The combined solver also passed the
exact comparison on all 65,520 words of lengths 4 through 15, with
minimum observed positive-optimum ratio one half. These finite
tests supplement the all-size argument. External review and formal
verification are pending.

Run with assertions enabled from SquareFold. The [master
handoff](STATUS.md#reproduction) includes generation of the exact tables.

~~~sh
python3 check_open_pairs.py
python3 replay_open_pairs.py
python3 check_open_products.py
python3 replay_open_products.py
python3 check_open_counts.py
python3 replay_open_counts.py
python3 audit_open_pairs.py
python3 check_small.py 15
~~~

# Concentrating opposite doubles between isolated centers

**S135 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, the deterministic polynomial-time
algorithm [solve.best](solve.py) constructs a self-avoiding unit-step
walk with both ends free and score
\[
                    V\ \ge\ \frac{41}{119}\operatorname{OPT}.
\]
Here only adjacent H pairs at nonconsecutive positions count. This
is **34.4537…% without additive loss**. The gain over [S134](RING.md)
is \(1/10710\). The proof is computer-assisted. The unrestricted
three-eighths goal remains open.

The main difficulty is to reach 32 contacts when the optimum
is 90. There can be too few isolated H sites on the two parities
to use a construction that ignores consecutive H's. Instead we
keep pairs on one parity and record which gaps between isolated
sites on the other parity they occupy. The same run counts that
limit the insertion score force concentration in a few gaps.
This gives a small set of possible exceptions to a matching
bound. We recover the needed pairs by freeing blocked sites.

## 1. The new comparison at arbitrary size

Take a selection of H sites, treating other H sites as P. Pad by
four or five P's to an even circle. Denote the two index parities
by X,Y and their H counts by \(N,L\). As in [S132](RETAIN.md)
group sites within each parity into units by maximal clusters
at spacing two, putting a singleton first in an odd cluster
and pairing the rest in order. Write \(x,y\) for the numbers of
doubles and \(a=N-x\ge b=L-y\) for the numbers of units. Put
\(k=b-y\), the number of Y singletons. The first and then every
other X of each cluster form \(a\) fixed centers spaced at least
four apart on the circle.

A run in the selected H list means a maximal circular block
of one parity. Choose any \(E\) isolated X and \(F\) isolated Y
sites occupying \(P,Q\) runs respectively. A site is isolated
when neither immediate neighbor is a selected H. Suppose at
most \(d\) of the chosen X sites lie outside the fixed centers.

**Gap lemma.** Keep any positive number \(t_0\le E-d\) of
chosen X centers, together with **all** \(y>0\) Y doubles.
Each center makes one X token and each double one Y token.
The resulting circular order has at most \(P\) runs per color.
At most \(Q\) Y runs together contain at least
\[
                      D=\left\lceil (F-k)_+/2\right\rceil
\]
Y tokens in total.

**Proof.** The chosen X sites include at least \(E-d\) centers.
A chosen center cannot be inside a Y double because that would
make the center adjacent to a selected H. Thus every double
lies wholly within one gap between successive kept centers.
Kept centers in one original X run are consecutive in the token
order, so the number of X runs, equal to the number of Y runs,
is at most \(P\). At most \(k\) of the chosen Y sites can be
singletons. Each other chosen site belongs to a double, so at
least \(D\) doubles meet the chosen set. The sites in each
represented Y run lie in a single gap between kept centers.
Their doubles stay in that gap. This proves the lemma even
when the chosen sites are only a subset of the isolated ones.

The advantage of this statement is that it uses just the two
part counts and the totals. There is no restriction on the
other sites between centers and no need to assume any of the
concentrated run lengths in Section 4 actually occur.

## 2. A finite matching lemma

Let \(r\) count Y runs of the token order in Section 1. Write
\(S_j\) for the sum of the \(j\) largest Y run sizes, using all
runs if there are fewer than \(j\). In this table \(t_0\)
counts the chosen isolated centers. There may be additional
centers, free or blocked, among the \(a\) fixed centers.

| Y doubles | \(t_0\) | Minimum \(a\) | Condition on the chosen order |
|---:|---:|---:|---|
| 19 | 26 | 37 | \(S_2\ge10\) |
| 20 | 24 | 35 | \(r\le8\) or \(S_2\ge9\) |
| 21 | 22 | 33 | \(r\le8\) or \(S_2\ge10\) or \(S_3\ge12\) |

**Lemma.** In every row the [S83 nested search](SWING.md)
gives at least 32 contacts.

Use an X center against a Y double. Sixteen nested pairs
suffice since each pays four half contacts. Nested means the
used tokens after some cut read \(i_1,\ldots,i_{16},j_{16},
\ldots,j_1\), with each \(i_s,j_s\) of opposite colors. Each
token is used at most once. Ignore Y singletons. Call a center
free if no site in the retained Y doubles is its immediate
neighbor. All chosen centers are free. Any matching among free
centers and doubles is legal by S83 since centers are mutually
spaced at least four, the Y units are whole doubles and the
selected sites are nonconsecutive.

Call an order deficient if it lacks sixteen pairs. Section 3
checks all chosen orders, finding a short list of deficient ones.
If the full order of free centers and doubles is deficient,
so is the chosen suborder. Grow the list by inserting X tokens
one at a time, keeping only deficient orders. Insertions need
not preserve the conditions on \(S_j\) or \(r\). Testing every
gap before a Y suffices since all insertion positions in one
run of X's give the same word. Thus the calculation also covers
an unknown number of additional free centers.

For an order with \(t\) free centers use [S130 Lemma 1](BLOCKED_CENTERS.md#1-the-compatibility-graph).
A blocked center can replace one touched double or two consecutive
doubles. Give each Y token two places. The replacement uses one
place for a single touched token or the last and first places of
two consecutive tokens. Distinct centers can be assigned disjoint
places since a site touches at most one center. A center touching
both members of a double has that whole double to itself.

Keep only the replacement intervals that leave the order deficient.
If **no single replacement** suffices then all \(a-t\) blocked
centers have disjoint intervals on this list. Cut at a free X so
that every interval is linear. The two calculations give the
following maxima. In every nonempty row the maximum is strictly
less than \(a-t\). Hence freeing just one center by dropping the
one or two Y doubles touching it suffices. The surviving units
obey all spacing and separation conditions of S83.

| Doubles | Free centers \(t\) | Deficient orders retained | Maximum disjoint intervals |
|---:|---:|---:|---:|
| 19 | 26 | 32 | 10 |
| 19 | 27 | 1 | 6 |
| 19 | 28 | 0 | — |
| 20 | 24 | 10 | 10 |
| 20 | 25 | 0 | — |
| 21 | 22 | 235 | 10 |
| 21 | 23 | 3 | 6 |
| 21 | 24 | 0 | — |

## 3. Exhaustive calculation of the table

Write a token circle as \(Y^{B_1}X^{A_1}\cdots Y^{B_r}X^{A_r}\)
with all lengths positive. Since \(S_j\le y-r+j\) when
\(r\ge j\), the rows require \(r\le11,13,13\) respectively.
Dihedral symmetry allows fixing one representative of the
sequence \(B\) up to rotation and reversal. The X compositions
are unrestricted, including all alignments to this representative.
If \(B\) has a symmetry this can retain repeated classes of
whole words. The counts in the table refer to the retained
representatives, with rotations normalized after insertions.

**First enumeration.** [The generator](gap_circles.cpp)
takes all positive compositions of \(y\), requiring \(B_1\)
to be largest and \(B\) to be lexicographically maximal among
rotations of itself and its reverse. For each retained \(B\),
grow \(A\) from the all-ones vector. The parent of any other
vector subtracts one at its first maximum. If the parent's
first maximum is at \(i\) with value \(m\), the possible
increments are at a position with value \(m\), or one before
\(i\) with value \(m-1\). These are exactly the inverse steps.
This generates every positive X composition once before pruning.

At total X count at least 21, seek sixteen nested pairs from
any run boundary. A common subsequence of length 32 of the
linear order and its reversed complement suffices. In original
coordinates the first indices increase and the second decrease.
They cannot coincide at a pair. At least sixteen have the same
sign of the difference. Those pairs are nested, using the
smaller indices on the left and reversing the pair order if
needed. Conversely doubling a nested matching in both directions
gives such a subsequence. The bit recurrence is the one in
[S130](BLOCKED_CENTERS.md). Bit \(j\) marks an increase in the
prefix length of the longest common subsequence. With current
mask \(H\) and matching positions \(M\), the update is
\[
             Z=H\mathbin{\mathrm{or}}M,\qquad
             H'=Z\mathbin{\mathrm{and}}\neg(Z-(2H+1)).
\]
This selects the first available bit in each interval starting
just after a previous increase, including the first interval
starting at zero. A witness discards all extensions, since
adding X tokens preserves any existing matching. Emit the
remaining full-size orders.

**Second enumeration.** [The replay](replay_gaps.cpp) generates
nonincreasing partitions of \(y\), tests the largest parts, and
permutes the remaining parts after fixing one largest part first.
It keeps the least sequence among rotations and reflections
beginning with that maximum. It builds the X composition by
layers. Choose the positions with length at least two, then
a subset of those with length at least three, and continue.
Each layer is enumerated in increasing position order and
may end after any number of additions. The total is stopped at
\(t_0\). Every composition specifies one such sequence of layers.

Starting at total X count 20, this replay searches from each run
boundary by peeling the two end runs. If their colors differ,
pair as many of their exposed tokens as possible. If their
colors agree, try discarding either entire end run, within the
remaining per-color skip budgets \(t-16,y-16\). Pruning requires
an actual list of sixteen nested pairs. Failure of the peeling
test is harmless because the resulting full word is checked
separately. No claim that this search finds all witnesses is
needed.

The first enumeration feeds [the all-cut interval check](blocked_centers.cpp),
the second [the all-rotation subsequence check](replay_blocked_centers.cpp).
Both recheck the candidate words. The first finds the maximum
number of disjoint replacement intervals by taking the earliest
finish, then repeating on the remaining places. This is optimal
by replacing the first choice of any solution by the earliest
finishing interval. The second orders moves by starting place
and computes the longest chain ending with each interval. An
earlier disjoint predecessor lies entirely before its successor,
so transitivity ensures disjointness throughout the chain.

| \(y\) | Y arrangements in each search | Subsequence tests in the first generator | Peeling tests in the replay | Full candidates in each |
|---:|---:|---:|---:|---:|
| 19 | 3,364 | 187,820,023 | 126,715,117 | 32 |
| 20 | 11,667 | 1,063,672,669 | 632,776,250 | 10 |
| 21 | 20,161 | 2,061,210,961 | 1,206,460,102 | 235 |

One test here means testing one composition, possibly at several
run boundaries. The first repair check used 1,635, 528 and 13,563
interval tests respectively. The other used 3,121, 968 and
23,800 subsequence tests.
All 277 candidates are deficient before the repair. After
rotation and reflection normalization the two lists agree,
including multiplicities. There are 26, 8 and 192 distinct orders
respectively up to those symmetries.

## 4. From the gap lemma to the approximation ratio

Let \(m\le M\) count H sites by parity, \(n=m+[M>m]\),
\(U=m+n+1\), and \(v=\operatorname{OPT}\). Every contact
uses one available side on each parity. Internal H sites have
at most two and H endpoints at most three. For a tie in counts,
some parity has at most one endpoint, proving \(v\le U\)
also in this case.

Use [S110](PREFIX_SHARDS.md) through \(v=53\). Otherwise
\(m\ge26\). At unchanged capacities, unless three eighths
already holds, [S99](SHORT_RUNS.md), S110 and S134 imply
\[
 V\ge B(U,v)=\max\left\{
 20,\ \left\lceil31v/90\right\rceil,\
 \left\lfloor(9U-1)/26\right\rfloor,\
 \left\lceil(34622U-105332)/100000\right\rceil\right\}.
\]
For \(U\ge630\) the last term suffices by substitution and slope.
The [first calculation](check_gap_counts.py) retains
\(54\le v\le U<630\) with \(119B(U,v)<41v\). There are 18
possible optima. The 28 capacities are listed below with the
largest request at each, \(W=\lceil41U/119\rceil\).

| Capacities \(U\) | Requested contacts \(W\) in order |
|---|---|
| 90, 91, 92, 180, 181, 182 | 32, 32, 32, 63, 63, 63 |
| 209, 210, 270, 271, 299, 300 | 73, 73, 94, 94, 104, 104 |
| 328, 329, 360, 361, 389, 390 | 114, 114, 125, 125, 135, 135 |
| 418, 447, 450, 479, 508 | 145, 155, 156, 166, 176 |
| 537, 540, 566, 569, 598 | 186, 187, 196, 197, 207 |

The [independent reduction](replay_gap_counts.py) uses
\(9/26-1/619\ge41/119\). A failing score \(s\) satisfies
\(U<619,\ 20\le s<213\). Require
\(41\min\{U,\lfloor90s/31\rfloor\}>119s\),
\(9U\le26(s+1)\) and \(34622U\le100000s+105332\).
Requesting \(s+1\) gives the same table.

[The solver](concentration.py) accepts a score sufficient for
\(41/119\) against the actual degree bound. Otherwise at these
capacities use the linear steps of [S133](EXTENDED.md). Keep
the first \(m,n\) H sites on their respective parities, regarding
all other H sites as P and preserving every position. Try the
S105 and S106 insertion searches, the S83 nested search and S94
with explicit request \((n,W)\), including S85 when necessary.
Take the best walk and allow stopping at \(W\). Restoring H sites
cannot hurt. These are polynomial operations. Here \(44\le m\le
298<320\), so the fixed-center search applies throughout. The two
inequalities \(26W\ge9U\), \(100000(W-1)\ge34622U-105332\)
hold at every request, so the early return of S99 cannot skip them. No cycle test is required.
We prove the requests directly, without relying on the step
they replace.

Assume all relevant scores are at most \(t=W-1\). Use the linear
tests of [S133 Section 2](EXTENDED.md#2-algorithm-and-proof-at-the-listed-capacities),
including [S132 (5) and (6)](RETAIN.md). Let \(u\) count HH
backbone edges of the selection. In Section 1 notation write
\[
 K=(2t+1)(a+b)+2u-NL-2ab,\qquad \delta=(a+b-(N-2x)k)_+ .
\]
Enumerate the two double counts and \(u\le\min(N+2y,L+2x)\).
Use preliminary incidence bounds through directed count 42
and the quadratic bound always. Omit directed and flag tests
at \(a=b\). Both checks verify \(a>b,\ u<m\) before the detailed
tests. Use the profile and omitted-site bounds of S132 step 4,
so \(E,F\) are attainable isolated totals, \(d\) bounds omitted
isolated X sites and \(G_0\) bounds the larger marked credit from
below.

At \(U=90\) make two additional tests.

* Use the [S128 one-run test](CENTER_CIRCLES.md) on both parities.
  Here \(a\ge b\ge22\). A run of isolated sites grouped into at
  least 22 units can match 22 units on the other side for at
  least 66 half contacts. For fewer units, let \(c\) be their
  count, \(j\) the doubles among them and \(z\) the smaller
  of \(c\) and the opposite double count. Match the whole run
  against opposite units, choosing doubles first. At least
  \((j+z-c)_+\) pairs will be double against double. Failure
  thus requires \(3c+j+z+(j+z-c)_+\le63\). For X, \(j\le d\)
  after the detailed comparison because each isolated double
  uses an omitted isolated site. Initially use \(j\le x\).
  Use \(j\le y\) on Y.
* With \(P,Q\) fixed, apply the gap lemma. When \(E-d\ge t_0\),
  choose exactly \(t_0\) of those centers. For 19 doubles require
  \(a\ge40\), \(Q\le2\) and \(D\ge10\) to exclude the case.
  For 20 doubles require \(a\ge39\) and either \(P\le8\) or
  both \(Q\le2,\ D\ge9\). For 21 doubles require \(a\ge39\)
  and any of \(P\le8\), \(Q\le2,\ D\ge10\), or \(Q\le3,\ D\ge12\).
  Each exclusion follows from the corresponding row in Section 2.
  The numerical tests use slightly more centers than that lemma
  needs, which already suffices to eliminate all remaining cases.

For the remaining run counts apply the S109 slot and two-run
bounds, S132 (1) on represented runs, and the S133 alternating
test. For positive counts \(e_i,f_j\) of chosen sites in their
respective runs put \(Z=\sum_{i,j}\min(e_i,f_j)\).
Minimize \(Z\) by concentration with the largest X part and
the part counts fixed. Require
\[
                 2Z+2PQ+\delta\le K,\qquad
                 2Z-PQ+G_0\le K .
\]
The new gap test is independent of the distribution within the
parts, so the same relaxation is valid. In particular it remains
valid when extra isolated sites have been dropped to attain the
lower totals \(E,F\).

Neither enumeration leaves a possible failure. This proves each
request and the stated approximation ratio.

## 5. Verification and reproduction

The calculations use the unit and edge enumerations of
[S133 Section 3](EXTENDED.md#3-independent-verification-and-reproducibility).
The second tries both orders of the directed counts and keeps
missed incidences separate. Each recomputes its own preliminary
table through 42, the same bounds compared on 27,434 entries
in [S134](RING.md). Each checks the preliminary results against
Python through 14 and all detailed tuples through seven.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 1,276,837,506 | 2,552,071,964 |
| Pairs of double counts | 199,011 | 250,169 |
| Cases entering the detailed calculation | 8,712 | 17,741 |
| Detailed parameter tuples | 1,910 | 1,910 |
| Largest detailed directed count | 31 | 31 |
| Detailed profiles before pruning | 61,776,728,568 | 61,776,728,568 |
| Detailed tuples checked against Python | 295 | 295 |
| Distinct final run tests | 14,792 | 166,008 |
| Unresolved | 0 | 0 |

[The audit](audit_gaps.py) compares the two lists from Section 3
and rechecks their deficiency and the hypotheses on Y runs.
It builds a literal example for each of the 277 entries. In every
example it found a repair by freeing one center. It checks the
drawing twice, before and after restoring the other H sites.
It also checks 180 solver steps, 28 direct requests, 28 nested
drawings and four full solver runs. Across all 794 walks the
audit checks distinct vertices and unit steps and counts 65,091
contacts directly from index pairs. These drawings test the
implementation. The reduction and exhaustive checks give the
guarantee for arbitrary strings. External review and formal
verification are pending.

~~~sh
# S135. Run in SquareFold with assertions enabled.
mkdir -p .scratch
for src in gap_circles replay_gaps lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in blocked_centers replay_blocked_centers coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for y in 19 20 21
do
    x=$((64-2*y))
    .scratch/gap_circles "$x" "$y" 1 13 >".scratch/o${x}_${y}out" || exit 1
    .scratch/blocked_centers --gaps "$y" <".scratch/o${x}_${y}out" || exit 1
    .scratch/replay_gaps "$y" 1 13 >".scratch/rep${y}out" || exit 1
    .scratch/replay_blocked_centers --gaps "$y" <".scratch/rep${y}out" || exit 1
done
python3 check_gap_counts.py
python3 replay_gap_counts.py
python3 audit_gaps.py
~~~

# Three quarters from positive gaps and their groups

**Stage 222.** On the twelve-neighbor FCC lattice let \(h\)
count H's in a linear HP string. In the ordered list of gaps
between consecutive H's, let \(g\) count the positive gaps,
\(r\) the maximal groups of positive gaps, and \(\ell\) the
gaps containing at least two P's.

**Theorem.** The polynomial-time algorithm
[combined_runs.solve](combined_runs.py) guarantees at least
**3/4 of optimum at every length** if either
\[
                 10000(g+r)\le2084h                             \tag{1}
\]
or
\[
    1000g\le180h,\quad 1000(g+r)\le221h,\quad1000\ell\ge134h.     \tag{2}
\]
In (1) all P lengths are free. For instance 18 positive gaps
and two groups per hundred H's suffice. In (2), at the same
positive-gap density, allow up to 4.1 groups per hundred H's
if at least 13.4 gaps per hundred H's are long. The number of
size-two H runs is unrestricted. The earlier guarantees of
[VARIABLE_SLAB](VARIABLE_SLAB.md) are preserved, including
[74.655% for every word](CLUSTER_GAIN.md). The exact step
on bounded H counts can be expensive. Unrestricted 3/4
remains open.

The new comparison is useful even on words outside both
classes. In terms of \(G=g/h,\ R=r/h\), the following
inequality holds on every limiting good core for the best
score per H from the competitors below.
\[
 \boxed{Q\ \ge\ 4.31175(1-G-R)
                 +.064148(3.6-.375G-.56R).}                     \tag{3}
\]
All displayed decimal coefficients are exact.

## 1. The short-run contribution

Take the [ODD_SLAB](ODD_SLAB.md) six-layer construction.
Every H run of length \(m\ge3\) is active. Give it
\(n=\max(2,\lceil m/3\rceil)\) columns with
\(q=3n-m-b\) outer cuts and \(b=[m=3]\) special holes.
Move a special hole from the inside to the surface when it
can face a neighboring cut. Pair successive special runs
greedily. These moves save two contacts per moved hole and
one more per pair.

Use the proof of [ODD_MIX Section 2](ODD_MIX.md) with
\(u=10/64,\ v=3/64\). Here is the calculation for this
choice. The quadratic term with total columns \(N\), cuts
\(D\) and moved holes \(M\) satisfies
\[
 (2D^2+4M^2)/N\ge4uD+8vM-(2u^2+4v^2)N .
\]
For an empty layout use zero. The lower estimates for pairs
of consecutive cuts, moved holes and pairs of consecutive
moved holes are the sums of \(q-1+[m\le4], b-1+q/2\)
and \(b-1/2\), respectively, up to bounded total end losses.
These are the three estimates of ODD_SLAB Section 4 obtained
by counting facing cut bits, the uncut endpoints needed to
prevent a move and the number of streaks of special runs.
By (3) there the resulting per-run contribution is
\[
 \begin{split}
 V_0(m)
 &= (13.5-2u^2-4v^2)n+(4u-7)q-11b+[m\le4]\\
 &\quad +(2+8v)(b-1+q/2)+b-1/2\\
 &= (13765n-5312q-2944-7808b+1024[m\le4])/1024 .
 \end{split}
\]
Put \(V_0(1)=V_0(2)=0\). The whole walk earns at least
\(\sum_m V_0(m)-o(h)\), summing over H runs. The same holds
locally by the reservation in ODD_MIX Section 1.

## 2. The comparison for a single H run

Combine the preceding price with the twelve
[VARIABLE_SLAB Section 2](VARIABLE_SLAB.md) prices \(V_j\)
specified below. The parameters are in units of \(1/64\)
and satisfy \(4L+3P\le256\).

|Depth|L|P|S0|S1|Weight|
|---:|---:|---:|---:|---:|---:|
|4|7|3|2|0|47009|
|5|14|3|8|3|132858|
|7|14|3|6|6|37148|
|10|9|9|4|4|24360|
|11|14|9|4|4|9916|
|12|21|5|4|4|24412|
|17|1|37|0|0|6921|
|17|56|2|0|0|7190|
|18|56|10|0|0|11687|
|19|26|26|0|0|8657|
|20|28|32|0|0|4314|
|20|29|32|0|0|6270|

Take \(w_0=615110\), \(s=64148\) and \(p=4311750\).
Together with \(s\), the weights \(w_0,\ldots,w_{12}\)
sum to one million. With \(f\) the maximum of zero and the
six lines of the second [RUN_STACKS](RUN_STACKS.md) price,
\[
 \sum_{j=0}^{12} w_j V_j(m)+s f(m-1)/200
                      \ \ge\ p(m-2)_+ .                        \tag{4}
\]
Indeed both sides vanish at one and two. For \(3\le m\le3000\)
the least difference multiplied by \(200\cdot131072\) is
706048000 at three. The [checker](combined_runs_checks.py)
uses integer and rational arithmetic and derives the prices
independently from the placements.

For \(m\ge3001\) use
\[
 V_0(m)\ge (13765/3072)m-6587/1536 .
\]
Check the three remainders at 5, 6 and 7. Each increment
by three adds \(13765/1024\). Use \(134(m-190)\) for the
strip gain and \(d_j(m-2k+1)\) at depth \(k\) for all other
prices, as in VARIABLE_SLAB Section 3. The resulting lower
bound on the difference in (4) is
\[
 \frac{34735635749728583}{2933902540800}m
                 -\frac{14960554701759213413}{586780508160},
\]
positive from 3001 onwards. Thus no period or run-length
assumption is needed.

## 3. The whole string

For \(h>0\) there are \(h-1-g\) HH steps and at most \(r+1\)
nonsingleton H runs. Hence \(\sum_m(m-2)_+\ge h-g-r-2\).
Sum (4), add \(s(720h-75g-112r)/200\) and drop the
nonnegative gain from long groups of positive gaps. Taking
the best of the thirteen slab predictions and the strip
prediction gives, up to a bounded end cost, at least
\[
 \begin{split}
 M &=4.31175(h-g-r)+.064148(3.6h-.375g-.56r)\\
   &=4.5426828h-4.3358055g-4.34767288r .
 \end{split}
\]
Each competitor has uniform \(o(h)\) realization loss. This
also holds in the local versions, including the entire guard
and end costs for the strip. The predicted winner suffices
because there are a fixed number of competitors. This proves
(3) and the corresponding whole-string estimate \(M-o(h)\).

With \(B_*\) the allowance of [RIDGE_SLOTS](RIDGE_SLOTS.md),
put \(D=20h-2g-3(r+\ell)-B_*\), so that
\(\mathrm{OPT}\le D/4+1\). Let \(P_*\) be the highest actual
prediction, using the stronger of the two RUN_STACKS prices
in contacts and including both flag types. The program accepts
\(h>0\) and
\[
                  \max(M,P_*)\ge3D/16+h/10^6.                   \tag{5}
\]
This gives eventual 3/4 uniformly over all P lengths.

### Deriving (1) and (2)

For (1) first handle \(\ell\le .0516h\) by [BALANCE](BALANCE.md).
At most \(\ell\) long gaps can be unmatched. Otherwise drop
\(B_*\) and put \(a=g+r\). The margin in contacts is at least
\[
 .7926828h-3.9608055a+.17563262r+.5625\ell.
\]
If \(r\ge .023h\), substituting the three limiting counts gives
at least \(.00031548406h\). If \(r\le .023h\), instead use
VARIABLE_SLAB (5) dropping its positive \(y\) term. Its margin
decreases in both \(a\) and \(r\) and increases in \(\ell\).
At the same corner it gives \(264129243h/200000000000\).
Both margins exceed \(h/10^6\).

For (2) use \(B_*\ge3(69\ell-81r-12g)/6445\). Substituting
\(r=a-g\), the lower bound on \(M-3D/16\) decreases in both
\(a,g\) and increases in \(\ell\). At the stated extremes
it is \(2008581593h/8056250000000>h/10^6\), proving (5).

### Algorithms

The program computes the histogram of maximal H runs and
compares exact integer predictions in units of
\(1/(200\cdot131072)\). On positive tests from 512 H's on it
constructs the predicted winner, substituting six layers
when there are too few H's for a selected strip. It retains
the preceding fast walk as a competitor unless it already
certifies 3/4. The local block also competes with the full
[CLUSTER_GAIN](CLUSTER_GAIN.md) menu. All searches are
polynomial by the respective proofs. As before, on failures
of the required ratio **solve** runs [SHELLS](SHELLS.md).
Their H count is bounded independently of all P lengths,
so the algorithm remains polynomial. The program **fast**
omits this correction. With no H's the optimum is zero.

## 4. Verification and regression

Run **python3 combined_runs_checks.py**. It reconstructs all
39,000 prices in (4) from the edge and mark counts, checks
the printed weights and the affine tail, verifies the signs
and exact corners in the count arguments, and checks physical
walks for every new key and both exit options. It also tests
four multiblock joins and 511 short words against exact optima.

For a regression use the zero run lengths
\(1^{\times14},2^{\times14},4^{\times6},6^{\times2},12,165,171,193,201\)
and group lengths \(4^{\times25},5^{\times16}\) per repetition.
Use 134 long and 46 short gaps per repetition. Shuffle the
lists with seed 222, start with 201 zero flags and remove
one terminal short gap with its last H after all repetitions.
For \(j\) copies the counts are
\[
  (h,g,r,\ell,y)=(1000j,180j-1,41j,134j,14j).
\]
The size-two count \(y\) is below \(r/2\). Both (2) and
(5) hold. The preceding **variable_slab.new_class** test
fails on the three checked words. The selected six-layer
price is \(3591.642578125j\). The actual walks give the
following counts by a separate cubic-distance audit.

|H count|Contacts|Upper bound|
|---:|---:|---:|
|1,000|3,164|4,775|
|20,000|72,309|95,567|
|100,000|369,037|477,832|

These are measurements of the selected competitor. The exact
correction is still part of the theorem at arbitrary size.

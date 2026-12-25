# A direct reduction to three size ranges

**S145, completed with S146.** The algorithm guarantees at least
\(69/200\) of the optimal number of noncovalent H
contacts on every linear HP word on the four-neighbor square lattice,
both ends free. This note gives an independent route through the size
ranges, using the earlier drawing lemmas. The finite tests below
all passed. The proof does not use any
earlier asymptotic approximation theorem or any succession of rounded
approximation ratios.

## 1. Selecting the sites

Let \(m\le M\) count the H sites on the two index parities and put
\(U=2m+1+[M>m]\). A contact joins opposite parities. Two available
sides per H and a third per H endpoint give \(\mathrm{OPT}\le U\)
since at a tie one parity has at most one end. The algorithm
[direct_fold.py](direct_fold.py) uses the following reductions. A
selection changes excess H labels to P and preserves all positions.
Restoring those H labels never reduces the score of a fixed walk.

* For \(m\le2\) use the [star construction](DIMERS.md#bounds-and-the-two-smallest-positive-counts).
  For \(3\le m\le25\) use [S16](UNIVERSAL.md),
  [S101](PREFIX.md), [S103](TARGET_COUNTS.md) and
  [S110](PREFIX_SHARDS.md). The selected-site tests there give
  three eighths. Their rung transitions are a subset of those of
  [sublist](SUBLIST.md#drawings-optimized). In particular a clear
  input has both rays available, a spent one demands neither ray,
  and a unit cap simply loses its rung. Thus the single sublist
  search suffices.
* For \(m\ge26\) and \(U\le60\), the required absolute score is at
  most 21. The [S138 test](RAY_PREFIX.md) at 26 gives 21 in
  every case. See [S146](SQUARE_345.md) for the final counts.
* At \(U=61,67\), both parity counts agree. Unless both ends are H
  on opposite parities, reduce \(U\) by one, since one parity has
  no H end. This can take \(U\) down to 60. Otherwise keep all sites
  and add the unpadded cycle test of [S134](RING.md) at 61 or
  [S102](OPEN_CYCLE.md) at 67. A closing backbone edge of a folded
  cycle becomes a contact on opening. These tests are used only on
  the original word.
* At \(61\le U\le900\) after these adjustments put
  \(W=\lceil69U/200\rceil\) and
  \(c=1+\lfloor200(W-1)/69\rfloor\). If \(c\in\{61,67\}\)
  and \(c<U\), increase \(c\) by one to avoid an unlicensed cycle
  test. Select the first \(\lfloor(c-1)/2\rfloor\) H sites on the
  smaller parity and the first \(\lfloor c/2\rfloor\) on the other.
  Both populations are available by monotonicity. These **292**
  requests are one per \(22\le W\le311\) plus two extra requests.
* At \(m\ge450\) keep \(m\) H sites on the smaller parity and
  \(m+[M>m]\) on the other. Here \(U\ge901\).

## 2. Two inequalities for all selected counts

In this section write \(m\) for the **selected** smaller count.
Name the selected counts \(N,L\) and the corresponding parities X,Y.
Append four P's at even length, five at odd length. In either reading
of a parity, take each maximal cluster of sites two steps apart, put
a singleton first for odd size and then pair the rest. Let \(x,y\)
count double units, \(a=N-x,\ b=L-y\) count units. Name X so
\(a\ge b\). The counts do not depend on the reading. Let \(u\) count
backbone edges between selected sites.

Suppose all plans have score at most \(t\ge2\). Write
\[
 T=2t+1,\qquad J=NL+2ab-T(a+b),\qquad
 D=2a(L+2b-T)-4b^2 .
\]
Then
\[
 \boxed{J\le -2m+\tfrac{14}3u-\tfrac7{96}u^2,\qquad
                 D\le4\min(u,L).}                              \tag{1}
\]

Indeed, read X forward and Y backward and then reverse both.
Use the two insertion comparisons [S106 (2),(3)](FIVE.md).
There \(K=2u-J\), \(G\) is the symmetric credit in one reading,
and \(Z\) sums the minima over all pairs of isolated run sizes.
Adding (2) to twice (3), the loss product is at most the product
of the two numbers of represented runs, so \(3K\ge6Z+2G\).
Each parity has at least \(m-u\) isolated sites, and summing minima
gives \(Z\ge m-u\), even when the right side is negative.
The directed edge counts add to \(u\). By [S94 (2)](INNER_TURN.md)
the larger credit is at least the mean of the two lower bounds
\(7q^2/16-2q\), hence at least \(7u^2/64-u\). Substitution proves
the first inequality. Choose the first, third and subsequent alternate
X sites in each forward cluster. These \(a\) centers are spaced by
at least four around the padded circle. By [S89 (1)](SWITCH_ENDS.md),
\(D\le4p\) where \(p\) counts selected backbone edges incident to
the centers. No Y site is incident to two such edges. This proves
the second inequality, including \(a=b\).

## 3. The infinite range

Assume \(m\ge450\) and a score strictly below \(69U/200\) with
\(U=N+L+1\). Both inequalities (1) remain necessary when we increase
\(T\) to \(1+69U/100\), since their left sides decrease. Set
\(s=2b,\ d=T-s,\ A=2(L-d)\). Then
\[
 J=NL-Ts/2-da,\qquad D=Aa-s^2,\qquad
 T\le1.38m+2.38\le1.386m.
\]
If \(d\le0\), use \(a\ge s/2\) to get
\(J\ge NL-Ts+s^2/2\ge NL-T^2/2>0\), impossible by (1).
Otherwise \(0<d\le0.386m\) since \(s\ge L\).
Thus \(A\ge1.228m\) and \(4d/A\le4/3\). Adding \(d/A\) times the
second inequality to the first eliminates \(a\). It yields
\[
 J+dD/A\le -2m+6u-7u^2/96
            \le-2m+864/7<-2m+124 .
\]
Multiplication by \(A>0\) would give a negative value for
\[
 F=(2(NL+2m-124)-Ts)(L+s-T)-s^2(T-s).
\]
But all coefficients of \(10^4 F\) are positive in \(r=m-450\),
\(k=s-L\). Here is the entire expansion.

| Monomial | \(N=L=m\) | \(N=m+1,L=m\) | \(N=m,L=m+1\) |
|---|---:|---:|---:|
| \(1\) | 660363650 | 22032200 | 1295647044 |
| \(r\) | 13402961 | 10605444 | 16256532 |
| \(k\) | 7423361 | 9496244 | 5357244 |
| \(r^2\) | 46344 | 43288 | 49532 |
| \(rk\) | 41744 | 46288 | 37288 |
| \(k^2\) | 1046200 | 1032400 | 1062400 |
| \(r^3\) | 44 | 44 | 44 |
| \(r^2 k\) | 44 | 44 | 44 |
| \(r k^2\) | 2400 | 2400 | 2400 |
| \(k^3\) | 10000 | 10000 | 10000 |

Both variables are nonnegative. This contradiction proves the
infinite range. The table is obtained by integer expansion in
[the replay](replay_direct.py). Independently [the forward check](check_direct.py)
uses exact finite differences of the cubic in the binomial basis.

## 4. The finite test

Use exactly the comparisons of [S140 §2](EXCEPT.md) on each of the
292 requests, with the special small-request rules below. They concern
a fixed selection and a required integer score, independent of how
that request arose. The program runs the marked symmetric cuts in both
readings, fixed centers, and both insertion searches. In the finite
range it includes the directed and restored plans, the S83 interval
search and the S85 interval search. It can return as soon as the
required score is observed. No optimal value is used.

For clarity, the extra filters in the finite calculation have the
following proof. At \(t=W-1\) use (1). Completing the square in \(u\)
requires
\[
        (7u-224)^2\le224^2-7\cdot96(J+2m),\qquad 4u\ge D.
\]
The unit enumeration uses the integer square root and restricts the
loop to this interval. The edge enumeration first rejects \(D>4L\),
then tests the concave quadratic at the maximizer nearest 32 in the
remaining interval before visiting individual edge counts. It uses
the ordinary tests even at counts the square-root filter could remove.

The preliminary comparisons of [S99](SHORT_RUNS.md) and
[S106](FIVE.md) bound \(J\), the required incidence, and the two
directed marked credits. Apply [S137 §3](BUDGET.md), including the
second incidence test, and [S133 §2](EXTENDED.md) for the isolated
run bounds. At small requests the same comparisons include
[S128](CENTER_CIRCLES.md), [S129](SLACK.md), [S130](BLOCKED_CENTERS.md),
[S131](TWELVE.md), [S132](RETAIN.md), [S134](RING.md),
[S135](GAPS.md) and [S139](MIXED_GAPS.md) in their indicated ranges.
The implementation checks the preconditions before using a sharper
bound. A unit-count tie before the detailed step is admitted at 64.
The cyclic tests were specified in Section 1. The older requests
below 61 and the extra-population cases of S141 and S142 are unused.

The plan searches are polynomial by the cited constructions. In
particular, the products of units and shifts are polynomial-size
lists, interval searches use a bounded number of states per pair,
and the verification computations do not run on a user's input.

## 5. Reproduction and status

Work in SquareFold with assertions on. The commands for the
integer range are independent of the circular prefix calculations.

~~~sh
mkdir -p .scratch
for src in coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
for src in lift_units lift_edges
do
    clang++ -O3 -std=c++17 "$src.cpp" -o ".scratch/$src" || exit 1
done
python3 check_direct.py
python3 replay_direct.py
python3 audit_direct_ties.py
clang++ -O3 -std=c++17 exact.cpp -o .scratch/exact
for n in $(seq 1 15); do .scratch/exact "$n" > ".scratch/table$n"; done
python3 audit_direct.py
~~~

Both algebraic calculations passed. The driver was checked against
all 65,534 nonempty binary words through length 15 by independent
optima and a fresh pairwise score. The selection check covered
2,532 inputs. The additional tests checked 232 driver results,
1,847 individual plan walks, and 72 small-population folds.
These are implementation tests.

Both exhaustive comparisons rejected every one of the 292 requests
as a possible counterexample. The unit calculation visited 11,660
distinct detailed keys and 214,367,988,811 detailed profiles. The
edge calculation visited 11,632 and 214,356,967,790 respectively.
Both reached a maximum directed count of 34. The entire difference
comes from trying both names for X when the unit counts agree at
capacity 64, where the driver uses the smaller population as X.
[The tie audit](audit_direct_ties.py) compared the counts and
undominated bounds for all 28 additional keys with both programs.
The counts agree and sum to 11,021,021 profiles.

All 64 classes at 26 passed, with all 1,704,774 residual leaves
checked again by scalar replay. Together these computations prove
the stated ratio. See the [verification guide](proof/README.md)
and [manuscript](paper/square-hp.tex).

# Separating two kinds of marked centers

**S104.** Let \(m\le M\) count H residues on the two index parities
of a finite linear HP word. A fold on the ordinary four-neighbor
square lattice is an injective unit-step walk with both ends free.
Score one for each pair of adjacent H's at nonconsecutive indices.
Let \(V\) denote the score of [solve.best](solve.py).

**Theorem.** On every input the deterministic polynomial algorithm
achieves
\[
                    V\ge0.34804\,\mathrm{OPT}-1.95336.
\]
Retain all earlier guarantees, including [S103](TARGET_COUNTS.md).
The following thresholds give ratios **without subtraction**.

| Minimum \(m\) | Fraction of optimum |
|---:|---:|
| 24,023 | 34.800% |
| 30,719 | 34.801% |
| 42,272 | 34.802% |
| 84,543 | 34.803% |

Take the degree bound \(U_*=\min_i(2h_i+e_i)\) with \(h_i\) H sites
and \(e_i\) H ends on parity \(i\). Let
\(d=4\lceil3U_*/8\rceil-3m\), which lies in \(\{0,\dots,6\}\).
For **three eighths with no additive loss**, either condition suffices
at all sizes.
\[
 \begin{aligned}
 M&\ge\lceil1.206m\rceil + 5+d+[d\ge5],\\
 M&\ge\lceil1.207m\rceil + 5+d.
 \end{aligned}
\]
At \(m\ge4096\), \(M\ge\lceil1.206m\rceil+1+d\) suffices. Thus
the largest offset in this last condition is seven. The unrestricted
three-eighths question remains open.

## 1. Seven bounds on the same construction

Use the [S100 construction](OPEN_PAIRS.md) unchanged on the selected
H's of two parities X and Y. Write \(\gamma_r\) for the number of
excluded X doubles in direction \(r\) and \(\gamma=\max_r\gamma_r\).
Let \(J\) count X centers with a selected incoming neighbor over the
two directed readings, and \(B\) the subcount having **no** selected
neighbor on the other side. Thus \(J-B\) counts centers with both
neighbors selected. A center here is the last site of an X unit.

In the symmetric reading \(r\), let \(P_r\) sum the full marked-unit
bonus matrix over the Cartesian product of X and Y units. Write
\(D=\max_r(G_r+4q_r)\) as in [S100 Section 2](OPEN_PAIRS.md#2-bounding-three-counts-from-the-same-runs).
Here \(G_r\) is the net symmetric credit and \(q_r\) the count of
directed selected HH edges. In particular \(P_r\le D\).

For either direction \(r\) and the opposite direction \(-r\), each
row certifies
\[
 (\lambda\gamma_r+\mu J+\nu B)^2
      \ \le\ F\,\frac{pP_r+(20-p)P_{-r}}{20}\ \le\ FD.        \tag{1}
\]
The first row uses \(J-B\) directly. Its coefficient of \(B\)
is negative, but its count is nonnegative on every generator.

| \(\lambda\) | \(\mu\) | \(\nu\) | \(F\) | \(p\) | Subdivision nodes | Replay supports |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 2 | −2 | 124 | 6 | 11 | 63 |
| 6 | 1 | 1 | 65 | 9 | 233 | 127 |
| 20 | 3 | 4 | 726 | 8 | 145 | 255 |
| 20 | 3 | 5 | 776 | 8 | 171 | 63 |
| 20 | 4 | 5 | 879 | 8 | 121 | 63 |
| 10 | 2 | 2 | 206 | 9 | 119 | 127 |
| 10 | 1 | 2 | 159 | 8 | 281 | 191 |

Here is the reduction to a finite check. Decompose the selected HH
edges into maximal consecutive runs, retaining the parities of
the end extensions at spacing two. By S100, the four histograms
and the counts on the left are additive. Four more edges in a run
of length at least nine give a fixed increment. Use the S100
generators through 12 edges and that increment. If a generator's
linear count vanishes, dropping it can only lower the right side,
since every matrix entry is nonnegative.

For the remaining generators divide each polarized entry of the
right side by the two linear counts. The resulting symmetric
matrix must have quadratic form at least one on the probability
simplex. This suffices by taking the multiplicities weighted by
the linear counts and normalizing. [The first program](check_joint.py)
generates literal runs and applies the exact subdivision of
[S100](OPEN_PAIRS.md#exact-quadratic-checks). The [replay](replay_joint.py)
uses the offset formulas and checks the stationary points on all
potential minimal supports. The first calculation keeps 160 active
generators on the first row and 166 on each other row. The replay
combines directional counts, leaving 155 and 160 respectively.
Both calculations are rational. Taking the direction maximizing
\(\gamma_r\) proves all seven inequalities for \(\gamma\).

## 2. Using a signed coefficient

Normalize as in [S100 Section 3](OPEN_PAIRS.md#3-combining-the-bounds-at-every-size).
The directed inequality bounds from above the expression
\[
                 2(E-Bk)+(x-\gamma)(H-3k-J+B),                 \tag{2}
\]
where \(x\) counts X doubles and \(k\) counts Y singletons, both
normalized by \(m\). For an interval box let \(l\le x,\ k\le k_1\)
and let \(E_0\le E\), \(D\le D_1\), \(\gamma\le R\), \(B\le B_1\),
\(J\le J_1\) be the same bounds as in S100. Put
\[
     g=(l-R)_+,\qquad h=H-3k_1-J_1,\qquad v=2k_1-g .
\]
Use this test only for \(h\ge0\). A lower bound on (2) is
\(2E_0+gh-v_+ B_1\). For each row in (1) choose \(s\ge0\) with
\[
  \lambda s\le h,\qquad \mu s\le g,\qquad
  \begin{cases}
     \nu s\le v_+ & \nu>0,\\
     (-\nu)s\le(-v)_+ & \nu<0.
  \end{cases}
\]
We may **increase** the lower bound by
\[
       s\big(\lambda R+\mu J_1+\nu_+ B_1-\sqrt{FD_1}\big)_+ . \tag{3}
\]
Take the best increase, without adding the rows.

Indeed \(s=0\) if \(g=0\). Otherwise the excess over the base
is at least
\[
 h(R-\gamma)+g(J_1-J)+v_+(B_1-B)+(-v)_+B .
\]
For positive \(\nu\) use the third term, and for negative \(\nu\)
use the fourth. The constraints on \(s\) and (1) give (3).
The fourth term matters when there are few Y singletons. There
the negative coefficient keeps centers counted by \(B\) from
incurring the cost of a center with neighbors on both sides.

## 3. Comparisons

Use [S100](OPEN_PAIRS.md#3-combining-the-bounds-at-every-size)
for the ordinary selection. For each row suppose \(V\le Tm-c\),
with \(V\) here the score from the ordinary selection on reaching it.
For \(c=1.25\) use the general allowance of
[S98](ONE_SPONSOR.md#ordinary-selection),
\(C(w)=P+Z(w-(2c-1)(a_0+b_0))_+\) and
\(P_0=8u+(4-4c)a_0\) in S100 (4). The coefficient \(4-4c\le0\)
permits replacing the actual slot count by its lower bound \(a_0\).
The other rows use \(c=1\). The equal-unit case is covered by the
S100 square-root bound. A separate three-eighths success handles
any early return or use of a sufficient surplus.

| Minimum \(m\) | \(T\) | \(c\) | First boxes | Replay boxes |
|---:|---:|---:|---:|---:|
| 2,048 | 0.69602 | 1 | 49,497 | 53,947 |
| 4,096 | 0.69605 | 1 | 42,869 | 47,183 |
| 8,192 | 0.69606 | 1 | 22,941 | 25,759 |
| 12,288 | 0.69607 | 1 | 41,341 | 45,873 |
| 24,576 | 0.69608 | 1.25 | 89,497 | 97,329 |
| 30,720 | 0.69608 | 1 | 198,897 | 229,191 |

For surplus use the comparisons of [S103](TARGET_COUNTS.md#3-arbitrarily-large-inputs)
with exactly the same \(d\), now applying (3). The sample count is
\(\lceil N_0m\rceil+o_d\). Choose the least sufficient count among
all applicable rows including those of S103. The small-size table
of S103 satisfies the two stated all-size conditions by direct
comparison, and the S103 prefix proof applies through 24.

| Minimum \(m\) | \(N_0\) | Offsets for \(d=0,\ldots,6\) | First boxes | Replay boxes |
|---:|---:|---|---:|---:|
| 256 | 1.207 | 5, 6, 7, 8, 9, 10, 11 | 11,863 | 10,011 |
| 256 | 1.206 | 5, 6, 7, 8, 9, 11, 12 | 28,055 | 24,695 |
| 512 | 1.207 | 4, 5, 6, 7, 8, 9, 10 | 14,651 | 12,781 |
| 512 | 1.206 | 4, 5, 6, 7, 8, 10, 11 | 65,279 | 57,485 |
| 1,024 | 1.206 | 3, 4, 5, 6, 7, 9, 10 | 87,047 | 78,797 |
| 4,096 | 1.206 | 1, 2, 3, 4, 5, 6, 7 | 67,147 | 59,797 |

The first program takes the greatest admissible multiplier rounded
down and evaluates (3). The replay uses zero and that multiplier,
adding \(s(\lambda R+\mu J+\nu B-\sqrt{FD_1})\) to the expression
with \(x-\gamma\) replaced by \(g\). This lower bound follows from
\(\lambda s\le h\) and (1). It minimizes the affine result over
both endpoints of the \(J,B\) intervals separately. The independent
quartering and bisection methods, scales and outward rounding are
as in S100. All boxes are excluded.

## 4. Integer consequences and validation

At \(m\le24\) the S103 ratio suffices. Otherwise put
\(U=2m+1+[M>m]\). Use the greatest of the S99 integer bounds against
\(U\), 19 from S103, and \(\lfloor Tm-c\rfloor+1\) from each
applicable ordinary row of S100 and Section 3. This comparison is
needed only if three eighths has not already been attained.

For \(25\le m<100000\), the first calculation using \(U=2m+2\)
has maximum loss \(1.95336\) at \(m=1516\). The replay tests both
capacities by excluding every failed integer score for
\(51\le U\le200002\). It also checks the four multiplicative
thresholds against the applicable ordinary rows. For \(m\ge100000\)
use \(V>0.69608m-1\), which is stronger than both
\(0.34804(2m+2)-1.95336\) and \(0.34803(2m+2)\). This proves the
claims at all sizes.

The drawing geometry and search are unchanged. The solver uses
the new sample counts in [target_counts.py](target_counts.py)
and retains the old choices when they give a smaller sufficient
count. The boundary audit tested 2,187 sample choices and 130
walks totaling 6,698 contacts. Three additional physical walks at
\(m=258,514,1026\), each at a new surplus boundary with both
minority ends H, scored 416, 731 and 1,247. The score and geometry
checks use the original indices. External review and formal
verification remain pending.

Run with assertions enabled from SquareFold.

~~~sh
python3 check_joint.py
python3 replay_joint.py
python3 audit_target_counts.py
python3 check_open_counts.py
python3 replay_open_counts.py
~~~

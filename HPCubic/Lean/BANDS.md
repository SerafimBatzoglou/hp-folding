# The comparison between the two cubic constructions

[layouts_suffice](CubicHP/Ledger.lean) proves the 199/500 theorem
conditional on the following input. Two programs must output actual
folds in polynomial time and compute their scores. Above the minority
cutoff they must satisfy the mixed and circular estimates below, with
one shared price. This document describes the checked deductions from
those inputs. The drawing and finite recurrence proofs are still open.

## Mixed readings

For each piece let a count secondary letters, p denote three times the
price before a loan, and v be the doubled payment. The list receives
one unit of credit at its start. Thereafter a piece receives one
unit if the preceding piece paid positively, zero otherwise.
Assume the two local estimates

* \(3a+1\le p+10v\) for \(v>0\),
* \(3a\le p+\mathrm{credit}\) for \(v=0\).

A positive piece leaves one unit, a zero piece leaves none. Induction
in [charge](CubicHP/Ledger.lean) bounds three times the entire
secondary count by the total price plus ten times the total payment
plus the initial credit. Thus for two lists with \(k-d\) secondary
letters, total price P and payment V we have
\[
                3k\le3d+P+10V+2.
\]
The drawing must give \(3(k+d)+V\le 2(m+2424)\) for actual score m.

## Circular choices and their prices

Each parity has eight tilings, one per table size, high or low price
and direction of reading. Write G for the summed gain, D for net
deletions and \(N=k-D\) for the edited marker count of a choice.
Assume N positive and actual circular score c satisfying
\[
 c+232\ \ge\ 3k/2+\frac{N_1G_0+N_0G_1}{N_0+N_1}
\]
for every pair. In addition the two directional price sums on the
respective parities must satisfy the three lower bounds in
[ROW_BANDS Section 3](../ROW_BANDS.md), using \(Y=P/3\), for both
assignments of high and low. These bounds are the fields of
[Graph](CubicHP/Bands.lean). They are still to be proved for the
physical tilings.

[TilePrices](CubicHP/TilePrices.lean) records 14 columns including
the separate return at 15. A tile must satisfy the physical restrictions
in that file on \(g=2G_{\rm tile}\) and its signed edit count.
The integer endpoint inequalities follow for every allowed pair,
including unbounded ordinary g, by integer arithmetic in Lean.
The two nontrivial endpoints at \(\tau=921/10000\) are
\[
 2237L\le30000g-5526D_{\rm tile},\qquad
 4079H\le50000g+9210D_{\rm tile}.
\]
On each interval the desired inequality is affine in the balancing
parameter. A sign split on the coefficient proves it from the two
endpoints. [RowTotals](CubicHP/RowTotals.lean) sums these inequalities
on each choice separately. The proof also gets \(G\ge\tau D\).

## Choosing the sign and eliminating the multiplier

The high-gain case \(15921k\le10000(c+232)\) suffices immediately.
Otherwise [Balance](CubicHP/Balance.lean) maximizes
\((G-\tau k)/N\) on each parity. The maxima sum to a negative number
and both are at least \(-\tau\). Use the larger parity for high and
its maximum clipped below at zero for w. Thus \(0\le w\le\tau\).
Each high choice has \(G+wD\le(\tau+w)k\), and each low choice
has \(G-wD\le(\tau-w)k\).

[Bands](CubicHP/Bands.lean) checks all three ranges, splitting at
\(z=1/24\) and \(x=1/12\). The first two use the price multiplier
\(1/24\) on both rows. In the last range let H and L denote the
two directional sums on the respective rows. We have
\[
 b_H H\le4(\tau+w)k,\qquad b_L L\le4(\tau-w)k,\qquad
 b_H=(1/2-w)/5,\quad b_L=1/6-w.
\]
A direct algebraic bound replaces the derivative calculation in
[TAPER_BOUND](../TAPER_BOUND.md). Throughout this range the high
inequality gives \(H\le10k\), and the low gives \(L\le k\).
Consequently \(H/5+2L\le4k\). Both multipliers equal x at x.
Add the high inequality to twice the low one and rearrange to get
\[
  x(H+2L)\le4(3\tau-x)k+(w-x)(H/5+2L-4k)
             \le4(3\tau-x)k .
\]
In every range the corresponding lower bound from Graph now yields
the precise integer [PriceBound](CubicHP/Reduction.lean). This
completes the comparison, followed by the existing cutoff proof.

The optional test `python3 -B check_prices.py` compares all 56 entries
with the Python solver and checks 5,376 instances independently with
rational arithmetic. The Lean calculation has no dependency on Python.

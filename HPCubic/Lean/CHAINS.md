# From the actual optimizer to numerical mark sequences

The [last local test](CubicHP/MarkChain.lean) is the implication
`Chain.Bound`. Its hypotheses are proved from the
[optimizer](OPTIMIZER.md) for every potential failure. The implication
itself is proved in [TRIALS](TRIALS.md). It contains no fold, timestamp, menu computation or
word parameter. Only the indices from zero through the final mark
are used.

## The rectangle implication

For threshold t use the following columns.

| t | I(t) | J(t) |
|---|---|---|
| 0 | 2 | 2 |
| 1 | 3 | 3 |
| 2, 3 | 3 | 4 |
| 4 | 4 | 5 |
| 5 through 17 | t+3 | t+3 |
| 18, 19 | t+2 | 20 |
| 20 and above | \(\lfloor(t+28)/3\rfloor+6\) | I(t)−2 |

More than I available sites followed by more than J secondary H's
suffice for doubled payment greater than t at any phase. Use the
last \(I+1\) sites, numbering from zero. For a start at a, omit
\(q=I-a\) sites. The following choices are checked in
[Rectangle](CubicHP/Rectangle.lean).

* Through t=4 use a tip of strength one or two, the five-contact
  action or the seven-contact action.
* From 5 through 17 choose the rank-two start among positions one
  through four. At the first two positions a tip of size q earns q.
  At the last two a long single earns \(q+2\).
* At 18 choose among the same positions. At position one use the
  tip of size 19. Else take the cheaper double with \(h=q-2\).
* From 19 on choose rank two among positions two through five. Set
  \(h=\min(q-2,I-5)\) and take the cheaper double. There is room for
  both reserves, h+2 early omitted sites and h+4 later witnesses.
  The fee leaves \(6h-16-3q>t\).

Let the last available site be d and the last site of the supply be
n in zero-based indexing. For spread \(e=n-d\), use the table at
\(t+3e\) since there are e additional omissions. The required early
sites remain available. The later witnesses may come from any of
the targets d through n. A positive payment implies the menu's
omission limits of 3 for the five, 4 for the seven, and 37 for the
long single. The new action uses its own reserves after the prefix
already paid. [Spread](CubicHP/Spread.lean) proves legality and
the payment comparison. For an empty final target, move the end
back one, use monotonicity of both columns and append an ordinary
site. [Pool](CubicHP/Pool.lean) proves the disjunction below for
arbitrary prefixes.

## Indexed form

Write \(b_j\) for the number of sites through mark j (a target of
length at least three), \(y_j\) for its length, \(v_j\) for the prefix
optimum, \(E_j\) for the excess of three times the secondary count
over prices in thirds, and \(R_j\) for the number of gaps at least
two through mark j. All counters start at zero. The first position
is at least two, positions increase strictly, and payments do not
decrease. Each mark adds \(3y_j-6\) or \(3y_j-8\) to E. Unmarked
entries do not change E or R.
[MarkRanks](CubicHP/MarkRanks.lean) proves these reindexing rules.

For \(m<i\le j\), set \(z=v_j-v_m+3(b_j-b_i)\). Then either
\(b_i-b_m\le I(z)\) or the supply from i through j is at most
\(J(z)\). For a single mark this bounds its length. For a pool,
the second alternative implies
\[
 E_j+6(j-i+1)+2R_j\le E_{i-1}+2R_i+3J(z).
\]
The prefix bound is
\[
 E_j+6j+2R_j\le3\lfloor5b_j/3\rfloor .
\]
Here is the accounting behind both formulas. Pay six units per
mark and two extra for each wide gap. The extra two come from the
next mark's bonus or a short entry in the gap. Maintain two units
of prepaid credit whenever the last nonempty entry is a singleton
or the immediately preceding entry has length two. A new singleton
or two supplies this credit. Empty entries preserve the singleton
bit and discard the length-two credit because a later mark then
qualifies for a bonus. A mark clears the credit. If an initial
singleton bit came from outside the piece, the loan adds a site,
covering the two units by the stronger original capacity. For a
pool, start the accounting immediately after mark i, charging only
six for i itself. [WideGaps](CubicHP/WideGaps.lean) checks the
invariant and [MarkFacts](CubicHP/MarkFacts.lean) derives the bounds.

## Short gaps and the score-six case

For \(m<i<j\) with \(b_m+2\le b_i\) and \(q=b_j-b_i\le3\),
a length of at least \(q+2\) at j pays \(v_m+q+2\) in total, or
\(v_m+q+4\) for length at least \(q+3\). In the latter case use the
unit offer for a direct three at i and the boost otherwise. The
[proof](CubicHP/Coupled.lean) works with intervening marks.

When the optimum through three consecutive sites is at most six,
their total secondary length is at most 25. At early indices this
follows from prefix capacity. Later, the single-target rectangle
bounds each by nine. For a nine, any rank-two start with 5, 6 or 7
omissions pays more than six by a long single or tip. At most one
residue class of endpoints escapes all three tests. Thus at most
one of the three lengths reaches nine. For three marks the excess
contribution is at most \(3\cdot25-18=57\).
[ThreeMarks](CubicHP/ThreeMarks.lean) proves this for every starting
phase, including the first three marks required in the induction.

## Final reduction

If the prefix score at a mark is zero, the one-level tip forces
the mark into the first two sites, and the prefix bound gives excess
at most one. In a failure at positive total score the final excess
is at least ten. The last mark therefore has positive prefix score.
Its excess equals the full excess, while its prefix score is no
larger than the full payment. Consequently
\(E_n+1\le10v_n\) for numerical chains satisfying the above tests
and [score ceilings](OPTIMIZER.md) finishes the mixed certificate.
[The first-failure induction](TRIALS.md) proves this for all such
chains. The existing C++ replay has not been used as an axiom.

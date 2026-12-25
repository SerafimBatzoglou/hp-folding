# Exact optimization of the physical rows

Fix a parity, a reading direction and one of the four price tables
in [ROW_BANDS](../ROW_BANDS.md). For every finite word, the algorithm
below returns a partition of its physical interval row. Every block
has a rule number and a price. The sum of the prices is precisely
the largest bound in [Interval.Can](CubicHP/IntervalOffers.lean).
The plan and its price can be computed in polynomial time from the
HP word. These are unconditional statements.

## Which rules are optimized

[RowPatterns](CubicHP/RowPatterns.lean) takes the 67 regular rules
and the eight special rules used by [physical expansion](INTERVALS.md).
The remaining compressed rules were already derived from these.
The optimizer need only consider this subset of the original
Python menu. It maximizes the price for the chosen table.

A mask matches the corresponding bit of the letter, with long
empty 10 treated as empty 0, or accepts any letter for a wildcard.
Induction on the masks proves that a match consumes exactly the
specified block. For the other eight rules use these tests.
Here * means one arbitrary physical letter, S is 0 or 1, L is
any other letter, and R is a string of zero or more L's followed
by one S. Each pattern consumes the whole block.

| Rule | Pattern | Original price column |
|---|---|---|
| 1 | {4,5,15} R | 35 |
| 2 | 2 * R | ordinary 15 |
| 3 | * {3,13} L R | 70 |
| 4 | {3,13} S | 70 |
| 5 | 10 2 * | ordinary 15 |
| 6 | 10 {7,17} 1 | 70 |
| 7 | 2 0 2 * | ordinary 15 |
| 8 | {3,13} 10 {3,13} * | 50 |

Induction on the remaining letters proves that the reset test
stops at the first short interval and succeeds precisely when that
interval is last. In rule 3 the first long interval is compulsory.
The theorems `sound` and `complete` prove both implications between
this catalogue and the physical offer relation. A finite kernel
check proves every catalogue entry has nonempty tests, positive
tag and price at most 111. Tag zero allows any nonempty block of
ordinary intervals at price zero.

## Optimality and traceback

For nonempty B, let b(B) be the maximum eligible price on that
entire block, including the ordinary option. Store a maximizing
tag. [RowOpt](CubicHP/RowOpt.lean) uses

\[
 D(\varnothing)=0,\qquad
 D(S)=\max_{S=BT,\ B\ne\varnothing} (b(B)+D(T)).
\]

The cache for S contains D on every suffix in order, including
the final empty suffix. At a nonempty S, width i+1 uses entry i
of the cache for the tail of S. Induction on S proves this
lookup formula, with zero beyond the last position. The indexed
maximum takes the largest width on ties. Strict improvement when
folding the rule list from the right keeps the last maximizing
rule among positive offers.

For every derivation of price n on S and every continuation U,
\(n+D(U)\le D(SU)\). An idle or single-offer block can use all
of S as the first block, with equality for an empty idle prefix.
For a concatenation, apply the right bound with continuation U,
then the left bound with the entire right word followed by U.
Weakening preserves the inequality. The empty continuation proves
the upper bound on every derivable price.

Conversely, [RowTrace](CubicHP/RowTrace.lean) takes a maximizing
width, emits its width, tag and price, and continues at the next
suffix. The width lies between one and the remaining length.
Induction on a step budget at least the remaining length proves
that the blocks concatenate to S and earn D(S). Every tag has
the recorded price and is applicable to its own block. This gives
the reverse inequality, a bound of |S| moves and \(D(S)\le111|S|\).
Zero-width records are reserved for past-the-end queries.

## Time on the verified machine

* [RowSource](CubicHP/RowSource.lean) finds the two retained ranks
  by prefix counts and reads their actual timestamps. The direct
  bits and the capped intervening run length determine a crossing.
  Consecutive ranks give a short or long empty. Reversal changes
  the index and swaps the two endpoint bits. Every result is at
  most 18, including zero outside the word.
* [RowRead](CubicHP/RowRead.lean) implements letter tests by finite
  lookup and arbitrary waits by testing the last letter and all
  preceding indices. The catalogue length is constant.
* [RowCache](CubicHP/RowCache.lean) encodes each price in unary,
  paired with the rest of the tape. Pairing doubles only the
  first component and adds one delimiter. For a row of length n
  the entire cache needs at most \((222n+1)(n+1)+1\) bits.
  Repeated second projections reach the requested entry or a
  terminal zero. A first projection reads its price.
* [RowDP](CubicHP/RowDP.lean) builds the cache in n iterations.
  Each iteration reads the preceding cache while maximizing over
  at most n widths. This avoids a tree of recursive subproblems.
* [RowCursor](CubicHP/RowCursor.lean) computes the start of any
  indexed move by accumulating chosen widths, staying at the end
  once reached. The position never exceeds n. Recomputing the
  suffix cache for each query costs polynomial time. Counting the
  positive widths among the first n queries gives the plan length.

`optimize_time` gives machine access to the exact price, plan
length and every field of every record from the original input.
The proof uses the same stack operations and bounded iteration
as the existing single-tape compilation.

## Independent checks and remaining scope

Run `python3 -B check_row_opt.py` in this directory after building.
[CheckRowOpt](CheckRowOpt.lean) emits the actual Lean moves.
The [replay](check_row_opt.py) calculates maxima left to right
with an independent prefix recurrence. It recognizes waiting
rules backwards, checks the returned partition and each local
price, and asks the original Python optimizer for a full-span
offer paying at least that amount. It reads the fixed masks from
Lean. The earlier [interval replay](check_intervals.py) checks
those masks against the physical recurrence separately.

All 1,364 cases passed on four tables, including empty rows, every
one- and two-letter row, overlaps, mixed waits, long waits and a
witness embedded for each regular rule. The 2,956 selected moves
included 1,828 paid moves and 47 distinct paid tags, including
all eight special tags. These counts describe the test set.

[plans_suffice](CubicHP/RowTrace.lean) now requires realizing the
computed plan prices on the same tilings used for the circular
cuts. The optimizer does not itself certify that the edits can be
drawn, that the proposed contacts survive or that the resulting
walk can be output in polynomial time.

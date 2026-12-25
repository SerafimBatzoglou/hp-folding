# Physical expansion of all 85 rules

[IntervalRules.expansion](CubicHP/IntervalRules.lean) proves that every
score obtained by the compressed grammar on a fixed line is available
as a sum of offers on **actual consecutive marker intervals**.
The theorem holds for every finite word, both parities, both directions,
and all four price tables. This is the price expansion in
[ROW_BANDS Section 3](../ROW_BANDS.md). The subsequent realization of
these offers by marker edits and cubic lattice routes remains open.

## The physical word

Choose the retained times of one parity. Marker rank counts earlier
sites of this parity, and inverse rank locates the site in the original
retained list. A pair of sites with no intervening site of its parity
therefore gives consecutive ranks. Between ranks \(q,q+1\), write the
following physical letter.

* For consecutive retained H's use 0 for backbone difference two and
  10 for a larger gap. Neither interval has a retained H between its
  endpoints.
* Otherwise use the crossing code of [TILES](../TILES.md), retaining
  the extra ten on crossings of at least three intervening H's. Use
  the direct bits of the first and last intervening steps.

The reverse reading reverses this list and swaps entry and exit bits.
[IntervalRanks](CubicHP/IntervalRanks.lean) defines these words explicitly
and proves each has length \(k-1\) with subtraction truncated at zero.

A single compressed 0 expands to one physical letter in \(\{0,10\}\).
A compressed 9 expands to any list of at least two such letters.
Crossings expand to themselves. For each full pair in [RUNS](RUNS.md),
the even line sees its whole even run of empty intervals followed by the
crossing of the odd run. The odd line sees the crossing of the even run
followed by all the empties of the odd run. This is the calculation in
[IntervalBlocks](CubicHP/IntervalBlocks.lean). At consecutive switches
the boundary markers agree. Hence the expansions concatenate to one
contiguous part of the physical word. Reversal commutes with expansion,
and initial and final intervals can always be left ordinary. This proves
[Interval.physical](CubicHP/IntervalLines.lean), also for no switches.

## Offers on the actual row

[IntervalOffers](CubicHP/IntervalOffers.lean) defines the permitted
offers. An ordinary stretch earns zero. We can concatenate offers
and lower a guaranteed price. Thus it suffices to replace each
compressed match separately using disjoint intervals of its own
expansion. A match consumes the initial letters of the current
compressed input. Induction on the masks splits the physical word
at the same block boundary. Induction on the tiling then adds the
credits of the replacements. These are the two steps in
[Unpack.take](CubicHP/IntervalMatch.lean) and
[Unpack.earns](CubicHP/IntervalOffers.lean).

For 67 rules the physical test takes one actual interval per mask,
identifying long empty 10 with 0. It uses exactly the prices of the
graph dictionary, including the distinct return column. Only leading
stars and a possible final star can accept a multiple empty. For a
leading star take the last available interval before the remaining
match, working back through all leading stars. For a trailing star
take the first available interval. Every other mask excludes 9 and
thus consumes one interval. In particular Z still means a single
empty and S cannot swallow two. [Opened.middle](CubicHP/IntervalMatch.lean)
formalizes this argument.

## The other 18 rules

The remaining masks and their exact four prices are checked against
an explicit list in [IntervalRules](CubicHP/IntervalRules.lean).
Numbers here are the old price columns. A reset is the first physical
letter equal to 0 or 1 after the required prefix. A long empty 10
does not reset. See [IntervalReset](CubicHP/IntervalReset.lean) and
[IntervalSpecial](CubicHP/IntervalSpecial.lean).

* **Two singleton crossings.** For 2, an empty block, 2, and a
  continuation, take the first interval of the continuation. A final
  long empty before the second 2 supplies a pad. One short empty
  supplies the across route. At least two empties ending short allow
  a join, starting the search for the reset after the first empty.
  All give at least ordinary 15. This handles both final masks.
* **Waiting.** On a 4 or 5 followed eventually by a 1, extend to the
  first reset for 35. For an 8 the ordinary direct offer already
  gives 35. After 2 and any following interval, reset from there
  for ordinary 15. For a 3 with a predecessor, an immediate reset
  gives a pad, otherwise delay until the first reset for 70.
  This covers the empty-block variants and all eleven remaining
  wildcard waits. Unused suffixes stay ordinary. The proof works
  for unbounded physical waiting times.
* **3071.** With one empty, a short reset after the 3 or a long
  predecessor before the 7 gives 70. With at least two, pad the 3
  using the first empty and bend into the 7 using the last. Ordinary
  15 plus 50 covers low 65 on both price scales.
* **5071.** If the last empty is long, pad the 7 using that interval.
  Otherwise extend the 5 to the first reset and use the ordinary
  direct 7. Both give 70 or its equivalent in the new tables.
* **303 followed by a wildcard.** With one empty take a short pad
  or the long spaced route. With several empties use the first to
  pad and the last to exchange on the second 3. Ordinary 15 plus
  35 covers low 50.

The split-credit inequalities are separately reduced for every table.
No monotonicity in the old column number is assumed.

## Adversarial replay and scope

Run `python3 -B check_intervals.py` after building. The program reads
the actual masks and prices from [CheckIntervals](CheckIntervals.lean).
It synthesizes retained times and runs the original [tiles.optimize](../tiles.py)
recurrence. It checks for an individual full-span offer paying the
promised amount, even if the dynamic program chooses something else.
All 24,396 regular cases and 5,896 special cases passed. The regular
cases exhaust the physical alphabet per matching mask. The special
cases sample waiting lists, including long and mixed lists. In the
initial test, an 8 followed by a terminal short empty had no full-span
lead offer. The proof now uses the ordinary direct 8 and leaves the
rest unused. A comparison only with the final optimum would have
missed that difference.

[intervals_suffice](CubicHP/IntervalProof.lean) requires row prices
covering these physical offers and all the previous cut conditions
on those same tilings. The offer definitions state the interval
requirements. Proofs of drawn contacts, injectivity, and polynomial
time for the circular solver still have to follow.

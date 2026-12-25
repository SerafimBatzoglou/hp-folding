# A uniform bound for up to seven runs of each color

This computer-assisted proof has two parts. An exact calculation on
circles of 42 and 46 tokens gives a matching estimate for circles of
**unbounded** length. A geometric construction converts this estimate
into a three-eighths HP guarantee, including the endpoint corrections.

## Statement for HP words

Assume no HH. Read the H's in circular order, colored X and Y by
index parity. A run is a maximal consecutive list of a single color
in this **H list**, with the beginning and end merged if appropriate.
The distances below are ordinary linear index distances in the
original HP word. Suppose

1. there are at most seven runs of each color,
2. all X pairs are at distance at least four and all X-Y pairs
   at distance at least five,
3. either all X pairs are at distance at least six or each Y has
   another Y at distance two.

Then the polynomial algorithm [solve.py](solve.py) achieves at least
\(3\,\mathrm{OPT}/8\) contacts with free ends and no additive loss.
For example, the seven Y runs can each be an arbitrarily long HPH
repetition while X spacings within runs are arbitrary even integers
at least four. There is no required ratio between individual run
lengths or between total parity counts. The tails may be empty.

## Scaling and losses

On a binary circular **token** list \(W\), let \(F(W)\) be the largest
number of nested opposite pairs as in [CAPACITY.md](CAPACITY.md).
Use one token per position here. Write \(u(W)=\#Y-F(W)\). Adding
an X can only decrease \(u\), by at most one. Adding a Y can only
increase \(u\), by at most one. This follows by restricting a matching
to the old positions or keeping an old matching.

If \(kW\) replaces each token by \(k\) consecutive copies, then
\[
                  F(kW)=k F(W), \qquad u(kW)=k u(W).
\]
This scaling argument is related to [Remark 4 of *Upper bounds for
the necklace folding problems*](https://arxiv.org/pdf/2005.12603#page=4).
We include the proof with unequal counts. A matching lifts by using
the copies in reverse order at the other endpoint. Conversely project
a matching onto the original tokens. Its bipartite multigraph has
maximum degree at most \(k\). It splits into \(k\) matchings. Indeed,
pad the two parts to equal size with isolated vertices, join degree
deficits arbitrarily to obtain a regular multigraph, then peel off
perfect matchings. For each positive residual degree the neighbors of
every left subset are at least as numerous by counting incident edges,
so Hall's theorem applies. Remove the padding edges. Within each
matching every old position is used at most once. The cyclic order of
its surviving copies is the original order, so the matching remains
nested. This proves the reverse inequality. We can thus measure run
lengths in rational units by clearing common denominators. The same
monotonicity and loss bounds apply per unit.

## Two finite lemmas

For every circular order of the given counts with at most seven
runs of each color we have the following bounds.

| X tokens | Y tokens | lower bound on F | upper bound on u |
|---:|---:|---:|---:|
|26|16|14|2|
|27|19|16|3|

The finite proof and replay are specified below.

**Rounding lemma.** For any such run limit, with \(2m\) X tokens
and \(m\) Y tokens for arbitrary \(m>0\),
\[
                          F\ \ge\ (179/231)m .
\]

Scale lengths by \(33/(2m)\), so that the total X length is 33 and
the total Y length is \(33/2\). Round each X run down. Less than
seven units disappear, so at least 27 remain. Delete any excess
to leave 27. This can only make the uncovered Y length worse.

Round each Y run up. This also can only increase the uncovered Y
length. If the total is at most 19, increase it to 19 by adding Y's
within a run. Otherwise the total is \(19+k\), with \(1\le k\le4\).
Reduce the \(k\) runs with largest upward rounding errors by one
integer unit each. The original upward errors summed to \(5/2+k\).
The \(k\) largest therefore sum to at least \(k(5/2+k)/7\). Relative
to the original rational lengths the Y decreases on the shortened
runs cost at most
\[
          k-k(5/2+k)/7 = k(9-2k)/14\ \le\ 5/7 .
\]
There is no charge for the other runs. More precisely, compare the
original rational word to the final integer word at corresponding
run positions. The only changes that can have made the latter
easier are these Y decreases. This avoids paying for the whole unit
removed from a previously rounded-up run. Zero lengths can be
suppressed and equal neighbors merged. The final circle has at most
seven runs of each color.

By the second finite lemma the final \(u\) is at most three. Before
rounding it was at most \(3+5/7\). Rescale to get
\[
             u(W)\le\frac{2m}{33}\left(3+\frac57\right)
                  =\frac{52m}{231}.
\]
Subtract from \(m\). In particular this is a **strict** improvement
over \(3m/4\), which is important for the free ends.

## From tokens to the exact HP guarantee

Let \(m\) be the smaller H count by parity. The degree bound gives
\(\mathrm{OPT}\le2m+2\). For \(m\le2\) use the
[unrestricted endpoint lemma](DIMERS.md#bounds-and-the-two-smallest-positive-counts).
For larger \(m\) give each X two copies and each Y one, as in
[the geometric theorem](CAPACITY.md). All its costs vanish by the
hypotheses. In estimating the matching size we may first discard
surplus **original H's** to get \(m\) of each color. This cannot
increase the number of runs. The full matching is at least as large
as the restricted one. Apply the geometric theorem on the **full**
list, so any partners at distance two are still available.

It remains to achieve \(\lceil(6m+6)/8\rceil\). For \(m\ge31\)
the rounding lemma alone gives this since
\((179/231-3/4)\cdot31>3/4\). For \(3\le m\le30\), taking the
integer ceiling of the matching bound leaves only
\(5,6,9,10,14,18\).

* At 5 and 6 the small circular enumeration in
  [check_capacity.cpp](check_capacity.cpp) gives \(F=m\), and at
  9 and 10 it gives \(F\ge m-1\).
* At 14 shrink 28 X tokens to 26 and extend 14 Y tokens to 16
  within their runs. The first finite lemma gives \(u\le2\)
  before these changes, hence \(F\ge12\).
* At 18 shrink 36 X tokens to 27 and extend 18 Y tokens to 19.
  The second lemma gives \(u\le3\), hence \(F\ge15\).

In each case these values suffice. The short calculations are
independent of the length of any P run. Neither the rounding nor
the enumeration is needed in the actual folding program.

## Finite proof and independent replay

[round.cpp](round.cpp) enumerates positive compositions of the X and
Y totals into \(r=1,\ldots,7\) parts each. Record the alternating
run lengths beginning at X. One may rotate the X composition to its
lexicographically largest shift and then try all Y compositions.
For each resulting circle try cuts between runs. In the linear
interval, if both exposed runs have different colors, take as many
nested outside pairs as possible, subtracting their number from
both lengths and from the goal. For equal colors branch on which
end run to discard. Stop successfully only after actually consuming
the required number of pairs. Every recursive step is a valid
matching operation, so no proof of optimality of these choices is
needed. Failure on any circle aborts the proof.

[replay_round.cpp](replay_round.cpp) instead starts at any largest
Y run, keeping all ties, and enumerates the two compositions jointly.
For a cut with linear word \(w\), compute the longest common
subsequence with the reversed complement of \(w\). A common
subsequence of length \(2t\) gives at least \(t\) nested opposite
pairs. Indeed the corresponding original indices \(i\) increase
strictly and \(j\) decrease strictly, and \(i=j\) is impossible.
Use the larger of the groups \(i<j\) and \(i>j\), which is nested
and uses distinct positions. The converse follows by reflecting
the \(t\) pairs in the correspondence.

The replay packs the LCS row into a 64-bit unsigned integer. The bit
at position \(j\) is the increase in the row from prefix length
\(j\) to \(j+1\). Equivalently the set bits mark the earliest ends
of subsequences of lengths \(1,2,\ldots\). For a new letter the
earliest end of length \(q\) is the earlier of the old end of
length \(q\) and the first matching position after the old end of
length \(q-1\), starting at zero for \(q=1\). Put
\(B=\mathrm{row}\mathbin{\mathrm{OR}}\mathrm{matches}\) and
\(S=2\,\mathrm{row}+1\). Subtracting \(S\) from \(B\) borrows
from the first set bit in each of these intervals, ending at the
old end for that length. The last interval may have no set bit,
in which case the borrow goes past the mask. Thus the new row is
\(B\mathbin{\mathrm{AND}}\mathrm{NOT}(B-S)\). Counts fit in
46 bits and the unsigned subtraction is defined modulo \(2^{64}\).

[check_round.py](check_round.py) computes the expected search counts
separately by counting rotations of X compositions and using
inclusion-exclusion for the largest-first Y convention. It also
checks the arithmetic and 1,400 actual HP walks.

| runs per color | 26,16 proof | 26,16 replay | 27,19 proof | 27,19 replay |
|---:|---:|---:|---:|---:|
|1|1|1|1|1|
|2|195|200|234|234|
|3|10,500|11,100|16,677|17,550|
|4|262,990|292,100|530,400|579,800|
|5|3,453,450|4,010,050|9,149,400|10,330,450|
|6|26,624,598|32,249,910|93,956,688|110,049,940|
|7|126,626,500|162,577,800|610,569,960|744,103,360|

These are numbers of searches under two different symmetry
conventions. They need not be counts of distinct circles.

## Scope

For arbitrary H orders the same matching bound holds on any
subsequence with at most seven runs of each color, and the same
geometric loss bound applies to the original selected list.
For example, if a full no-HH list can be reduced to such a
subsequence with at least \(m-s\) sites of each color, its fold
has score at least
\[
       \left\lceil 179(m-s)/231\right\rceil -A-B-\min(C,D).
\]
One can compute the largest balanced subsequence under this run
limit by a polynomial DP tracking the first and last colors,
number of changes and both counts. The full matching algorithm
already dominates its matching score. This is a sufficient condition
on arbitrary inputs. It leaves open the worst case of many runs
with substantial weight and the geometric costs of unrestricted
spacings.

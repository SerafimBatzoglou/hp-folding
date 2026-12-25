# Reducing the two remaining maps to indexed computations

[Stack.of_accessors](CubicHP/StackAccessors.lean) is the current open
implication to deterministic APX-hardness. It incorporates the actual
ratio machines. For each source task and approximation algorithm it
suffices to supply two programs for some choice of the finite source
hardware. Each program gets a paired binary input with a unary index
$i$. Its running time must be polynomial in the whole input length for
each fixed rational approximation request, using one program for all
requests.

* For a request and source instance, return a presence bit followed by
  the $i$th bit of the exact HP word if present.
* For a request, source instance and proposed binary walk, return a
  presence bit followed by the $i$th recovered binary candidate if
  present. The order is the original order of the thresholds and their
  graph copies. A failed walk decoding gives the empty list.

A missing position returns the single bit zero. An existing empty
candidate returns the single bit one. The programs must handle all
indices, including positions beyond the end. Their implementation is
open. This note proves why these two calls suffice.

## How many calls suffice?

The word length has the [existing polynomial bound](BINARY_HP.md).
For the candidate list, let $s_i$ be the positive part size at
threshold $i$, and $c_i$ its rounded copy count. Each copy yields one
entry. Thus the list has length $\sum_i c_i$ on successful walk
decoding and length zero on failure. Since $s_i\ge1$,

$$\sum_i c_i\le\sum_i c_i s_i\le
4\,\mathrm{base}\,(r^{100})^J.$$

The right side is bounded by the same component estimate used in
the word proof, hence by the polynomial bounding the word length.
[StackListSize](CubicHP/StackListSize.lean) proves this comparison
with the polynomial evaluated at the source machine's gate bound.
Its input-length argument can be enlarged to the length of the paired
request and query, since all coefficients are nonnegative. This is an
upper bound on the number of calls. No algorithm needs to evaluate
that bounding polynomial.

## Two stopping loops

To [assemble the word](CubicHP/StackAccessors.lean), maintain the
original input and the prefix already collected. Its length supplies
the next index. Append the returned payload and repeat exactly when
the position was present. Before call $i$ the prefix is the first $i$
letters. The first absent position returns no payload. Both the number
of iterations and the maximum state length are polynomial by the word
length bound. Project the final prefix.

To [find the candidate count](CubicHP/StackEntry.lean), maintain the
input and a unary counter initially zero. Use the presence bit for
continuation and increment every time, even on the stopping call.
The counter ends at one more than the exact length. Taking the
predecessor works also for the empty list. The same indexed program
supplies a candidate on demand by dropping its presence bit.
No complete list has to be retained.

## Binary score comparison

In an APX source problem, a score may have polynomial bit length
while being exponentially large. [StackComparison](CubicHP/StackComparison.lean)
and [StackScores](CubicHP/StackScores.lean) compare the encoded scores
without expanding them to unary. Scan from the least significant end,
padding absent bits with zero. Start with the flag true. If the next
bits agree retain the flag. If they differ, replace the flag by the
comparison of these two bits.

For remaining higher parts $p,q$, low bits $a,b$ and old flag $c$,
write $c'$ for the updated flag. Then

$$p<q\ \lor\ (p=q\land c')
\quad\Longleftrightarrow\quad
2p+a<2q+b\ \lor\ (2p+a=2q+b\land c).$$

If $p,q$ differ, their difference dominates the low bits. Otherwise
the rule is exactly the low-bit comparison with ties decided by $c$.
Iteration through the sum of the two bit lengths makes both remaining
parts zero. Thus the final flag is the non-strict comparison of the
original numbers. The program has a single-bit accumulator and uses
[bounded indexing](CubicHP/StackIndex.lean) to read both inputs.

## Selection and tie order

The [original selection](CubicHP/SelectAnswer.lean) processes a list
from right to left, beginning with the feasible APX seed. After $j$
iterations on a list of length $L$, the incumbent is exactly the
original selection on the suffix beginning at $L-j$. Retrieve index
$L-(j+1)$ using truncated subtraction. For $j<L$, replace the incumbent
when that candidate is feasible and no worse in the appropriate
objective direction. The new suffix has one additional element.
At $j=L$ keep the incumbent, as required for the unused extra
iteration in the counted fold. An empty list returns the seed.

The candidate score uses the guarded source routine. The incumbent is
feasible by induction, hence the unguarded call on that input is also
legitimate. Non-strict comparison preserves the first best candidate
in the original order, including ties with the seed. The incumbent's
encoded length never exceeds the source's polynomial bound on feasible
solutions. See [StackBetter](CubicHP/StackBetter.lean) and
[StackBest](CubicHP/StackBest.lean).

[StackCandidates](CubicHP/StackCandidates.lean) identifies this answer
with the original solution function for every binary walk input by
splitting only on the result of the actual walk decoder. Thus both
requested programs, if supplied, give exactly the maps whose
approximation behavior has already been proved.

## Independent finite check

[EmitBest](EmitBest.lean) and [check_best.py](check_best.py) check
16,129 comparisons including zero padding and 3,110 selections in
both objective directions on a test task. Distinct bit strings with
equal scores expose a wrong tie order. The checker also compares 896
letter queries and 9,020 candidate queries, including empty candidates
and out-of-range positions. These checks exercise the comparison,
selection and indexing conventions. They do not supply the missing
algorithms for producing the physical word and recovered candidates.

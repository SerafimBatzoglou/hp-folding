# Short advances that occur together

Consider a finite linear HP string on the ordinary square lattice.
Both ends are free. Only adjacent H sites at nonconsecutive indices
score. As in [S71](DISCOUNT.md), choose any nonconsecutive subset
of H sites and work on the padded circle. Name the two index
parities X and Y.

## A three-eighths theorem for groups

Partition the selection in cyclic order into \(a\) X groups and
\(b\) Y groups, each nonempty and monochromatic. The groups may
occur in **any** order, including several successive groups of
one parity. When consecutive groups have the same parity require
a gap of at least four between them. Within a group mark each
gap between successive H's short for length two and long for any
larger even length. All distances refer to original residues.

**Compatibility.** For every X group and Y group it must be
possible to select a subsequence of the X group having the same
size as the Y group and the same list of short and long gaps
as the **reversed** Y group. The choice may depend on the pair.
Reversing both lists gives the compatibility in the other direction.

**Theorem.** If \(a\ge b>0\), the groups are compatible and
the selected Y count \(y\ge2\), the polynomial candidate
[discount.py](discount.py) attains at least
\[
                         \lceil3(y+1)/4\rceil                       \tag{1}
\]
contacts in an injective unit-step drawing of the complete word.
As usual, for [solve.best](solve.py) a prior exact return or a
score already reaching the \(3/8\) degree test suffices for the
ratio. In particular if all sites of the original minority parity
are selected as Y, this proves \(3\,\mathrm{OPT}/8\) including both
endpoints. The groups do not need to be supplied to the algorithm.

An easy sufficient rule uses a number \(t\). Take X groups of
at least \(t\) sites at successive distances two. Require
\[
             \#\text{sites}+\#\text{long internal gaps}\le t
\]
in each Y group. Starting at one end of an X group, move one
position for each required short gap and two positions for each
long one. This gives compatibility. The Y groups can contain
singletons and can have completely different gap patterns. There
is no upper bound on the number of short gaps in either parity.

## The matching lemma with integral weights

Place \(a\) X and \(b\) Y tokens on a circle with \(a\ge b>0\). Assign
positive integer weights to the Y's of sum \(y\ge2\). Write \(W\) for
the largest weight of a nested opposite-color matching. Then
\[
                              2W>y+1 .                             \tag{2}
\]
In a nested matching one cut has the matched positions ordered
\(i_1,\ldots,i_f,j_f,\ldots,j_1\) with pairs \(i_k,j_k\).

Discard arbitrary X tokens to get \(a=b\). A single run of each
color allows every Y to be matched. Otherwise write the run lengths
as \(X^{x_1}Y^{y_1}\cdots X^{x_r}Y^{y_r}\), with \(r\ge2\).
Use the two-copy tile calculation of [S33](JUNCTIONS.md), with
\[
              J=\sum_{i,j}\min(x_i,y_{j-1})\min(y_i,x_j).
\]
In the \(2b\) alignments of opposite readings, pairs in opposite
columns have total weight \(2by\), since each Y of either copy
meets each opposite X once. Within each linear tile intersection,
retain all of those Y's and add the extra partners from S33. The
original opposite columns all have one orientation, so the
partners for that orientation can be matched in order with
the additional ones. With no opposite column either orientation
is possible. The extras total \(J\) in number and pay at least
one each. Each alignment splits into two nested matchings as
in [S33](JUNCTIONS.md#from-two-readings-to-one-circle). Consequently
\[
                          4bW\ge 2by+J .
\]
If any Y has weight greater than one, this inequality is strict.
Align the change into its Y run with the change into the reversed
copy of that very run. This tile intersection contains a nonempty
XX prefix and the entire Y run in a YY suffix, with no opposite
column. At least one extra partner is available and the partners
can be chosen to include the heavy one, as in [S49](JUNCTION_WEIGHT.md).

For completeness \(J\ge2b+r(r-2)\). On positive integers
\(uv\ge u+v-1\), so \(J\ge 2\sum_{i,j}\min(x_i,y_j)-r^2\).
Subtract one from all lengths. Both remaining totals are \(b-r\),
so the sum of pairwise minima of the remaining lengths is at
least \(b-r\), by summing over one index first. This proves the
estimate. Hence \(J\ge2b\), strict when \(r\ge3\). If all weights
are one use the strict [S63 cardinality bound](SHARPEN.md),
applicable since \(b=y\ge2\). This proves (2) in all cases.

## Drawing the group matching

Apply (2) to the group tokens with Y weights equal to group sizes.
Expand each matched pair to the corresponding reversed lists of
equal length. Distinct groups are disjoint. The expanded lists
are still nested. Inside one matched pair of groups every step
has both gaps short or both long. Between pairs of groups in
one orientation both gaps are long. A change of orientation
has odd gaps at least three.

Here one can see the geometry directly. Use \(W\) horizontal
rungs with the usual U caps. Alternate a slide and a link
within a sequence of even advances, starting from clear rays.
A link after a slide resets both rays since either both lengths
are two or both are at least four. To account for switches as
well, take a bonus at the first, third and subsequent odd-numbered
transitions of the **whole** list. On an even advance use a slide,
on a switch the one-row square from [S14](CHAIN.md), earning at
least one additional contact. At every other transition use
a link or the height-three switch, restoring both rays. The
[strip paths](STRIP.md) prove disjointness and draw all skipped
residues. The total is at least \(\lfloor3W/2\rfloor\).
By (2), \(W\ge\lfloor(y+1)/2\rfloor+1\). For \(y=4k+r\)
the resulting floor is at least \(3k+1,3k+3,3k+3,3k+4\)
respectively, sufficient for (1).

## Combining these advances with the general weighted drawing

The following stronger result lets the optimizer use parallel
short gaps in the middle of an otherwise arbitrary S71 plan.
In particular it can reproduce the preceding construction.

Use S71's two letters at the start of a block, L for a new
singleton or S for a new pair. Within the block the usual L and S
have Y advance at least four to their first site. T continues
a cluster with a pair starting two steps past the preceding Y.
A pair's own gap is always two. Add a letter **Z** for a single
Y at distance two from the last Y, allowed only with an X
advance of two on that same step. Z can follow any letter
within the block, including Z.

Assign three half-units per L or Z, four per S or T. To calculate
deductions keep a flag initially off.

* On Z do nothing to the flag and take no deduction.
* On any other letter deduct one if the flag is on and the X
  advance has even length without a hook. A switch or opening
  never incurs a deduction. Set the flag to indicate a two-step
  X advance on this letter.

Thus after ignoring Z's **only in the sequence of advance labels**,
apply the S71 test to the remaining labels. Use actual gaps in
the physical drawing. An earlier unmatched short advance is not
forgotten when a parallel step occurs.

**General drawing theorem.** With \(K\) the maximum adjusted
weight under this rule the algorithm realizes at least
\(\lfloor K/2\rfloor\) contacts on any word. The S71 unpadded
endpoint bonus is unchanged. In the group construction every
letter is L or Z and the flag is always off. That gives \(3W\)
half-units with no deductions.

Use the [S71 induction](DISCOUNT.md#drawing-proof). Feed Z
as one Y site with gap two and weight three, and take all
ordinary moves as in S71. The saved two-center switch **cannot**
end on Z, since it requires Y advance at least four. Only L and
S are allowed to end that move. The new flag replaces the test
on the preceding X label for pricing. No physical path changes.
The two verifiers exhaust all reachable tables, testing for an
empty X suffix and balance at least minus one on every edge.

| Implementation | States | Transitions |
|---|---:|---:|
| [Python](check_parallel.py) | 374,165 | 4,489,970 |
| [C++](audit_parallel.cpp) | 589,016 | 7,068,182 |

Use [discount.search](discount.py) with the parallel option
enabled, as it is in the combined solver. In the signed state
of [S71](DISCOUNT.md#maximizing-the-adjusted-weight), take the
low bits 2 or 3 to refer to the outstanding flag. When the
orientation is unchanged, magnitude 5 or 6 means **both** next
indices are two steps from their previous sites. Permit the
single there, paying three with the state unchanged. All other
moves and skips keep their transitions. In particular a skipped
X-side residue precludes Z and the delayed hook check is still
measured from the last X, even when that X belonged to Z.
Backtracking only needs to know whether to take one or two Y's.
The optimizer within each block considers all witnesses of the
induction, including the grouping selected by the interval
search. The number of states per interval remains 15. The time
and space bounds are quadratic.

## Checks

Run [audit_parallel.py](audit_parallel.py). Literal enumeration
of 249,110 subsets and 114,968 oriented plans agrees on 6,492
maxima. It checks 10,375 physical claims. The new rule improves
the adjusted weight in 591 searches and the guaranteed contact
floor in 579. These are comparisons of certificates.

A separate cut recursion checks (2) on 23,982 rotation classes
through 11 tokens with partner weights one through three and
total weight at least two. All 72 longer compatible group examples
satisfy the bound, with improved weights on 71. See
[STATUS](STATUS.md) for reproduction commands. External review
and formal verification are pending.

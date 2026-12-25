# Free ends in the two-partner construction

For an ordinary finite square-lattice HP word let X and Y be
the H's of the two index parities. Distances in the assumptions
are differences of indices in the original linear word.

**Theorem.** [solve.best](solve.py) achieves at least three eighths
of optimum with both ends free under either set of conditions.

* All X pairs are at distance at least four, every X-Y distance
  is at least three, and the Y's can be partitioned into pairs
  at distance two.
* All X pairs are at distance at least four, every X-Y distance
  is at least five, and each Y has at least one Y at distance two.

The second condition on Y's allows runs of three, five or more
at spacing two without requiring a partition into pairs. Both
results allow arbitrary parity orders and counts. For example
they cover arbitrarily many changes between short and very long
runs. The parity used as X can be chosen either way.

We also prove the same approximation guarantee if all X pairs
are at distance at least six and X-Y distances are at least five,
apart from a residual case specified at the end.

## Which endpoint counts matter

Use [the parentheses proof](BALANCE.md) with two tokens per X
and one per Y. The full maximum \(F\) of nested opposite pairs on
this circle is attainable in contacts in all three regimes above.
Let \(m\) be the smaller H count by parity. The small-count theorem
and the rounding argument there leave only the following cases,
with \(m\ge17\).

1. \(m=2\bmod 4\), both endpoints Y, with one or two more X's
   than Y's.
2. \(m=1\bmod 4\), equal counts, both endpoints H of opposite
   parities.

We have \(F>3m/4\) in each. In case 1 a bound on the actual
optimum by \(2m+1\) suffices. In case 2 it suffices to lower the
upper bound to \(2m\).

## The endpoint obstruction

Suppose there is no HH, no pair of X's two indices apart and a
chain endpoint of color Y. Call the fold saturated if every H uses
every grid direction for a backbone edge or a scored contact.
In a saturated fold every X has all four neighbors occupied, and
every neighboring P is bonded to it along the chain. Hence two X's
cannot share a neighboring P, since that would give a two-step
X spacing.

Normalize the endpoint Y to \((0,0)\) and its next P to
\((-1,0)\). Its three contacts must be X's at \((0,1),(1,0),(0,-1)\).
Each of \((1,1),(1,-1)\) is the other common neighbor of two
of these X's. It must be occupied and cannot be P. Thus \((1,0)\)
has three H contacts and is the **other chain endpoint**. This
forces an all-H two-by-three rectangle with the two endpoints
in its middle row.

Furthermore the endpoint Y cannot have a Y at backbone distance
two. Such a Y would be the next residue after the P at \((-1,0)\).
The positions \((-1,1),(-1,-1)\) would each give a third contact
to an internal X in the rectangle. The remaining position
\((-2,0)\) would require at least one X neighbor at \((-2,1)\)
or \((-2,-1)\), since this new Y is internal. Say the sign
is positive. The site \((-1,1)\) must now be H as a common
neighbor of two X's. It is adjacent to the P at \((-1,0)\)
which already has both chain bonds. This contradicts saturation
at that H. The negative sign gives the reflected argument.

If there is one extra X in case 1, the two degree sums are
both \(2m+2\). Equality of the score to that number would force
saturation, impossible with two Y endpoints. Hence
\(\mathrm{OPT}\le2m+1\), as required.

In case 2 the degree sums are both \(2m+1\). The first regime
of the theorem excludes this case by evenness of the Y count.
In the second regime the endpoint Y has another Y at distance two,
so saturation is impossible. This gives \(\mathrm{OPT}\le2m\).

## Two extra X's

Here we prove directly that \(F\ge 3(m+1)/4\). The token counts
are \(A=2m+4,\ B=m\). Write \(r_+,r_-\) for the numbers of
marked runs in the two compressed rows of [BALANCE.md](BALANCE.md).
The earlier bound suffices if \(r_+r_->4\).

In either row consider a run of \(v\) plain slots. These are
consecutive X tokens. If \(v\ge m\), match all Y's to them.
Otherwise follow this run by the next \(t=\lfloor(m-v)/2\rfloor\)
marked slots, including all intervening tokens and stopping just
after the last corresponding Y. The balanced prefix property gives
at least \(t\) further X tokens. Thus an arc has at least \(v+t\)
X's, with \(m-t\) Y's in the complement. Pair them in reverse
order to get at least
\[
                   \min(m,\lfloor(m+v)/2\rfloor).
\]
A single plain run is sufficient since there are \(m+4\) plain
slots. It remains to handle \(r_+=r_-=2\).

Write \(u=(m+4)/2\). A plain run of length at least \(u+1\)
suffices by the arc bound, since for \(m=4k+2\) this gives
at least \(3k+3\). We may therefore suppose both rows have two
plain runs of exactly \(u\) slots each.

For one shift let \(J\) count the doubly plain columns and let
\(E\) count the simultaneous starts of plain runs. The two-copy
construction yields \(A-J+E\) pairs. Over all shifts
\[
               \operatorname{mean}(J-E)
                  =\frac{(m+4)^2-4}{2m+4}=u+1.
\]
We show the mean is not constant across shifts. In each row
choose the start of a plain run giving the shorter forward
distance to the next such start. These two distances are in
\([u+1,A/2]=[u+1,2u-2]\). Align the chosen starts. The first
runs give \(u-1\) toward \(J-E\). The other two starts differ
by at most \(u-3\), so these runs overlap in at least three
columns. If they coincide they contribute \(u-1\ge3\) even after
the deduction. Thus \(J-E\ge u+2\) for this shift.

Some **other** shift consequently has \(J-E\le u\), so
\(F\ge\lceil(A-u)/2\rceil=3k+3\), as claimed. This resolves case 1
in all three regimes without imposing any new endpoint restriction.

## Remaining case and checks

In the additional regime with X spacings at least six and X-Y
spacings at least five, the proof leaves only equal counts
\(m=1\bmod4,\ m\ge17\), both endpoints H of opposite colors,
and an endpoint Y without a Y two indices away. A remaining
instance would have to admit the saturated rectangle above,
have more than seven runs per color, and have
\(r_+r_-\le m\). The unrestricted HP goal allows many further
spacing patterns.

[check_balance_ends.py](check_balance_ends.py) enumerated 512
endpoint neighborhoods up to normalization of the first step.
Only the forced rectangle survived, and all nine attempts to place
the next Y with its two X contacts failed. The two-run arithmetic
passed 4,590,467 distance pairs, with full shift summation on
2,216 of them. A separate check on 500 physical walks included
7,004 prescribed double contacts. No solver change was needed.

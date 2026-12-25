# Which partner survives a mixed overlap

In the [weighted circle problem](PRICED.md), write \(A\) for the
number of X tokens and \(B=s+\ell\) for the number of partner tokens,
\(s\) of type S and \(\ell\) of type L. Assume \(A>B>0\).
A pair X–S earns two contacts in the matching objective, a pair
X–L earns \(3/2\). Let \(W\) be the maximum value of a nested
matching and \(F\) its maximum possible cardinality, optimized
separately. The [two-direction drawing](FLOOR.md) earns at least
\(\lfloor W\rfloor\) actual contacts when the geometric hypotheses
there hold.

Use the two compressed rows \(U,V\) of [S47](RECOVER.md) and its
recovery count \(E\). Each row has \(A\) slots. The \(A-B\) plain
slots contain one X each, and every other slot ends with a partner.
Each marked run, a maximal consecutive list of nonplain slots, has
the same number of X's as partners. Every prefix of such a run has
at least as many X's as partners.

In each row give every partner its **rank** starting at one in its
own marked run. Let \(M\) count pairs of slots, one per row, such
that one holds S, one L, and the rank of S is strictly larger.
Count both assignments of S and L to the two rows.

**Theorem.** We have
\[
 \begin{split}
   4AW &\ge 2A(4B-\ell)-4B^2+\ell^2+3E+M,                         \tag{1}\\
   2W  &\ge \max(3f,4f-\ell),\qquad
   f=\left\lceil\frac{2AB-B^2+E}{2A}\right\rceil.                  \tag{2}
 \end{split}
\]
The mixed term \(M\) is computable in linear time from two
histograms of ranks. In a pass over the S positions of each row
add the number of L positions of smaller rank in the other row.

## The rank comparison

Fix a relative shift of the rows. In an ordinary overlap of marked
runs, one row begins its marked run at the start of the overlap.
That row has the smaller rank throughout if the starts differ.
It supplies X's to the partners of the other row. Thus in each
mixed column counted by \(M\) we keep the S. Equal starts yield
no claim under this rule.

We must check this remains true at the [extra pairs of S47](RECOVER.md#recovering-one-pair-per-event).
Suppose a chosen run in \(U\) occupies columns 1 through \(t\),
and the initial marked stretch of \(V\) from column 1 ends at
column \(h\le t\). The S47 construction keeps the partners of
\(V\) through \(h\), as just required. In column \(h\) it keeps
both partners. In columns \(h+1,\ldots,t\) it keeps every partner
of \(U\). At any remaining doubly marked column of this interval
the run in \(V\) started strictly later, since column \(h+1\)
of \(V\) was plain. Thus the larger-rank partner is kept here too.
Exchanging the rows gives the other case.

In half-contact units start from the value \(2(4B-\ell)\) of all
partners on both copies. Deduct four per doubly marked column,
rebating one at a doubly L column. In a mixed column with the
larger rank on S the discarded partner costs at most three, giving
one further unit back. At each recovery both partners survive in
one column. Even after the earlier rebates the deduction there is
at least three, so the recovery still pays its three units. All
other deductions remain valid.

Across the \(A\) shifts every pair of slots of the two rows occurs
once. Thus the total lower bound in half-units is exactly the
right side of (1). Take the best shift and apply the
[two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle).
One of the two nested matchings keeps at least half the value,
proving (1). For (2), S47 gives \(F\ge f\). Any \(F\)-pair
matching has value at least \(3F/2\) and at least \(2F-\ell/2\).

A useful interpretation of \(M\) is obtained by writing \(d_U(i)\)
and \(d_V(i)\) for the ranks of a partner in the two readings.
We always have
\[
       M\ge\sum_{i\text{ of type S}}(d_U(i)+d_V(i)-2)-s^2 .
\]
Indeed for an S of rank \(d\), the opposite row has at least
\(d-1\) partners of smaller rank, either in one sufficiently long
run or in the full list. Subtract all the strictly ordered S–S
comparisons, at most \(s^2\) across both assignments.

## Application to the last balanced residue

Suppose an ordinary square HP word has no HH, X sites spaced at
least four apart, and \(m\) H sites of each parity. Form S by
pairing successive Y sites two steps apart greedily from the
start of each cluster, with leftovers L. Then \(A=m,\ B=m-s\).
At \(s=0\) use [S2](SPARSE.md). Otherwise (1) becomes
\[
                           4W\ge3m+(3E+M)/m.                       \tag{3}
\]
By [S41](CLOSING.md) and [S48](EITHER.md) only \(m=4k+3\)
and at least one X endpoint still need attention. We have
\(\mathrm{OPT}\le2m\), so \(3k+3\) contacts suffice.
Either of the following conditions gives the full three eighths.
\[
             s^2-E < m,\qquad\text{or}\qquad 3E+M>m.               \tag{4}
\]
For the first test, (2) gives \(F\ge\lceil(m-(s^2-E)/m)/2\rceil\).
This is at least \((m+1)/2\), giving \(W\ge3k+3\). In particular
**\(s\le\sqrt m\) suffices** since \(E>0\). For the second,
(3) gives \(W>3k+5/2\), enough by half-integrality.

The [change-count theorem](CHANGES.md) gives a structural lower
bound for \(3E+M\) and extends the application to words with HH
and close pairs of both colors.

## Verification

Run `python3 check_ranks.py`. The audit walks backwards to the first
plain slot before each mixed column and checks that the specified
partner is actually used. It tests (1) at each shift and compares
with the maximum computed by a separate interval recursion. Across
30,486 circles and 201,972 shifts it confirmed 134,012 units of
mixed savings. Relative to the weighted inequality alone in S47,
3,957 circles gained at least one whole contact in the rounded
bound. A further 450 physical walks were checked by index pairs.
The code for the bounds is [ranks.py](ranks.py). As in S47 the
solver uses the interval optimizer directly.

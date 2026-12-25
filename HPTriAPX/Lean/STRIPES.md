# Reading an ordinary row in either direction

The [wall and supply construction](COORDINATES.md) puts the two turn lists on a common clock. This note explains the remaining word calculations for a stripe in Sections 8 and 9. The input is the near-to-far schedule. A matched pair of H letters can use any position within each of the two markers.

## Orientation and leads

Row $i$ connects turns $i-1$ and $i$, for $1\le i\le q$. The row is read left to right in backbone order exactly for odd $i$. Use the first copy at each turn. This includes the first copy of turn $q$, where the last ordinary row enters the repeated left group.

Let $z$ be the absolute index at near-to-far time zero. Read an index $a$ at signed time $a-z$ on an odd row and $z-a$ on an even row. Signed time increases left to right. In particular a disk interval $[t,t+d]$ in near-to-far time has signed interval $[-t-d,-t]$ on odd rows and $[t,t+d]$ on even rows.

For a triple of width $w$ with first H at near-to-far time $p$, the adjacent outer foot is at $p+2w+9$ and the inner foot at $p-11$. Use the outer foot at the departing turn and the inner foot at the arriving turn. Every marker H lies in $[p+3,p+2w-5]$. [RowEnds](TriAPX/RowEnds.lean) and [RowLeads](TriAPX/RowLeads.lean) therefore give the following for signed foot times $L,R$ and the left and right contact times $a,b$.
$$
 0<L-a\le T,\qquad 0<b-R\le T.
$$
Each foot abscissa is also within $T$ of its turn's nominal socket.

## Subtracting test durations

Label the tests in increasing backbone order. A disk of length $d_j$ replaces a horizontal segment of length $2e_*$, adding $v_j=d_j-2e_*$. The schedule in [RowInsert](TriAPX/RowInsert.lean) requires the intervals to be ordered, separated and contained between the feet. It specifies
$$
 R-L=\mathrm{rowLength}+\sum_j v_j .
$$
For entry to a test $i$ at zero-phase cell $k$ use
$$
 \mathrm{entry}_i-L=\mathrm{cellTime}(k)-e_*+\sum_{j\text{ prior to }i} v_j .
$$
The prior indices are $j<i$ for odd rows and $j>i$ for even rows. [RowNominal](TriAPX/RowNominal.lean) proves this equivalence directly for the decoder's filter on complete intervals between the left contact and the test entry. Positive interval width excludes the test being entered. [RowBalance](TriAPX/RowBalance.lean) then cancels precisely these extras. For the complete row all extras cancel. The resulting identities also apply when the list of tests is empty.

[MakeStripe](TriAPX/MakeStripe.lean) invokes the phase-independent row length bound with both contact leads, builds Stripe and proves Stripe.Short at budget zero. [StripeDue](TriAPX/StripeDue.lean) obtains the timing tolerance at a test using the same cancellation. The common frame translation drops out of every difference.

## Cell indices and checks

For column $c$ indexed from zero use $k=10000(c+1)+\delta$. In hundredths of a large radius the offsets are

* $200a-25$ or $200a+25$ for literal $a\in\{0,1,2\}$ according to its sign,
* $200a+\min(196,\max(104,62+8j))$ for advancing test $j=0,\ldots,22$ in group $a\in\{0,1\}$,
* $-1$ for the corresponding short check.

[TestCells](TriAPX/TestCells.lean) proves that each cell remains in range after the shift $-100p$ for every phase $0\le p\le4$. Distinct ordered columns stay at least 9000 cells apart. In the decoder's time units the offset is exactly $1000\delta M$. [TestDue](TriAPX/TestDue.lean) specializes the timing theorem to all three kinds of tests, and constructs ShortCheck from a shared supply column and a scheduled zero-budget row.

The schedule equations remain to be generated from the ordered formula and verified for the actual drawing. The proofs here derive the decoder conditions from those equations without any input from a fold.

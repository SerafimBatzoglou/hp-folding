# Polynomial access to the two mixed schedules

[ScheduleTime](CubicHP/ScheduleTime.lean) proves `mixed_timing` without
hypotheses. The calculations below work on the same tape model as
the [exact fallback](EXACT.md). They apply to an arbitrary input word.
No validity condition on the size of the minority class is needed.

## A single rank after the loans

Fix a prefix of a balanced reading and a zero-based output rank r.
At a surviving boundary j, let u be the policy state at its predecessor,
and let b be the loan request of the new piece. The previous list has
length \(\lfloor u/2\rfloor\) by the marker-count proof. Its width list
has the same length by the [frame invariant](TIMES.md). Both operations
therefore retain the same initial segment of length
\[
                     s(j)=\lfloor u/2\rfloor-b.
\]
For either list, a query at rank \(r<s(j)\) keeps its old value.
Every rank \(r\ge s(j)\) reads the new fragment at \(r-s(j)\).
This includes ranks beyond its end, whose answers are the quiet
tag with no credit and width zero. In particular the previous last
marker is overwritten when the piece takes a loan.

[LastWriter](CubicHP/LastWriter.lean) stores a single number, initially
zero. Visit the nonzero surviving boundaries in increasing order and
replace the number by j exactly when \(s(j)\le r\). If the result is
zero, return the defaults. Otherwise read the indicated fragment.
Induction on the prefix proves that the resulting pair is exactly the
pair in the two reconstructed lists. The induction uses the predecessor
of the final piece. Its surviving boundaries are exactly the earlier
survivors of the longer prefix. This avoids assuming that marker
counts are monotone as arbitrary reading prefixes grow.

## The machine

[WriterTime](CubicHP/WriterTime.lean) uses the existing policy state
query to calculate u and the existing predecessor search to compute b.
This nested query does not depend on the writer register. The register
is bounded by the number of positions visited. The proved bounded fold
therefore applies, including on inputs where the query rank is large.

The small-piece lookup has a finite key, including its phase. For a
finite family of lists, cap the input index at the maximum list length.
At and beyond this cap every answer is the default. The dynamic index
and the key now form a fixed finite table. For a long piece with c
markers, the first \(c-1\) have width one and no credit. At index
\(c-1\) use the actual remaining width and the unbounded double height.
Larger indices get the defaults.

[RawTime](CubicHP/RawTime.lean) codes quiet tags as 0 or 1, singles
as \(5r+2\) for credit r, and doubles as \(5h+3\) or \(5h+4\) for
height h and the two reserve choices. Quotient, residue and comparisons
recover all the tests, credits and witness counts needed below.
Summing the default-extended widths over ranks below i gives the
sum of the first i list elements even when i exceeds the list size.
This computes the primary ordinal.

## Clipping, shifts and times

[ClipTime](CubicHP/ClipTime.lean) sums four witness counts to test
lightness. A prefix count of light blocks determines which ones to
skip. Among the rest, select the first unprotected block at or beyond
the midpoint by its surviving rank. A further selection over retained
blocks gives the original block of every output rank. The remainder
modulo four picks its marker. The silence tests use this same map at
successive blocks and test the boundaries of the two tracks. Out-of-range
reads return the quiet default.

[ShiftTime](CubicHP/ShiftTime.lean) tests moves against both original
clipped lists. For a proposed deletion, search all opposite ranks below
the marker count for a hit, using their original move decisions.
This implements simultaneous deletion without feedback.

The count is eight times the number of groups. Query the original
rank, sum its preceding widths and add the protected-turn adjustment.
Rank selection among primary H's yields the retained position and
hence the absolute time. The dummy instead uses the last retained
time, reduced by one when it has the wrong parity. These tests and
the two original reading queries give both arm clocks. The proof
also calculates the reduced double height and the actual requested
payment. All sums, scans and searches have polynomial bounds in the
input and unary query parameters. Their nesting depth is fixed.

Combining this with the earlier assembly theorem gives
`geometry_suffices`. The two remaining hypotheses cover the canonical
branch drawings and the circular candidate, including their time
bounds. [FAMILIES](FAMILIES.md) further separates the branch
drawings and checks the choice among the single alternatives.

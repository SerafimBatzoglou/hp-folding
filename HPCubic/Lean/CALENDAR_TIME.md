# Polynomial access to the edited marker calendar

[CalendarDone](CubicHP/CalendarDone.lean) discharges the
[calendar hypothesis](CubicHP/TrackProgram.lean) from the original
HP word, for every fixed pair of tables and directions. It also
provides the original rank, optimizer owner, dummy flag and bonus
at an arbitrary marker of the chosen canonical track. The
[remaining hypothesis](CubicHP/TrackProgram.lean) concerns the
positive-charge block drawings and their running time.

## Sums over the optimizer moves

Fix one row. Let the optimizer records be \(d_0,\ldots,d_{m-1}\)
with widths \(w_i\), tags and fees. The [row machine](ROW_OPT.md)
returns the length and each field at a requested index. For an
arbitrary function f on slots we want to compute the sum of f
on the edited row. Suppose f can be computed in polynomial time
given the input, the query parameters and a slot's four fields.

Set \(P_j=\sum_{i<j} w_i\). The action of move j can be recovered
by dropping the first \(P_j\) original intervals and reading the
record \(d_j\). In particular its last short or long flag is tested
at local index \(w_j-1\). For each \(0\le r<w_j\) outside the
deletion set, evaluate f on the slot of rank \(P_j+r\) with
owner j, dummy flag zero and the prescribed credit. This credit
is the sum of the primary indicator times its bonus and the
direct indicator at \(w_j-1\). When the recipe calls for a dummy
and the last interval is long, also evaluate f on the slot of rank
\(P_j+w_j-1\) with owner j, dummy flag one and credit zero.
Finally add the real endpoint of rank \(P_m\), owner m and zero
credit. This last term is present even when the optimizer list
is empty.

[SlotSums](CubicHP/SlotSums.lean) proves this formula by induction
on the records, shifting both rank and owner for the tail.
[SlotTime](CubicHP/SlotTime.lean) gives the finite lookups. Replacing
the tag by its minimum with 162 leaves the recipe unchanged,
since all larger entries give the idle rule. Replacing the queried
offset by its minimum with five in the deletion test is exact
because every deleted offset is less than five. These bounds
apply to table queries only. The actual widths, ranks and times
can grow without bound. [SlotFold](CubicHP/SlotFold.lean) proves
the sum is a polynomial-time numerical output by composition of
the verified bounded sum operators. Taking f constantly one gives
the row length.

## Reading the chronological order

A sum over both edited lists is a sum over the merged calendar,
since the chronological merge is a permutation. Supply the parity
as an additional field. Each timestamp is computed by finding
the original center at the requested rank in the retained list,
using the direction to read the rank from the proper end, advancing
two steps for a dummy in reading order and undoing the orientation.

For an event e of parity p use the key
\(K(e)=2\,\mathrm{time}(e)+p\). For positive minority count the
verified strict ordering of event times makes the keys strictly
increasing. When the minority count is zero, both interval rows
are empty and each list supplies just its terminal slot. The
merge takes the even list first on a tie, so the same key rule
works. This covers the total machine even where the candidate
will be discarded.

Given an event e, compute
\[
 R(e)=\sum_q [K(q)<K(e)] .
\]
For an event at chronological position j this is j, since exactly
the earlier indices satisfy the strict comparison. Consequently,
for any in-range j the desired value is
\[
 f(e_j)=\sum_e [R(e)=j] f(e).
\]
For out-of-range queries use the value on the default event
specified in the original definition. [CalendarRank](CubicHP/CalendarRank.lean)
proves the identities, and [CalendarFold](CubicHP/CalendarFold.lean)
implements both sums by the row calculation above. The number
of nested sums is fixed. Repeated computation of intermediate
quantities is allowed by the polynomial bound. This argument
establishes the required bit-machine cost and makes no claim
about an efficient practical implementation of sorting.

## Replay

Run `python3 -B check_calendar.py` from the Lean directory after building.
[CheckCalendar](CheckCalendar.lean) runs the row optimizer, compares
the actual generated slots to the independent prefix-width batches,
merges both signed rows on supplied center times and computes
rank by counting earlier keys. [Python](check_calendar.py) reads
traceback records and recipe fields, reconstructs the edits and
uses direct sorting to check all fields and rank. The replay uses
synthetic row pairs and gap lengths, allowing unrelated rows to
interleave. The Lean proof above covers the actual common HP
word and the empty-branch tie.

All 1,364 calendars agreed on 11,296 events. The cases include
eight rows with no intervals, 176 dummy events and 3,864 events
with positive credit. The two synthetic parity lists have
distinct times.

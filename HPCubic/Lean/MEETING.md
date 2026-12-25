# Prefix partition, meeting and ledger

This continues [the two readings](READINGS.md) through Sections 2–3
of [MIXED](../MIXED.md) and the meeting calculation in Section 5 of
[SHIFT_DOUBLE](../SHIFT_DOUBLE.md). The main application is
[constructions_suffice](CubicHP/Assembly.lean). It still requires
the optimizer, physical bounds and circular comparison specified by
`Constructions`.

## 1. A prefix formula for the stack

On either reading write P(j) for the primary count among the first j
letters and \(W(j)=8P(j)-3j\). A primary adds five and a secondary
subtracts three. Every prefix has nonnegative weight since \(2P(j)\ge j\).

For a positive endpoint n choose the last \(i<n\) with \(W(i)\le W(n)\).
Zero is eligible. The interval \([i,n)\) is the unique shortest
nonempty suffix of nonnegative weight. Every internal cut j has
\(W(j)>W(n)\), so every nonempty proper suffix has negative weight
and every proper nonempty prefix has weight larger than that of the
whole piece. It begins with a primary. If it ends with one, it is a
singleton. Otherwise the first step and the strict internal inequality
give \(0\le5b-3a<5\) for b primary sites and a secondaries. A proper
nonempty tail of length z has more than \(5z/8\) secondaries.
[Suffix](CubicHP/Suffix.lean) also verifies polynomial access to i.

A positive boundary r survives to n if \(r\le n\) and
\(W(r)\le W(j)\) for all \(r<j\le n\). Of the boundaries before n,
none strictly after i survives, by the strict internal inequality.
A boundary at or before i survives to n exactly when it survives to
i, by \(W(i)\le W(j)\) on the remainder. Thus visiting all surviving
boundaries in increasing order gives exactly the successive pieces
found by working backward. [Scan](CubicHP/Scan.lean) proves this for
any initial state and update function, including list concatenation.

## 2. A bound of 113

The state encodes twice the number of emitted markers plus a bit
indicating that the preceding piece paid zero. Initially the bit is
zero. A borrowed marker is already included in the old count. On a
piece with b original sites the net increase lies between 1 and
\(\min(b,227)\). The scan enforces these limits, and
[markers_eq](CubicHP/PieceLedger.lean) proves that for a valid
decision the guards leave the number unchanged. Showing validity of
the actual decisions remains part of the local proof.

Write S(n) for the resulting count. If a boundary r survives to
\(n>r\), at least one entire piece follows r, so \(S(n)\ge S(r)+1\).
Appending a primary increases S by one. When appending a secondary
the new piece starts at some i strictly before the old end. Boundary
i survives to that old end as well. The new count is at most
\(S(i)+227\), the old one at least \(S(i)+1\). Thus the increase is
at most 226. There is no assumption on the size of decreases.
Also, each piece loses at most \(b-1\le3a/5\) markers. Summing and
using the prefix inequality gives \(5S(n)\ge2P(n)\).
See [Markers](CubicHP/Markers.lean).

For a forward prefix of length i and a backward prefix of length
\(2k-i\), subtract the backward marker count from the forward count.
Moving the cut one step adds the two *forward increments in their
respective scans* to this difference. The same H is primary on
exactly one side. Thus an upward jump is at most \(1+226=227\).
The difference starts nonpositive and ends nonnegative. At its
first nonnegative value, take the closer of that cut and its
predecessor, preferring the later cut on ties. Their absolute
discrepancies sum to at most 227, so the smaller integer is at
most **113**. A crossing at zero gives equality of counts there.
[Meeting](CubicHP/Meeting.lean) proves the result. The original
114 budget remains sufficient.

## 3. Capacity, time and score

Write t for the smaller count. The sum of counts is at least
\(2k/5\), and the larger is at most \(t+114\). For \(k\ge11000\)
this gives \(t\ge2086\). Put \(\ell=\lfloor t/8\rfloor-1\).
On each arm the secondary count is at most \(5(t+114)/2\),
strictly below both \(22\ell\) and \(12(2\ell+1)\). Thus disjoint
sets of 22 and 12 witnesses would respectively bound protected and
priority block counts. At least \(2\ell+1\) complete blocks are
available per side. The deficit from retaining \(16\ell\) markers
is at most 144. Even adding one dummy to each side leaves at most
36 complete blocks to remove in total. [ClipBudget](CubicHP/ClipBudget.lean)
checks the numerical loss of 2424 given the charge counts. Physical
disjointness and the charges themselves still need proofs.

[ScanTime](CubicHP/ScanTime.lean) compiles the scan given a polynomial
program for an individual decision. It can recompute the surviving
boundaries on each query. The encoded state after j iterations is at
most \(455j\), so unary storage is polynomial. Bounded search gives
the first crossing and hence the chosen cut. The method trades
recomputation for a direct proof on the bit machine.

[PieceLedger](CubicHP/PieceLedger.lean) derives the list of secondaries,
prices and payments from these same endpoints. Its secondary count
comes from the original piece, independent of the decision. The
initial credit is one third and later credit is one third exactly
when the preceding piece paid positively. Thus checking the local
price inequality on individual decisions implies the full chain of
[Ledger](CubicHP/Ledger.lean). At the chosen cut the two secondary
totals add to \(k-d\), by the reading theorem. The same decisions
supply the price for the circular comparison.

## Regression

Run `python3 -B check_meeting.py` from this directory. The test
recomputes the preceding boundary by direct prefix comparisons and
compares every prefix count with the original stack. It checks
timestamps, both orientations, the nearer cut, and each full side's
reconstructed marker count and payment. It shares the local Python
optimizer and cannot certify its decisions. Lean does not import
the script.

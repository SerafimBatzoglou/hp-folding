# Three fifths from 103 H letters onward

**T4.** For every finite word with h ≥ 1 hydrophobic letters,
[deep.column](deep.py) has score S satisfying
\[
   80 S\ge 99N-24(R+L)-151,\qquad N=h-1.
\]
Here R counts runs of zero gaps and L counts long gaps as in
[the strip construction](STRIP.md). In particular this gives
\(5S\ge3\,\mathrm{OPT}\) for h ≥ 103 with no additive loss.
It allows arbitrary P tails. Words without H are immediate.

## Three additional moves

Use the same states, disjoint rays and station line as T3.
Retain all previous moves. Between stations (0,0) and (1,0)
add the following lower interiors. A and B denote tips
\((-1,-1),(0,-1)\) and D is \((-1,-2)\). Each list is
followed by the return path in the last long gap of length n.

| Flags | Interior before return | Return column t | Reserved indices | Extra payment |
| --- | --- | --- | --- | --- |
| 0L | A | −1 | −1, 0 | 1 |
| 0SL | A, D, B | 0 | −1, 0, 1 | 3 |
| 000L | A, B, D | 0 | −1, 0, 1 | 4 |

D is P in the second row and H in the third. The return consists
of P sites on column t at depths 2 through \(1+\lfloor n/2\rfloor\)
and then on column \(t+1\) at depths \(\lceil n/2\rceil\) down
to 1. The two lengths give a positive diagonal or a horizontal
step at the turn, with the listed start and end each adjacent
to the required H. These paths have no repeated sites. A is
the first reserved tip and the last reserved tip is P.

Relative to one H edge per original gap the new station edge
already pays for one gap. A gives two station links. B when
present gives two station links and one link to A. In the last
row D also links to A and B. Deducting one per extra H gives
the payments shown. Apply the ordinary preceding-tip bonus
and terminal deduction. The upper versions use the half turn
and walk reversal and apply to **reversed flags**. In particular
the side records must now be ordered. The algorithm and the
certificate both keep this order.

## Finite invariant

Use the T3 proof with a charge of \(8c+3\) per flag of old
cost c, and 80 units per extra edge including the terminal
correction. The generator clips at 96 above and drops values
below −320. The full verification uses neither truncation.
The [replay](deep_check.py) proves
\[
      80T\ge 8(2N+10Z-3R-3L)+3N-151.
\]
Indeed the minimum row-zero value after the deduction is −151.
The same induction applies, and adding \(80(N-Z)\) proves
the score estimate. The T3 upper bound gives
\[
      16(5S-3\,\mathrm{OPT})\ge3N-319.
\]
For \(N\ge102\) the right side exceeds −16, so integrality
gives the result. Also \(2\,\mathrm{OPT}\le4N+7\) gives
\(S\ge(99/160)\,\mathrm{OPT}-O(1)\).

Run `python3 -B deep_check.py` with assertions enabled. The replay
uses 17,275 vectors and 27 seeds and checks all 51,906 inclusions
directly. Geometry tests cover 600 directed interiors, 960
transitions and 29,774 complete walks including randomized
long words. The T3 regression commands still pass.

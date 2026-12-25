# Recovering partners when marked runs end at different positions

Use a circle of \(A\) X tokens and \(B\) partners, with \(A>B>0\).
A partner S has value 2, an L has value \(3/2\), and \(\ell\) of
the partners are L. Each token can be used once. A nested matching
consists of X-partner pairs whose positions in some cut order are
\(i_1,\ldots,i_f,j_f,\ldots,j_1\) for the pairs \(i_k,j_k\).
Write \(F\) for maximum cardinality and \(W\) for maximum value.
Set \(P=A-B\).

**Theorem.** The integer \(E\) below satisfies
\[
 E\ge \left\lceil\frac{PB}{A}\right\rceil,\qquad
 F\ge B-\frac{B^2-E}{2A},\qquad
 W\ge 2B-\frac{\ell}{2}-\frac{4B^2-\ell^2-3E}{4A}.               \tag{1}
\]
Also \(W\ge2F-\ell/2\), where one can round the bound on \(F\)
up **before** substituting it. The integer \(E\) counts at least
all the simultaneous ends used in the [previous bounds](PRICED.md).

In square HP folding this gives **three eighths for both H endpoints
of opposite parity** if there is no HH, one parity X has no HPH,
and the smaller H count \(m\le168\). The assertion permits arbitrary
length and unequal counts. At any size it holds if the disjoint
two-step pairs on the other parity number at most
\((\sqrt{13}-1)m/6\), about \(0.4343m\), or under the additional
tests below. The only case needing the new argument has equal
counts \(m\equiv1\bmod4\). The first failure of the two new
count-only tests in that case is \(m=169\) with 74 pairs. This is
a limitation of the tests.

## Two rows

Use [parenthesis cancellation](BALANCE.md#compressing-a-reading)
on the clockwise and counterclockwise readings independently. Treat
S and L as closing parentheses and X as opening. In each row there
are \(A\) slots. A plain slot holds one unmatched X. Each marked
slot ends with its one partner, preceded by zero or more X's.
There are \(B\) marked and \(P\) plain slots. A marked run is a
maximal consecutive stretch of marked slots. Each prefix of \(h\)
slots in a marked run contains at least \(h\) X's, and a whole
run of length \(t\) contains exactly \(t\) X's. This follows
because the unmatched X's separate balanced parenthesis strings.

Align the two rows at a relative cyclic shift. In this section
we pair tokens between the two copies in cyclic order. Call a
marked run of length \(t\) in either row eligible if

* at its first column the other row is marked, and
* at the column **just after** its last column the other row is plain.

Count one event per distinct column just after an eligible run.
Thus a coincident end counts once. In fact at a coincident end
the shorter run is always eligible. Define \(E\) to be the sum of
event counts over all \(A\) shifts.

## Recovering one pair per event

Take one witnessing run for each event. These runs have disjoint
column intervals. Indeed, if two intersect, they lie on different
rows. Unwrap the rows from a doubly plain column. The one ending
first would have the other row marked immediately after it, unless
they end together, when only one was chosen. The doubly plain
columns reserved by these runs are also distinct and outside all
marked runs.

Fix a chosen run in the first row, using columns 1 through \(t\).
In the other row let \(h\) be the length of the initial marked stretch
from column 1, so \(1\le h\le t\). Do the following, exchanging rows
if necessary.

1. Pair \(h\) X's from the first row's prefix of length \(h\)
   with the \(h\) partners of the second row there.
2. Pair the partners in columns **\(h\) through \(t\)** of the
   first row with X's of the second row in columns \(h+1\) through
   **\(t+1\)**. This second interval starts and ends plain, so its
   marked runs are complete and it has exactly \(t-h+1\) X's.

Pair in order in each step. The partner at column \(h\) of the
first row follows all X's used in step 1. The total is \(t+1\)
pairs on \(t\) marked columns and one doubly plain column. Every
other maximal overlap can still use the [usual prefix rule](BALANCE.md#every-shift-has-a-matching)
since no selected interval splits an overlap. Each singly marked
column outside the selected intervals uses its partner against
the other row's X.

Thus for \(D\) doubly marked columns and \(e\) events the number
of pairs is \(2B-D+e\). In value, each doubly marked column loses
at most two, or \(3/2\) if it is doubly L. Indeed one partner per
such column is kept, and each event keeps both at its column \(h\),
recovering at least \(3/2\). Summing over shifts gives \(\sum D=B^2\)
and \(\ell^2\) doubly L columns. Take the best shift for each objective
and apply the [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle),
keeping the orientation with at least half the count or value.
This proves both matching bounds. The final comparison in (1)
uses a maximum-cardinality matching, which uses at most \(\ell\)
light partners.

## A lower bound independent of the run counts

Let \(U,V\) denote the two binary rows, with the longest marked run
in \(V\) at least as long as the longest in \(U\). For each run
of length \(t\) in \(U\), the number of shifts making it eligible is
\[
 g_V(t)=\#\{j: V_j\text{ marked and }V_{j+t}\text{ plain}\}.
\]
These events have distinct end columns for different runs of \(U\).

Choose a cut of \(V\) just before \(t\) consecutive marked slots.
In this linear list partition the slots into chains of equal index
modulo \(t\). Each chain begins marked and has at most
\(\lceil A/t\rceil-1<A/t\) plain sites. Each chain containing a
plain site gives a distinct marked-to-plain step of length \(t\)
at its first plain site. Hence \(g_V(t)>Pt/A\). Summing over
the \(U\) runs gives even \(E>PB/A\).

For an exact formula write \(r_U,r_V\) for the marked run counts.
Start with \(r_Ur_V\) for simultaneous ends. For each run of length
\(t\) in \(U\), add the number of positions \(j\) of \(V\) with
\(V_j\) marked and both \(V_{j+t-1},V_{j+t}\) plain, then also do
this with the two rows exchanged. This counts exactly the remaining
events, each in its unique eligible row. The formula and the
matching construction are implemented in [recover.py](recover.py).

## Application at the free ends

By [the closing theorem](CLOSING.md), only the case
\(x=y=m=4k+1\) with an isolated Y endpoint needs consideration.
We can assume \(m\ge17\) by [the small-count result](UNIVERSAL.md).
Let \(s\) be the number of disjoint pairs made by pairing Y's from
the start of each maximal chain of two-step gaps. Remove the
endpoint Y from the selection, which leaves \(s\) unchanged.
Use the unpadded closing construction with the following counts
\[
 A=m,\qquad B=m-1-s,\qquad P=1+s,\qquad \ell=m-1-2s.
\]
The two-direction proof draws at least \(1+\lfloor W\rfloor\)
contacts including the endpoint edge. The degree bound is \(2m+1\)
so \(3k+2\) contacts suffice.

The weighted inequality (1) gives
\[
 W\ge 3m/4-s/m+3E/(4m).
\]
Since \(W\) is half-integral, \(W>3k+1/2\) suffices. This proves
the first test
\[
                              3E>4s-m .                            \tag{2}
\]
In particular \(3s^2+ms\le m^2\) suffices. Indeed \(E\ge PB/m\)
and \(6s+3<3m\) under that condition for \(m\ge17\), giving (2)
by expansion. Solving the quadratic gives the coefficient stated
above.

Alternatively, put \(\epsilon=(3k+\ell/2)\bmod 2\). The cardinality
bound in (1) gives
\[
   2F-\ell/2\ \ge\ 3k+1/4-\frac{(\ell-1)^2}{4m}+\frac E m.
\]
The left side is integral and if \(\epsilon=1\) it cannot equal
\(3k\). Thus a second sufficient test is
\[
                 (\ell-1)^2 < (1+4\epsilon)m+4E.                  \tag{3}
\]
In particular the evenness of \(2F\) matters even after accounting
for the final floor in the drawing.

For purely numerical tests put \(E=\lceil PB/m\rceil\) on the
right sides of the bounds. For \(m=5,9,\ldots,165\), testing
\(s=0,\ldots,(m-1)/2\) always passes (2) or (3).
The finite calculation is the function `first_gap` in
[check_recover.py](check_recover.py). For larger sizes one may
use the actual \(E\), or the full weighted optimum from
[priced.py](priced.py), already in [solve.best](solve.py).
The interval algorithm takes quadratic time and the proof requires
no change to the solver.

## Verification

Run `python3 check_recover.py`. Independent cyclic order, uniqueness,
weight and cardinality checks cover 30,586 token circles and
208,612 shifts, including all eligible ternary words through length
11. There were 115,586 recoveries, 46,225 of them beyond simultaneous
ends. The weighted values were checked against the interval optimum.
A separate endpoint audit counted contacts from 600 free-ended walks,
including 296 beyond the earlier sufficient threshold for \(s\).
These are tests of the argument and implementation, pending external
review and formal verification.

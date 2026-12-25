# Recovering several partners at one run end

Use the [S47](RECOVER.md) circle with \(A>B>0\), where there are
\(A\) centers X and \(B\) partners of types S and L. An X–S pair
has value 2, an X–L pair value \(3/2\). Write \(\ell\) for the
number of L partners and \(P=A-B\). Let \(F,W\) be the respective
maxima of cardinality and value over nested matchings. The
objectives may use different matchings.

**Theorem.** For the count \(E_*\) defined below and the mixed
comparison count \(M\) of [S50](RANKS.md),
\[
 \begin{split}
                 2AF&\ge 2AB-B^2+E_*,\\
                 4AW&\ge 2A(4B-\ell)-4B^2+\ell^2+3E_*+M.
 \end{split}                                                     \tag{1}
\]
We have \(E_*\ge E\), the S47 count. The improvement can be
quadratic in the length of a single run. The same proof gives
a computable lower bound at each shift before averaging.

## Recoveries at one shift

Form the two oppositely read rows by [parenthesis cancellation](BALANCE.md#compressing-a-reading).
Each row has \(A\) slots, of which \(P\) are plain single X's.
Every other slot ends in one partner. The slots of a marked run
contain equally many X's and partners. In each prefix there are
at least as many X's as partners.

At a given relative shift, take any marked run of the first row
occupying columns \(1,\ldots,t\) in local numbering. Require that
the second row is marked at 1 and plain at \(t+1\). Use the
following three numbers.

* \(h\) is the initial number of successive marked positions
  in the second row starting at 1. Thus \(1\le h\le t\).
* \(j\) is the column of the \(h\)-th X of the first run.
  The prefix property gives \(j\le h\).
* \(p\) is the number of consecutive doubly plain columns
  starting at \(t+1\), at least one.

Give this run the credit
\[
                            k=\min(p,h-j+1).
\]
Do the same with the rows exchanged. For each distinct column
\(t+1\) admitting a run, choose the run of larger credit if there
are two. Sum the credits over these columns and all \(A\)
shifts to define \(E_*\). Counting just one per column gives
\(E\), so \(E_*\ge E\).

Use these pairs on the two copies, in the given orders.

1. Match the first \(h\) X's of the first run with the second
   row's partners in columns \(1,\ldots,h\).
2. Match the first row's partners in columns
   \(h-k+1,\ldots,t\) to the second row's X's in columns
   \(h+1,\ldots,t+k\).

The first partner in step 2 is at or after column \(j\) and hence
comes after the last X used in step 1, even at equality. In the
second row the step 2 interval starts and ends plain. Every
marked run in it is complete, so it supplies exactly \(t-h+k\)
X's. Thus both sides are in order and we obtain \(t+k\) pairs
on \(t\) columns with a mark and \(k\) doubly plain columns.

The chosen marked runs are disjoint by the [S47 argument](RECOVER.md#recovering-one-pair-per-event).
Cut at a doubly plain column if there is any event. For two
intersecting runs with different ends, the one ending first
would have a mark opposite the column after its end. Each chosen
run reserves an initial portion of the following maximal stretch
of doubly plain columns. These stretches have distinct starts
preceded by a mark and are disjoint. Thus we can use all the
chosen runs. Fill the rest with the S47 matching on ordinary
overlaps and singly marked columns.

In the initial overlap the second row's partners are retained
throughout, and in the final \(k\) columns of that overlap we keep
both. In every subsequent overlap inside the chosen run, the
first row's partners are retained. In both situations a partner
of strictly higher rank is always kept. Therefore the S50 credit
for S above L still applies. In a doubly marked column the original
deduction of four half-units is reduced by one for two L's or
for this mixed credit. When both partners survive we recover at
least the remaining three half-units.

With \(D\) doubly marked columns, \(d\) of them doubly L,
\(c\) strict mixed comparisons and total credit \(e\) at this
shift, we have \(2B-D+e\) pairs and at least
\[
                        2(4B-\ell)-4D+d+c+3e
\]
half-units. Take the best shift for each objective and apply
the [two-copy cut](JUNCTIONS.md#from-two-readings-to-one-circle).
The sums of \(D,d,c,e\) are \(B^2,\ell^2,M,E_*\), proving (1).

## A bound from windows

Name the row with the longer maximum marked run V and the other
U, breaking ties arbitrarily. Let \(L_0\) be this maximum in V.
Let \(H(t)\) count the most plain slots in any length-\(t\)
window of V. We have
\[
 E_*\ \ge E\ \ge \sum_{\text{marked runs of U}} H(t)
      \ \ge H(B)\ \ge\min(L_0,P),                                \tag{2}
\]
where \(t\) denotes each run's length.

Indeed each run of U is eligible on as many shifts as there are
marked positions of V followed \(t\) slots later by a plain
position. This number is at least \(H(t)\). To see this, cut V
just before \(t\) marked slots, possible since \(t\le L_0\).
In each residue class of indices modulo \(t\) that contains any
plain slot, the first such slot is preceded \(t\) positions earlier
by a mark. The plain positions in any length-\(t\) window lie
in distinct classes. Even if it wraps through the cut, all
positions after the cut in that window are marked. The events for
different U runs have distinct ends within each shift. This gives
the sum in (2). Partition a richest window of length \(B\) into
pieces of the U run lengths to get the next inequality. The
complement of such a window is a length-\(P\) interval with
\(H(B)\) marks, the most possible. It can include at least
\(\min(L_0,P)\) consecutive marks.

## Application to balanced square HP

Suppose there is no HH, X spacings are at least four and there
are \(m\) H sites of each parity. Form \(s\) disjoint two-step
Y pairs S as in [S40](FLOOR.md), leaving \(\ell=m-2s\)
singletons L. For \(s>0\), we have \(A=m,\ B=m-s,\ P=s\).
Substitute \(E_*\) for \(E\) in [S50's tests](RANKS.md#application-to-the-last-balanced-residue).
In particular **three eighths holds if**
\[
                   s^2-E_*<m\quad\text{or}\quad 3E_*+M>m.         \tag{3}
\]
For clarity, S41 and S48 leave only \(m=4a+3\) with degree
bound at most \(2m\). For the first test (1) gives
\(F>(m-1)/2\) so \(W\ge3(m+1)/4\). For the second, (1)
gives \(4W>3m+1\), hence \(W\ge3a+3\) by half-integrality.
In each case the [two-direction drawing](FLOOR.md) reaches the
target including rounding. By (2) a simple sufficient condition
is **both \(s>m/3\) and \(L_0>m/3\)**.

### An infinite separation of the rank tests

Take any odd \(t\ge35\), put \(m=3t^2\), \(s=2t\),
\(\ell=m-4t\), and read this token circle
\[
       X^{2t-1}S^t X^{t+1}(LX)^{\ell-1}L X^{t+1} S^t.
\]
For a physical example start at the first X and use three steps
between opposite parities and four between consecutive units of
the same parity, with two steps inside each S. One P at the end
leaves just the first endpoint H. Thus \(m\equiv3\bmod4\) with an
X endpoint.

Both compressed rows, up to rotation, have marked runs
\(S^t,L^\ell,S^t\), followed respectively by \(t,1,t-1\)
plain slots. In fact the two S runs each have all \(t\) X's
in their first slot, while the L run has one X per slot. The
reverse reading has the same cyclic token list. The rank count
is \(M=2t(t-1)\), since each S run has ranks 1 through \(t\)
against one L at every rank through \(\ell\) in the other row.

For the old count, the nine simultaneous ends are supplemented
by \(2t-3\) noncoincident events per run in each row. To check
this, index the slots from zero at the first S run. The second
and later plain positions of the plain stretches have indices
\(t+1,\ldots,2t-1\) and \(m-t+2,\ldots,m-1\).
Subtracting \(t\) from any such index lands in an S run.
Subtracting \(\ell\) modulo \(m\) adds \(4t\), landing in
the L run since \(m\ge8t\). Thus the [S47 formula](RECOVER.md#a-lower-bound-independent-of-the-run-counts)
gives \(E=9+6(2t-3)=12t-9\). Here \(s^2-E\ge m\) and
\(3E+M\le m\), so neither old rank test suffices.

Now in the second row use the first S run followed by \(t\)
plain slots. Align its final \(h\) marked slots with the first
\(h\) positions of either S run of the first row, for each
\(1\le h\le t\). This leaves \(h\) plain positions in the
second row immediately after the end of the first row's run.
Its \(h\)-th X is in column one. Thus the first S run in the
first row earns \(h\), the second at least \(\min(h,t-1)\).
They have distinct end columns. Consequently
\[
                      E_*\ge t(t+1)-1>m/3.
\]
This proves the second test in (3) for the whole family. This
comparison concerns the two analytic tests in S50. It makes
no claim that every other sufficient condition fails here.

## Reproduction

The existing solver already optimizes over every nested matching.
The new count is a proof of its guarantee. [multiple.py](multiple.py)
computes the credits by enumerating pairs of runs and every
possible initial overlap length. The number of lengths tried per
choice of the first row is at most \(B\) times the run count in either row.
[recover.py](recover.py) independently constructs the actual pairs
for a shift with the option `multiple=True`.

Run `python3 check_multiple.py`. It checks (2), compares both
credit calculations, verifies cyclic order and uniqueness on both
copies, and checks the weighted inequality against the interval
optimum. On 30,490 circles and 208,040 shifts it found 16,679
extra recoveries. The weighted lower bound rounded up to half-units
increased on 2,598 circles. The audit includes every eligible
ternary list through length 11, contact recounts on 404 physical
walks and 24 arithmetic examples from the displayed family.
The previous recovery and rank audits also passed. These checks
supplement the proof, pending external review and formal verification.

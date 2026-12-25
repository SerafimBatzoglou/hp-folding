# The small-piece optimizer and its finite price test

The [assembly theorem](CubicHP/LocalAssembly.lean) fixes both local
policies. This note gives the proof leading to the finite
positive-payment certificate, now proved in [TRIALS](TRIALS.md).
The physical and circular results remain open.

## Signed inputs

Use the two [readings](READINGS.md) and the [partition](MEETING.md).
On a piece with fewer than 228 original sites, prefix one empty site
precisely when the piece is a chunk and the preceding piece paid
zero. Write b for this loan bit, l for the number of sites including
the loan, and s for the incoming marker count minus b, reduced modulo
four. There are at most 228 sites and at most 378 secondary H's since
\(3a\le5\cdot227\).

For site k, query the retained rank of the primary with ordinal
\(P(i)+\max(0,k-b)\), where P counts primaries, i is the start of
the piece and the search stops at its end. This returns the end if
k is l. Store M(k), the number of secondaries before that rank. The
loan and first original site have equal counts, both zero. The
actual borrowed time belongs to the preceding piece. It supplies
no target H's. The duplicate query is used for counts alone.

The entry \(y_k=M(k+1)-M(k)\) counts exactly the secondaries after
site k. The last target is included. A direct credit requires a
following primary in this piece, a nonempty target, a physical gap
greater than two, and the last intervening retained H one step
before the next primary. The test uses the original timestamps.
[SignedRow](CubicHP/SignedRow.lean) proves the ordinal and gap
identities, capacity \(3M(k)\le5(k-b)\) using truncated subtraction,
and a nonempty final target for every nonsingleton piece.

## Local optimization

[LocalMoves](CubicHP/LocalMoves.lean) specifies the ordinary move
and all branches in SHIFT_DOUBLE. Let j denote the branch start,
q the sites omitted after it, and h its strength. The endpoint
must follow a nonempty target. Ordinary intervals earn twice their
direct credits. A branch earns its doubled gross credit less
\(3q\), and this difference must be positive.

| Branch | Doubled gross after any conflict allowance | Required supply |
|---|---|---|
| Tip or plain | \(4h\) or \(4h-2\) | h early, then h+2 or h+1 late |
| Five or seven | 10 or 14 | 2 then 5, or 3 then 6 |
| Long single | \(4h+2\) | h then h+3 |
| Coupled | \(4q+2\) | at least 3 at start, q+2 at end |
| Boost or unit | \(4q+4\) | signed start test and q+3 at end |
| Octet | 16 | three entries satisfying the timed test |
| One-reserve double | \(6h-32\) | h+2 then h+4 |
| Two-reserve double | \(6h-16\) | h+2 then h+4 |

The implementation also tests all phase and strength restrictions.
A branch includes its own ordinary reserve or reserves. With two
reserves the first is at phase zero. For the supply test the last
early primary counts as the first possible source of a following
target. For example a double needs
\(M(j+h+2)+h+4\le M(j+1+q)\).

[Optimizer](CubicHP/Optimizer.lean) evaluates the Bellman recurrence
by enumerating strengths and endpoints. Each action consumes at least
one site. With a legal first action, continue at the first unused
site in the phase advanced by the emitted marker count. Maximize
doubled payment and break ties by the number emitted. The ordinary
plan is always available. Induction on remaining depth proves legality
and dominance over every legal list, by splitting each competitor at
its first action. The [composition lemma](CubicHP/Schedules.lean)
allows a prefix optimum to be continued in its true outgoing phase.
A zero-payment plan consists entirely of ordinary sites. A plan on l
sites emits at least \(\min(2,l)\) markers and at most l, so subtracting
a borrowed site still gives a positive net contribution.

For length at least 191 the [four-choice argument](DOUBLE.md)
provides a double with c kept sites, h+2 early anchors and h+4 later
witnesses. The last early anchor is site \(c-1+h+2\). Its cumulative
count is no greater than the secondary count before the chosen
time split. The remaining h+4 witnesses prove exactly the menu test.
The final target is nonempty. Use ordinary sites up to the two
reserves, take this action, and apply optimality.
[FinalDouble](CubicHP/FinalDouble.lean) proves the advertised margin
of 115 for the actual optimizer.

## Machine cost

The key consists of the length, 229 bounded counts, 228 direct bits
and phase. [RowTime](CubicHP/RowTime.lean) computes each field in
polynomial time. [FiniteTable](CubicHP/FiniteTable.lean) proves that
testing equality to any fixed key suffices to compile any function
on the finite domain, by induction over its list of possible keys.
This compiles the selected marker count, payment and any fixed encoding
of the action list. [SmallTime](CubicHP/SmallTime.lean) uses it for
the scan. The phase and loan use the unbounded marker count through
polynomial arithmetic. The many possible keys entail a very large
constant. This is a polynomial-time existence proof, with no claim
that the compiled table is practical.

## Prices and the zero case

Charge \(3\min(2,y)\) per entry, plus two if \(y\ge3\), at least
two consecutive original primaries precede it, and the last nonempty
target was not a singleton. The original [price](CubicHP/TargetPrices.lean)
queries the reading before the site. [RowHistory](CubicHP/RowHistory.lean)
proves that the single bit saying whether the preceding nonempty
target was a singleton suffices. An empty entry keeps this bit.
A positive entry sets it precisely for length one. The borrowed
slot is empty and cannot supply the second consecutive original site.

A [singleton preceding target](CubicHP/Loan.lean) forces the loan
at the next chunk. If the previous piece ends in a primary, it is
a free site. Otherwise the last primary-secondary pair has weight
two and the secondary alone has negative weight. This is the entire
previous piece. In either case it has one original site. Even with
a loan there are too few sites for a branch and no direct credit.

At zero payment any target with at least three secondaries must end
within the first two sites, or a one-level tip earns a positive
payment. Prefix capacity forces exactly three secondaries at site
two, no earlier secondary and no loan. An outside singleton would
have forced the loan. Thus its price is 8 and its deficit is one
third, covered by the incoming credit. Every other entry pays in
full. [ZeroPayment](CubicHP/ZeroPayment.lean) proves this with the
actual incoming state.

## What the finite test excludes

A failure at positive payment v needs at least one mark (an entry
of size at least three). The [finite reduction](CubicHP/FiniteLocal.lean)
retains the prefix capacities, monotonicity, nonempty final target,
previous-singleton constraint and the supply bound for every tail.
Absolute times, word length and the full previous history are absent.

For j at most the number of marks, the [initial price argument](CubicHP/MarkCount.lean)
gives
\[
 10v+6j+2\le 3\lfloor5l/3\rfloor .
\]
Indeed every mark contributes at least six units. Without a loan the
first nonempty target either supplies the additional two units on its
own, or is a mark after two or more sites with no outside discount.
With a loan the capacity at l loses at least three units.

[FourChoices](CubicHP/FourChoices.lean) proves that at least one q
between \(l-6\) and \(l-3\) gives
\[
 v\ge 6\lfloor5(q+2)/8\rfloor-34-3q .
\]
For \(l\ge139\) this implies \(6+10v>5l\), incompatible with even
one mark. This reduces the length to 138, the number of secondaries
to 230 and the doubled payment to 68.

For \(j=10d+a\), set \(Q=q+24d,\ V=v+18d\). Then
\[
 10V+6a+2\le3\lfloor5(Q+6)/3\rfloor,\qquad
 6\lfloor5(Q+2)/8\rfloor\le V+34+3Q .
\]
These force \(Q\le138\). For \(Q<100\) the first inequality gives
\(V\le53\). Checking just 390 pairs for the remaining Q and a in
the Lean kernel gives \(V\le L_a\) with

| a | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| L | 71 | 68 | 66 | 65 | 62 | 60 | 59 | 56 | 54 | 53 |

The case \(l<6\) follows from capacity alone. At j=38 this forces
\(v\le0\). Thus at most **37 marks** remain. Each prefix optimum is
bounded by the full score and hence by \(L_a-18d\).
[Ceilings](CubicHP/Ceilings.lean) proves these statements.
[TRIALS](TRIALS.md) closes the induction within those bounds.

## Checks

Run `python3 -B check_optimizer.py` and `python3 -B check_ceilings.py`
in this directory after building. The former ran the Lean optimizer
on 168 signed inputs and matched the Python payment and emitted count.
The latter compiled the original SHIFT_DOUBLE C++ audit and matched
all 105 ceilings with the executable Lean formula. These regressions
are independent of the kernel checks. They do not assert that tied
action lists have identical order or that the walks are correct.

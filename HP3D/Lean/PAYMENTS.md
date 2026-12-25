# From physical sheet repairs to event prices

The starting point is the [limiting physical score](LIMIT.md)
for the simultaneous construction through VACANCY. This note
uses ordered edge units. All events are evaluated in the bulk.
Write Pr for the common limiting probability. No independent
sampling of different positions on a single row is used.

## Coordinates and causes of cancellation

[Directions](HP3D/Directions.lean) composes relative moves.
Write d for one step to the transverse target, a for a step
forward in the repair scan and j for a step to d followed by a
step backward. In (height, column) these are (1,0), (0,1) and
(1,−1) relative to the original face. Each of the three moves
w to the opposite face is its own inverse. They have offsets
(0,0), (0,−1), (−1,0) with a change of face. These claims
include the indexing of the two physical rows at each height.

[Signals](HP3D/Signals.lean) reads D for a miss, F for a first
miss, S for a single successor, M for a reservation, T for a
fresh single and B for M excluding T. F₁ and FL are first misses
with single and long successors. Y means positive and neither
F nor T. Every D has a Y successor. Indeed an unmatched long
followed by zero would match it in the forward greedy order.
Hence the successor is positive. Its predecessor is a miss and
reserved, so it cannot begin a run of misses or be fresh.

[Causes](HP3D/Causes.lean) and [Candidates](HP3D/Candidates.lean)
identify the exact cancellation event as the union below.

* Bypass has F here and T at d.
* Lift has F here, F at d and both positions at d² and just
  before d² free of reservations.
* Release has F here and a donated zero at d. Donation refers
  to the physical assignment of the zero by its previous owner.
* Vacancy has F₁ here, FL at d and Y at d².

Call the union of the last three C. These are disjoint.
A donor is a zero, and the lift and vacancy require incompatible
reservations at d². Each C is a candidate R, defined as F here
and B at d. In particular it excludes a bypass. Every R outside
C loses its station. The source is blocked, and since it starts
a run of D there was no previous repair to consume it.

## Edge credits and deductions

[NeighborPay](HP3D/NeighborPay.lean) splits the mean remaining
edge capacity into twice the vertical and diagonal means, plus
each of the three cross-face means. Apply the following claims
before accounting for cancellations.

* On the vertical pair count one for F here and R at d, plus
  one if both have single successors.
* On the diagonal count one for F₁ here and R at j, or one
  for FL here and R with FL at j. These are disjoint.
* For each opposite-face direction w count one for R at both
  ends.

Let E be the sum of these probabilities with the same factors
of two as the capacity. [OrderedDebits](HP3D/OrderedDebits.lean)
justifies both same-face claims. In the vertical case the target
starts with F and is itself blocked. The source cannot release or
lift. It can cancel by vacancy at the cost of one, since the
target then has a long successor. If the target cancels by C,
charge one for F at its upstream neighbor plus one if the target
has a single successor. This covers even the possible second
edge. In the diagonal case the successor of the target has Y
and is the transverse target of the source. So the source must
survive. If the target cancels, charging one for an upstream
diagonal F covers both disjoint alternatives. Otherwise the
source moves a partner or the target does not move one, exactly
the condition of the finite diagonal capacity lemma.

[Endpoints](HP3D/Endpoints.lean) charges an opposite-face loss
to either canceled end, allowing a double debit. Require only
F and a reserved transverse target at the other end. Denote this
weaker event by H. Reindexing by the inverse move puts both
debits at the canceled station.

## One consolidated inequality

Write [P,Q]ₘ for Pr(P here and Q at displacement m). Define

    gross(P) = 9 Pr(P) + 5 Pr(P and S)
    debit(P) = 2 ( [P,F]_{d⁻¹} + [P and S,F]_{d⁻¹}
                   + [P,F]_{j⁻¹} + sum over w of [P,H]_{w} )
    net(P)   = gross(P) − debit(P).

[Repaid](HP3D/Repaid.lean) gives the exact refund as the gross
of bypass plus the gross of C plus the mean unused run-end
balance J in [0,9]. Applying the edge estimates gives

    7 + 2G + E + gross(bypass) + net(C) − 2 Pr(vacancy) + J
       ≤ 2Q + neutral(pairPrice).

## Computing the prices

[GiveBack](HP3D/GiveBack.lean) goes back to the uncut matching.
At any interior position a spare exists exactly at a matched
long. Its owner may give it up if the next position is outside
D and its transverse target is free. [TwoOwners](HP3D/TwoOwners.lean)
checks both possible owners, one place before or after a given
zero. The allocation is injective, so the two cases cannot
coincide. [Donors](HP3D/Donors.lean) expresses them as two
tests at the zero, each accompanied by a third-row vacancy test
at the owner's abscissa. [DisjointPay](HP3D/DisjointPay.lean)
then splits net(C) additively into lift, the two release cases,
and vacancy.

For any fixed scan parity i let v(A) and w(A) denote the rates
of mask A in this scan and the opposite scan. For source a,
middle b and guard c put

    p = v(a) w(b) v(c),    q = v(a and S) w(b) v(c).

[Triples](HP3D/Triples.lean), [TwoFaces](HP3D/TwoFaces.lean)
and [NetPrice](HP3D/NetPrice.lean) show that net for this
event is the average over the two parities of

    9p + 5q − 2 ((2p+q) w(F) + p (2v(F) w(M) + w(F) v(M))).

The first two upstream positions are both in the opposite scan.
The three cross-face neighbors are in scans i, i and 1−i,
each with its own transverse target. The product rule applies
separately to each debit. No assumption about independence of
two tests on one row is needed. For vacancy a is already F₁,
so q = p, and the extra vertical debit is 2p.

[EdgePrice](HP3D/EdgePrice.lean) computes the other payments
in the same way. The four vertical and diagonal terms use
(a,b,c) equal to (F,F,B), (F₁,F₁,B), (F₁,F,B), (FL,FL,B).
With Rᵢ = v(F) w(B), the cross-face part contributes
Rᵢ (2Rᵢ + R₁₋ᵢ). [FoundationPrice](HP3D/FoundationPrice.lean)
combines them, subtracting the pair price, to give

    7 + 2G + neutral(repairPrice) + J ≤ 2Q.

The script [check_sheet_base.py](tools/check_sheet_base.py)
independently expands the price in eighths of a contact and
compares it to the original SPAN generator after removing the
whole-run terms omitted by ENDCAP. It checks 65 distinct signed
monomials up to degree five. Run from HP3D with
`PYTHONPATH=. python3 Lean/tools/check_sheet_base.py`. The
Lean result uses the test functions directly. The later passage
to the compressed numbered circulation still needs a kernel proof.

## Additional contacts through FORCED

[AllocateEdges](HP3D/AllocateEdges.lean) restricts the earlier
claims to edges for which both ends have F. Write L for a D
preceded by a D, I for L followed by D, K for F followed by D,
and MM for M followed by M. Use the following events at one
column. The right factor tests the transverse target.

|Event|Source|Target|
|---|---|---|
|A|L|T|
|B₂|I|MM excluding T|
|C₁|F|Y|

[RunFlags](HP3D/RunFlags.lean) and [RunPairs](HP3D/RunPairs.lean)
prove that A forces a deletion here. The preceding target was
free, so a repair cannot have consumed this request. C₁ also
forces a deletion here. For I with target MM, the current and
next requests are blocked and cannot cancel. Either this station
is deleted, or its predecessor and successor are both deleted.
In the second case the successor is outside F. All these claims
refer to the physical plan, even when its pairing phase depends
on remote parts of the word.

[RunEdges](HP3D/RunEdges.lean) defines additional usable edges.
Both stations must be deleted and at least one must be outside F.
A same-face edge requires that the source is F, its successor
is D, or its target is L. A diagonal additionally requires that
the endpoint on the target row has a long partner. For a
cross-face edge changing height, each endpoint must have F or
a T target. Every such edge has one unused unit of capacity.

### Same face

[HalfClaim](HP3D/HalfClaim.lean) uses I on the source row,
with either I and (MM or T), or K and Y, on the next two
rows. At the source, either the center or the next station is
deleted. On the target row, either the center or both its
neighbors are deleted. If the two centers are deleted, or
the two next stations are deleted, use a vertical edge when
possible. Otherwise take the diagonal to the preceding target
station or from the next source station to the target center.
Each possible diagonal ends at a D followed by a D. At the
center source the successor is D. At the next source the
target is L. Both possible sources lie outside F.

Consequently each occurrence is supported by an eligible edge
from here or one step forward. The probability of the latter
event equals that of the former by translation. This proves
the half-unit bound without choosing between overlapping
windows.

[FullClaim](HP3D/FullClaim.lean) uses F at the source and a
third or later D with reserved target on the next row, or
an exactly second D with fresh target. That D has Y, so the
source is deleted. The next row supplies a deletion here or
just before. In the second-D case A forces it here. Otherwise
the preceding D is noninitial and has a long partner. Thus the
full claim uses an eligible edge, now with an F source. These
two kinds of claims are disjoint at the source.

### Opposite faces

[SideTests](HP3D/SideTests.lean) uses the three disjoint events
in the table. At equal height take every ordered pair except
(C₁,C₁). Give a full unit unless the first event is B₂, in
which case give half. [SideCarry](HP3D/SideCarry.lean) proves
that if the first station is deleted then either its flat or
tilted neighbor supplies the other deletion. With C₁ first, the
neighbor can always be chosen outside F. Otherwise the first
station is outside F.

If the first station is retained, shift the half-unit to its
successor. That successor is deleted and outside F. Its two
neighbors again include a deletion. It cannot have a full
claim of its own. Being outside F excludes C₁, and the reserved
target at the previous column excludes A. Thus two half-units
at most reach an endpoint. Transport preserves their total.

At unequal heights, (A,A), (A,C₁) and (C₁,A) are supported
directly by an eligible edge. [SideBudget](HP3D/SideBudget.lean)
adds the three directions after averaging both face orders.
The new payments are valid for the same physical plan, with
the full balance J still available.

[RunRate](HP3D/RunRate.lean) and [SidePrice](HP3D/SidePrice.lean)
split the disjoint alternatives and use the joint product
formula. The new inequality is

    7 + 2G + neutral(forcedPrice) + J ≤ 2Q.

The coefficient audit now matches all 86 signed monomials
of FORCED after removing the superseded whole-run and suffix
terms. This proof precedes the physical changes in ENDCAP.

## Which credits a restoration can remove

[Bond](HP3D/Bond.lean) keeps each charge in its physical
direction. On a pair of F stations reserve the remaining
capacity. On other pairs reserve one only if eligible under
the FORCED rules above. Let T be the ordered sum of these
mean charges. The argument through FORCED proves directly

    neutral(forcedPrice) + J ≤ mean(refund) + T − neutral(pairPrice).

This comparison is independent of the score of any new plan.
[BondCaps](HP3D/BondCaps.lean) bounds each charge by one with
one exception. On a diagonal a moved edge forces a subtraction
for the refund. Across faces the two relocated sites cannot
be neighbors. Only a vertical charge can exceed one, and then
it is at most two, with F₁ at both ends.

[BondEnds](HP3D/BondEnds.lean) proves that a positive charge
joins two actual deletions and that opposite-face charges
agree from the two endpoints. The load at a station sums
the two outgoing same-face directions, the two incoming
directions and the three cross-face directions. For any
set P of stations to be restored, write T' for the sum
restricted to pairs avoiding P. Transport in the incoming
directions and across faces proves

    T ≤ T' + 2 mean(1_P · load).

Indeed count a disappearing charge at either or both affected
ends. [Restoration](HP3D/Restoration.lean) verifies this even
for P depending on the entire sheet.

At a noninitial station with successor outside D, suppose its
target has neither L nor T. There is no outgoing same-face
charge and no height-changing opposite-face charge. Neither
incoming charge can be doubled. Thus load ≤ 4, so an arbitrary
set of such restorations costs at most 8 Pr(P) ordered units.
[TerminalLoad](HP3D/TerminalLoad.lean) proves this conditional
bound. Realizing a new plan that preserves T' is separate.

## ENDCAP

Call a station terminal if it is a D and its successor lies
outside D. There are two masks.

* N₁ is a noninitial D with a single successor.
* Nᴸ is a D whose successor is a matched long. This may be
  the first D of the run.

For both masks test a lifted transverse target or a donated
zero. For N₁ also allow FL at the target with Y on the third
row. These are the same disjoint target tests as the earlier
cancellations. [TerminalTests](HP3D/TerminalTests.lean)
defines them independently of how a run was paired.

### Physical construction

[EndPolicy](HP3D/EndPolicy.lean) builds a board with extra
crossings for noninitial terminal requests whose target is lifted
or donated. The owner and lift policies had already vacated the
necessary slots. All earlier grants remain valid. Crossings
need no preceding slot, so the side clearances are unchanged.

[EndPairs](HP3D/EndPairs.lean) compares the pairing recursion
before and after this change. Exactly the suppressed requests
are removed from the list of denials. The very next request
is outside D for ENDCAP. For the final-zero extension below it
has an unreserved target. Neither can start another repair. Thus
the only affected pair starts at the suppressed position itself,
and a suppression has no effect if that position was consumed.
This also proves that a freed partner resumes its recorded
route with any spare transfer applied.

[EndVacancy](HP3D/EndVacancy.lean) then changes every original
pair with single partner facing FL and Y into a vacancy job.
The FL target cannot itself use a new crossing since it starts
a run. Its Y target prevents the earlier cancellations there, so
its two-long job leaves the required station bare. These sources
cannot have received a crossing and the new jobs include every
old vacancy. Applying the board vacancy lemma proves simultaneous
legality.

### Accounting

[EndSites](HP3D/EndSites.lean) and [EndCredit](HP3D/EndCredit.lean)
show that the H sites credited by the changed plan include
the surviving displaced sites and the original retained sites
plus each new restoration. [EndLedger](HP3D/EndLedger.lean)
filters both deletion and displacement sets by the same
restorations P. Subtracting the new costs from the old gives
exactly 14 ordered units for a restored single-partner pair
and 18 for a restored long-partner pair.

[RevisedScore](HP3D/RevisedScore.lean) takes the average with
the same strip and width errors as for the reference plan.
For every pair avoiding P the two membership tests for moved
partners are unchanged. [Surviving](HP3D/Surviving.lean)
therefore recovers T'. For any plan satisfying these physical
conditions we obtain

    7 + 2G + neutral(forcedPrice) + J + mean(saved cost)
        ≤ 2Q + 2 mean(1_P · load).

[TerminalEvent](HP3D/TerminalEvent.lean) identifies P in the
bulk as the qualifying tests where the reference plan actually
deleted the station. At such a station the load is at most
four by the preceding section. Thus the net ordered saving is
at least six or ten. Only five or nine is required.

[EndPayment](HP3D/EndPayment.lean) proves that when there
was no deletion, the run-end balance itself pays. The station
was blocked and the next station was not. If canceled it was
an initial D and hence of type Nᴸ, with balance nine. Otherwise
the preceding repair consumed it, leaving balance five for N₁
or nine for Nᴸ. This proof works at the station itself and
does not sum any whole-run discounts.

[EndPrice](HP3D/EndPrice.lean) evaluates the resulting four
three-row events for N₁ and three for Nᴸ. In contact units

    7/2 + G + neutral(endPrice)/2 ≤ Q.

The independent coefficient audit agrees with every one of
the 100 signed monomials of the original ENDCAP program.

## Final zeros and the two-safe discount

The shared board above also admits a crossing at a noninitial D
with a D successor if that successor has an unreserved target.
The successor's mode cannot be stay. Thus the denial recurrence
still agrees from the next position onward.

[ZeroTarget](HP3D/ZeroTarget.lean) identifies the additional case.
The target cannot be a lifted D since any D forces a positive
successor. It is a donated zero. Conversely, for a reserved zero
with unreserved successor, the matching edge has to come from
the predecessor. Its owner has a zero successor, hence no D
successor, and can transfer precisely when the third-row guard
is free. An initial request already receives this donation.

[ZeroLoad](HP3D/ZeroLoad.lean) bounds the load by four even with
the D successor. Neither the target zero nor its predecessor is
D, so neither outgoing same-face charge can have two deleted
endpoints. The higher cross-face charge is zero since the source
is noninitial and the target is not T. A restoration saves 18
before subtracting at most eight. If the request was already
canceled or consumed, the next target is free and the long
partner gives balance nine. Charge nine in either case.

[TwoSafe](HP3D/TwoSafe.lean) shifts the exact length-two event
to its second position. Its predecessor was deleted and it was
consumed. The second Y excludes every restoration test and its
balance pays five, leaving four when the next gap is long.

[ZeroPrice](HP3D/ZeroPrice.lean) proves the resulting inequality
with neutral(zeroPrice)/2 in place of neutral(endPrice)/2.
The price adds nine times the three-row final-zero rate and
five times the two-row safe-pair rate before division by two.
The independent audit matches 104 signed monomials when the
four swap tests are omitted from the EXCHANGE objective.

## Simultaneous physical exchanges

[SwapPolicy](HP3D/SwapPolicy.lean) specifies which pairs may
exchange. The source is an original two-long job. The aligned
target is a single with its own job. The partner has a usable
horizontal or transverse spare and does not lift. No upstream
vacancy uses the empty station. The theorem allows any subset
of such pairs.

[Claims](HP3D/Claims.lean) keeps all the exterior reservations
of both original contributors to a pair, including unused spares.
The middle station is protected only when an actual job uses it.
Thus the paired job can still use the partner's spare after all
changes of ownership. [TradedColumn](HP3D/TradedColumn.lean)
excludes any reservation above the participating single. On its
own row the single is positive, so no loan is possible. Its job
excludes consumption as a partner, leaving the upper ray unused.
The only visitors that could use that ray are the source itself
and its successor. The former was denied and the latter does
not lift.

[SwapStock](HP3D/SwapStock.lean) partitions the new resources.
Ordinary resources retain their claims except that the single
gives up its exterior base. The new two-long job takes that base
and the free upper ray. The single takes the unclaimed station
at the source. Each transfer determines its source and target
uniquely. [SwapLegal](HP3D/SwapLegal.lean) checks all pairs of
these classes, the allowed regions and gap lengths. The result
retains every previously credited H, while the two-long job now
reports the extra exterior H. The next step is to credit its two
edges and derive the local conditions from the masks.

### Extra contacts

For a swap at i let d be its target row one column back and
j the aligned target. The new H occupies moved(d). The identity
upper(d) = old(i) proves that distinct swaps have distinct d,
and moved is injective. The two neighbors are old(d) and old(j).
The former touches the tip by the previous-entry edge, the
latter by the usual moved-to-retained edge. They are distinct.

[SwapEdges](HP3D/SwapEdges.lean) removes all these tips from
the credited set before applying the old ledger. The tips are
outside the plane. Neither d nor j was originally deleted, so
both neighbors remain, and no tip removed could be a previously
credited displaced H. Thus reinserting the tips gains at least
four ordered edges per exchange, with both orientations counted.
[SwapCredit](HP3D/SwapCredit.lean) incorporates the resulting
integer bonus into the physical certificate.

[BonusLimit](HP3D/BonusLimit.lean) permits any bounded observable
whose sum fits this bonus on each finite sheet.
[BonusPrice](HP3D/BonusPrice.lean) uses it for an event E as
follows. Execute only actual deletions that also pass the finite
exchange checks. Suppose throughout the bulk that every deleted
E passes, and every undeleted E has balance nine and gets no
terminal or final-zero discount. Four ordered units per E then
survive in addition to zeroPrice. An undeleted E can overlap
the two-safe tail because five plus four is nine. Consequently

    7/2 + G + neutral(zeroPrice)/2 + 2 Pr(E) ≤ Q.

This conditional lemma isolates the remaining mask implications
and avoids any assertion that events near the seams can be used.

### Instantiating EXCHANGE

[ExchangeTests](HP3D/ExchangeTests.lean) takes E from the original
program. The target is a single. If its predecessor is a miss,
that predecessor must have an unreserved target. Require either
a middle of three D's with unreserved next target or a final D
with matched long successor and no D directly upstream.

The current request is blocked, has a long partner and is followed
by no blocked request. A single cannot be a donated zero or a
lifted head. This excludes every terminal restoration or final zero.
If the request was canceled or consumed the balance is exactly nine.

For an actual deletion the job is thus an unchanged two-long pair.
[SwapSpare](HP3D/SwapSpare.lean) checks its partner. The partner
cannot use a preceding slot since the preceding long is positive.
It cannot lift or shift since it follows a D. No denial at this
partner leaves precisely the horizontal or transverse choice,
including any proactive reassignment. [ExchangeHost](HP3D/ExchangeHost.lean)
proves that the predecessor of the target was not blocked. The
single therefore starts its own job, and neither endpoint is lost.
An upstream vacancy would require both a miss above and an initial
D here. [ExchangeClear](HP3D/ExchangeClear.lean) excludes that
combination. [ExchangeReady](HP3D/ExchangeReady.lean) assembles
the finite conditions for every bulk event with an actual deletion.

[ExchangeMasks](HP3D/ExchangeMasks.lean) splits E into its four
disjoint products on two, three, three and four rows. These use
target masks 38, 39, 42 and 43 respectively. The third-row free
test is required exactly in the second and fourth products.
[ExchangePrice](HP3D/ExchangePrice.lean) proves

    7/2 + G + neutral(exchangePrice)/2 ≤ Q.

The independent expansion agrees with all 112 signed products
of exchange.terms. The comparison with the compressed circulation
masks still has to be verified in Lean.

## RUNTRADE and additional even streaks

[StreakBudget](HP3D/StreakBudget.lean) isolates a reusable
five-unit saving at an endpoint. Require no terminal or
final-zero payment, no two-safe payment, no actual deletion
there, and a balance of five for a single successor or nine for
a long one. EXCHANGE cannot take anything from the first case,
and it takes at most four from the second. For any collection
of such endpoints, add five times their frequency to the
ordered lower estimate.

[RunTradeEnd](HP3D/RunTradeEnd.lean) first considers exactly
three D's opposite a run starting with at least two D's, with
the two free positions needed on the third row. The first
source is canceled by a lift. The second therefore starts a pair,
and the third is consumed with a safe target. For exactly four
D's with four reserved targets and both outer targets safe,
the first and third start pairs. In either case the predecessor
of the last position is noninitial, excluding the two-safe charge.

Move both events to their endpoints. Their source head positions
are then mutually exclusive. Translation preserves the mean.
[RunTradePrice](HP3D/RunTradePrice.lean) evaluates the triple
and pair products at these rates. The independent expansion
matches all 116 signed monomials of runtrade.terms.

## Isolated pairs inside larger runs

[IsolatedPair](HP3D/IsolatedPair.lean) anchors the two misses
at their second position. If the preceding source is D, its
free target prevents an earlier repair. Otherwise the first
source is a head facing Y or facing F with a reserved third-row
position. Neither can be canceled because its successor is D.
The first source is therefore deleted. The second target is
positive. If it is an F the third-row guard excludes both lift
and vacancy. The next source is outside D or its target is free.
This makes the second source a consumed end with no terminal
or final-zero payment.

[IsolatedEnd](HP3D/IsolatedEnd.lean) excludes the exact two-safe
case explicitly. Each RUNTRADE payment requires a blocked position
two places earlier, contrary to the left boundary test here.
The endpoint can therefore spend the five units of StreakBudget.

[IsolatedMasks](HP3D/IsolatedMasks.lean) uses the two bits recording
an additional D to the left and right, then chooses the guard
according to the first D on the target row. [IsolatedSound](HP3D/IsolatedSound.lean)
proves that these data are unique and each of the nine retained
cases passes all the tests. [IsolatedPrice](HP3D/IsolatedPrice.lean)
adds the corresponding two- or three-row products. All 134
signed terms agree with the program through CASCADE Section 1.

## Additional even streaks of lengths two and four

These are exactly the lengths retained by WINDOW_SHEET.
[EvenStart](HP3D/EvenStart.lean) handles five starts. The first
request can be a head facing Y or facing F with a reserved third
row. Alternatively the preceding request succeeded at a free
target or was canceled by a bypass or lift. Each rule forces an
actual deletion at the first position. Alternation then consumes
the last member of the streak.

[EvenPair](HP3D/EvenPair.lean) proves that the length and start
are unique. At length two the first two rules and the ordinary
success are omitted, so the source two positions back must be
an F. At length four that position has a D predecessor. The
remaining bit is the status of the next source. At length four
the first rule is retained only with another D next. This gives
thirteen choices.

[EvenExclusions](HP3D/EvenExclusions.lean) uses these restrictions
to exclude the earlier whole-run credits. At length two after
a lift and with no further D, the first target in the streak
must be outside D, excluding the three-run price. At either
length the position two places back is blocked, excluding the
isolated pair. Safety at the last target precludes terminal
changes. The ending has no blocked successor.

[EvenMasks](HP3D/EvenMasks.lean) includes the additional
single-successor and transfer exclusions of the original masks.
[EvenSound](HP3D/EvenSound.lean) verifies their sufficiency.
[EvenRates](HP3D/EvenRates.lean) shifts the two different guards
to their proper columns on the third row.
[EvenPrice](HP3D/EvenPrice.lean) proves the combined inequality
and exposes the endpoint predicate for later route changes. The
independent comparison matches 160 signed terms before adding
the cascade transfers, side changes and shifted-bypass bonuses.

## Shared route changes

CASCADE and SHIFTED_BYPASS pass a sequence of transverse base
positions one step forward. [RelayRoles](HP3D/RelayRoles.lean)
distinguishes nine roles. An unchanged job keeps everything.
A lifted start or a transverse intermediate becomes a shifted
ladder. A final transverse route can instead give away its own
column. A two-gap repair can split into two ordinary jobs, with
its first gap either taking that column or ending a shifted run.
The second gap resumes as a single or a transverse long.
[RelayPlan](HP3D/RelayPlan.lean) proves the resulting gap list
and all job lengths are correct.

[RelayTable](HP3D/RelayTable.lean) identifies the original
stock and the additional sites required for each role. Each
token has one designated destination. Lean checks every new
resource of every role against its own stock and the stock
of each permissible donor by kernel reduction.
[RelayOrigin](HP3D/RelayOrigin.lean) lifts this local check to
the full chart. [RelayLegal](HP3D/RelayLegal.lean) uses the
unique issuer and destination to prove exclusivity. A center
token never changes levels and a change of levels for an exterior
token preserves the allowed-region test.

[RelayReport](HP3D/RelayReport.lean) proves that each split
restores the central H. Every previous H report survives except
possibly the former displaced H of a split pair. These are
conditional lemmas. A particular schedule must still supply
the extra sites, the indicated neighboring donors and the pair
constraints.

### Combining restorations with swaps

[RelayCredit](HP3D/RelayCredit.lean) treats earlier reports as
paid by the final H set together with possibly retired displaced
sites. The latter are outside the plane. Retiring such a site
requires a deletion at its index, whereas an approved exchange
tip has a nondeleted index. Thus each retained exchange still
has its two edges to the original plane, and the same tip
removal argument gives four units. Filtering the original
deletion and displacement sets by the union of restorations
accounts for every previous site still required.

[RelayEarns](HP3D/RelayEarns.lean) applies this to a valid schedule.
[UpgradeSchedule](HP3D/UpgradeSchedule.lean) and
[UpgradePrice](HP3D/UpgradePrice.lean) reduce later improvements
to a physical bonus certificate and a local payment inequality.
The charges consist of all earlier event payments and twice
the incident load at restored positions. The available funds
are the remainder, costs saved by restorations and physical
bonus. Where neither the restorations nor exchanges changed,
the earlier estimates settle this inequality directly.

## L64. What a restoration can cost

[RowsApart](HP3D/RowsApart.lean) proves the adjacency exclusions in
the original pairing. On the incoming row the two possible owners are
consecutive. The two opposite-face owners at equal height are also
consecutive. At most one of each pair was erased. When neither forward
neighbor was erased this gives load at most four, including the extra
vertical edge between two moved H sites. At a noninitial source the
vertical exception disappears. [Absences](HP3D/Absences.lean) reduces
three to three minus the number of empty rows, with emptiness tested
against the original unmatched mask.

[UpgradeBudget](HP3D/UpgradeBudget.lean) pays five ordered units for a
CASCADE endpoint satisfying the local conditions in either phase.
It also pays six plus twice the number of empty rows for a shifted
bypass and reserves another two units for the side change. These
estimates allow any surviving subset of exchanges at such an endpoint.
The actual tests and simultaneous physical assignments still have to
imply these hypotheses.

## L65. CASCADE windows and pairing phase

[RunWindow](HP3D/RunWindow.lean) decodes backward intervals. A prefix
of a run pins down its length from the initial flag. The
[three masks](HP3D/TransferPatterns.lean) use n = 2, 3, 4 only.
In these windows a stronger conclusion than the full-depth proof is
available. The source excludes a run of length two and its position
n−1 steps back is outside D. It is therefore initial or ends a triple.
In the latter case n = 4. The initial member of the triple then faces
the second member of a four-run and its request cannot be canceled.
The next two targets are also reserved, so the third member is erased.
For an initial source, the target is also a noninitial request and
the source is erased directly. [TransferPhase](HP3D/TransferPhase.lean)
therefore excludes every prior discount needing a consumed endpoint.

[TransferRate](HP3D/TransferRate.lean) obtains the six triple products
and the corresponding score implication given simultaneous physical
assignments. The independent coefficient check agrees through 166
signed terms. It also checks the additional 48 shifted-bypass terms
against the original source. The program is outside the proof.

## L66. SHIFTED_BYPASS and the combined price

[ShiftPatterns](HP3D/ShiftPatterns.lean) and
[ShiftPhase](HP3D/ShiftPhase.lean) prove the six code conditions
force a noninitial erased endpoint. The depth and partner are unique.
The single at the target rules out CASCADE. The upper-row test at
the initial request must be combined with any additional absence
test on that row. [ShiftQueries](HP3D/ShiftQueries.lean) does that
and distinguishes the two opposite rows. [ShiftRate](HP3D/ShiftRate.lean)
proves all 48 terms, counting both parities. The separate check now
agrees through 214 signed terms, before the four side families.

[JointPrice](HP3D/JointPrice.lean) combines both changes, retaining
every feasible exchange outside shifted endpoints. Its conditional
score still has one contact per shift in reserve for the side changes.
To discharge the schedule hypothesis it suffices to realize the
events away from a bounded margin. No job is required at the margin
where the row tests have no limiting cost.

## L67. Local certificates suffice for simultaneous placement

[RelayPermit](HP3D/RelayPermit.lean) colors each address according to
its gap and defines one possible role per job. It also fixes which job
could issue any extra token. This eliminates pairwise checks between
different selected intervals. [RelayChains](HP3D/RelayChains.lean)
requires a permit and a finite donor chain. A selected pair must
include a permit for the second job. [RelayUnion](HP3D/RelayUnion.lean)
activates all certified ordinary chains and only the selected pairs.
An ordinary chain can end unused. Every receiving job still has its
donor, and all earlier reports of unsplit jobs persist.

[Assemble](HP3D/Assemble.lean) chooses only requested erased endpoints
where the certificates exist on the actual sheet. The limiting
inequality now needs an eventual local witness at each requested
endpoint, with the chosen feasible exchanges. No global packing
existence hypothesis is needed beyond these local tests.

## L68. Matching the actual jobs

[RelayAddress](HP3D/RelayAddress.lean) identifies the normalized job
address, its gap color and adjacent indices.
[IntactPair](HP3D/IntactPair.lean) proves that an erased request
outside the terminal and chosen exchange masks still has its original
pair in the revised chart. [RelayMode](HP3D/RelayMode.lean) and
[RelaySolo](HP3D/RelaySolo.lean) prove the required original lift
and transverse jobs survive both the matched-loan changes and the
selected exchanges. The exchange set may be any subset of the
surviving events, to allow future side changes.

## L69. Unconditional score through CASCADE

[ClearLane](HP3D/ClearLane.lean) and
[NoVisitors](HP3D/NoVisitors.lean) reduce exterior vacancies to the
two preceding-row modes and a test on the home row. This includes
matched owners. [EndColumns](HP3D/EndColumns.lean) proves the two
extra columns available after every chosen exchange.
[OrdinaryPermits](HP3D/OrdinaryPermits.lean) certifies each local role.

[RoutePrefix](HP3D/RoutePrefix.lean) proves by induction on the number
of interior passes that each successful prefix supplies the next
request. [ReceiveBase](HP3D/ReceiveBase.lean) applies it to the transfer
masks. [CascadeVerified](HP3D/CascadeVerified.lean) discharges the
physical hypothesis and gives the price through all 166 terms for
every limiting counterexample. The exchange family can now be any
subset of tapped, including the entire family for this result.

## L70. Unconditional score through the shifted bypass

[SingleColumn](HP3D/SingleColumn.lean) keeps the single in place and
excludes all home and transverse requests above it. For a long partner
the target and source tests already imply the preconditions of the
exchange. [UnusedSwap](HP3D/UnusedSwap.lean) and
[ShiftSpare](HP3D/ShiftSpare.lean) prove that when it is suppressed
no one can occupy its center or its partner's spare. The partner is
routed transversely because its own request succeeds.

[ShiftPermit](HP3D/ShiftPermit.lean) and
[RelayVerified](HP3D/RelayVerified.lean) finish the construction.
Assembly.joint gives the inequality through the 214 signed terms plus
one additional contact per shifted event. The proof realizes all
chains for any subset of exchanges outside shifted events. The
additional contact is needed when paying for the side improvements.

## L71. Physical rule for side changes

[SidePlan](HP3D/SidePlan.lean) takes an arbitrary legal chart.
Each flagged pair has two additional exterior rays on the near row.
Only the second can contain a P and only a one-gap ordinary single
can own it. If so its P moves to the vacated center. [SideStock](HP3D/SideStock.lean)
and [SideLegal](HP3D/SideLegal.lean) prove simultaneous uniqueness.
Translating a claimed exterior ray back one row gives a token of
the original pair, so two modified pairs cannot collide. These are
local physical implications. Applying them still needs the tests
on the near and far rows and the score calculation.

The ordinary donor checker now requires two consecutive D marks at
every finish, including unused auxiliary chains. This ensures the far
row test excludes their extra upper rays. The previous applications
already supply those two marks and have been rebuilt and audited.

## L72. Side contacts in a physical sheet

[SideEdges](HP3D/SideEdges.lean) counts three neighbors for each new
H on the near row. [SideReports](HP3D/SideReports.lean) separates
the new tips from every surviving exchange tip, since a coincidence
would delete the far neighbor. [SideKept](HP3D/SideKept.lean) uses
the retired tips solely to recover old reports. The final bound in
[SideCredit](HP3D/SideCredit.lean) excludes both families of new
tips before applying the old retained-site count. In particular
the old displaced H of a side pair is no longer required to be
present. This requires removing the same sites from the earlier
edge account, which is the next step.

## L73. Moving tips and surviving payments

[SideLedger](HP3D/SideLedger.lean) removes the relocated tips from
the set of moving sites before counting the surviving edge credits.
Each selected pair earns six ordered contacts, less four when it
replaces an already paid single partner. [SideLimit](HP3D/SideLimit.lean)
averages this exact account. Only a double vertical credit or an
oblique credit with a displaced partner at the target can be at risk.
For the latter, a positive charge forces both endpoints to be initial
with single successors. Otherwise an earlier refund uses the edge.
[SideDiagonal](HP3D/SideDiagonal.lean) proves this implication and
[FlankBudget](HP3D/FlankBudget.lean) combines all five edge types.
The resulting score bound requires both physical feasibility and the
local exclusions in Side.secure. These hypotheses remain to be
established for the selected patterns.

## L74. Who can occupy the side rays

[FlankSchedule](HP3D/FlankSchedule.lean) fixes the simultaneous
relay schedule of the previous construction. [FarTest](HP3D/FarTest.lean)
and [FarReserve](HP3D/FarReserve.lean) exclude every additional
issuer on the two possible far positions. An aligned issuer would
split a deleted pair. A preceding issuer would either resume a long
here or end a pass with two preceding D marks. The far test and
positivity after D preclude each case. [FarQuiet](HP3D/FarQuiet.lean)
also excludes matched owners, visitors and exchanges. By the original
resource provenance and uniqueness, the only possible occupant in
[NearOwner](HP3D/NearOwner.lean) is the ordinary single on a fresh
column, and it uses only the base.

## L75. Simultaneous realization of side moves

[NearSites](HP3D/NearSites.lean) checks all three H neighbors.
[NearCenter](HP3D/NearCenter.lean) shows that the selected pair
has exclusive access to its middle station. An incoming vacancy
would imply a D on the free near position. A new relay occupying
that station would have to be issued by the selected pair itself,
whose role is unchanged. [NearColumns](HP3D/NearColumns.lean)
combines those results into the physical readiness test. This
finishes the simultaneous construction in [SideRealized](HP3D/SideRealized.lean).
Side.realize_score now takes an exchange selector and side selector
with only local pattern and payment obligations. It automatically
restricts finite side changes to physically certified positions
outside the bulk as well.

## L76. Paying the start and the consumed partner

[SideRequest](HP3D/SideRequest.lean) lists the local requirements.
If an erased start has a partner claiming x, charge min(3,x) to
the start and subtract it from the partner. The two changes cancel
in expectation by translation. [SideSelection](HP3D/SideSelection.lean)
proves that a claiming partner alone suffices for the change.
[SideSplit](HP3D/SideSplit.lean) checks both claims against six,
allowing four fewer units for a single or when forgoing an exchange.
An already shifted bypass pays from its two-unit reserve.

Only a consumed long end can have a claim above three. It has
nine units of remainder and neither a terminal nor exchange payment.
The older tail and even-run claims are mutually exclusive and use
at most five. [SideSurplus](HP3D/SideSurplus.lean) pays the at most
three remaining units here. [SideBound](HP3D/SideBound.lean)
adds half the mean of any admissible request field to the ordered
sheet estimate through shifted bypass, expressed in ordinary contacts.

## L77. Exhaustive classification of the 66 side products

[SideAlphabet](HP3D/SideAlphabet.lean) uses seven source summaries,
sixty target summaries and thirty-two guard summaries. They include
inconsistent combinations, which are harmless. The gate is tested
independently of the two upper rows. [SideRules](HP3D/SideRules.lean)
lists the 37 basic, 21 blocked-owner and eight exchange alternatives
with the original mask numbers in comments. The list can be regenerated
by running `PYTHONPATH=. python3 Lean/tools/make_side.py` in HP3D.
Only the list itself enters the proof. [SideCheck](HP3D/SideCheck.lean)
checks all 13,440 triples by kernel reduction, ruling out duplicate
charges before testing near or far slots. [SideChecklist](HP3D/SideChecklist.lean)
gives the allowed rule and its local implications for any hit.
The interpretation of those summaries on actual words is separate.

## L78. Complete sheet estimate

[SideReading](HP3D/SideReading.lean), [SideDestination](HP3D/SideDestination.lean)
and [SideContext](HP3D/SideContext.lean) interpret every summary
on the actual ordered matching. A zero cannot have donors on both
sides. At an assigned zero where neither donor is available we may
use the supplementary rule when the following position is reserved.
[SideExclusions](HP3D/SideExclusions.lean) excludes each conflicting
change or competing edge. [SideSlots](HP3D/SideSlots.lean) checks
both possible starts unless the start is forced. [SideHit](HP3D/SideHit.lean)
then derives a Side.Request for every hit of every rule. By uniqueness
the full sum is admissible, as shown in [SideTotal](HP3D/SideTotal.lean).

The unconditional conclusion in [SideRatesFull](HP3D/SideRatesFull.lean)
is `HP3D.Profile.Scene.Side.Table.sheet`. For any hypothetical
bad limit L its score Q satisfies

    Q ≥ 7/2 + G + (price(false) + price(true))/4.

Here price is Table.price at the rates of L. It adds 66 products
to Bypass.price in each direction. Every factor is an ordinary
single-row test. The product formula follows from the distinct
relative heights 0, 1, 2, −1, −2. An unrestricted guard costs
no factor, since its limiting frequency is exactly one.

As an independent regression check run
`PYTHONPATH=. python3 Lean/tools/check_side.py` from HP3D.
It parses the committed list of Lean rules and compares a separate
implementation of the side mask definitions on all 10,267 length-seven
paths in both directions. It also compares all 346 signed monomials
of degree at most five, including the prior calculations, with
window_sheet.terms. Both comparisons pass. The program is outside
the kernel proof. Translating Table.price into the joint graph's
column numbering within Lean is still required.

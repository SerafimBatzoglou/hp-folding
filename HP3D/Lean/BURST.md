# BURST with ordinary rows

## L227. Reducing the number of prefix tests

The charge for offer 3 in [the original proof](../BURST_STRIP.md) admits
a certificate using the 175 shapes with **only uncompressed interiors
and single-flag exits**. The certificate passed independent
replay and the Lean kernel. See [L259](#l259-payment-for-every-finite-flag-word-and-an-actual-fold)
for the completed proof and the finite score statement.

### The units

Write \(x,y,z\) for the next three positive-gap flags. The search uses
\[
 d=742-1770x+1340[10]+1530[111].
\]
Here a bracket means that the indicated word begins at the current
position. The physical invoice increments by
\(c=d+200+1340(y-x)\). This charges 01 in the invoice and 10 in
the search. For row \(i\) put \(m_i=\text{meter}_i-k_i\), with
\(k_i\) its number of H sites. An entry \((u,i,r)\) in a node with
first bit \(x\) is a physical request for unfinished suffix \(u\),
row \(i\), and credit
\[
                 r-200(m_i+|u|)-1340x .
\]
This conversion is exact at each step, even for negative \(d\).
[StripBurstCharge](HP3D/StripBurstCharge.lean) verifies the identities.

### Two ways to support a request

At a node with window \(xyza\), consume \(x\) and take either new bit
\(b\). If the child needs \((ux,j,s)\), demand \((u,j,s+d)\) here.
The charge and the change in length cancel under the conversion.
If the child needs \(([],j,s)\), use a proposed row \(i\) with its
\(k_i-1\) interior flags \(u\) immediately preceding the current bit.
Check the interior against the catalogue. The exit is \(x\). Check
the legal entrance into \(j\), counting \(v\) actual crossing contacts.
A proposed demand \((u,i,r)\) suffices when
\[
                     s+d\le r+200(m_j+v).
\]
Indeed the actual paid row supplies \(k_i+m_i+v\) and has length
\(k_i\), so the same conversion gives the physical transfer. Each
child demand can use a different row. Combine repeated demands at the
same suffix and row by keeping their maximum. This proves the full
one-position step in [StripBurstStep](HP3D/StripBurstStep.lean) and
[StripBurstLink](HP3D/StripBurstLink.lean).

### Shared continuations

The search retains four upcoming bits. A record gives the four bits,
the two successors and the list of proposed rows and raw demands.
An interior successor references a strictly earlier record. A stop
references one of 256 root tables at the updated four bits. For such
a stop, pay every request of that root and an extra bare row with
credit −20,000. This last credit ensures the short-word finish.
Roots are checked to have no pending suffix. There are finitely many
root credits, hence a uniform bound on the initial cost. Include an
arbitrary bare row for windows shorter than four flags.

Process records in increasing order. Determine the necessary history
length by taking the maximum interior length of a proposed row and the
two children's lengths decreased by one, floored at zero. Propagate
histories from the roots in reverse order. All parents of a shared
record must agree on the entire required history. This verifies that
the proposed row tests and every retained suffix apply on every visit.
Reconstruct the requests by the two rules above, checking the stops
after all roots are known.

Assign rank zero to records with two stops. Otherwise use one plus
the largest rank of an interior successor. At rank \(k\) the proof
consumes at most \(k+1\) bits before restarting. This length can
greatly exceed the depth reached by the recursive search before
it found a reusable proof. [StripBurstGraph](HP3D/StripBurstGraph.lean)
proves that these rules imply the BURST estimate for all words.
Restart uses the signed cut induction of L225.

### Reproduction

From HP3D with Python 3.13 and clang++ run

```sh
PYTHONPATH=. python3.13 Lean/tools/strip_burst.py .scratch/burst 2
cd Lean
LEAN_NUM_THREADS=2 lake build HP3D.StripBurstGraph
```

The first command generates the candidate outside the repository
index and checks it independently. The search uses the original
prices on the first pass. The next pass retains only the required
starting credits with a bare fallback and recomputes the costs of
restarting. The independent verifier uses no starting price file
or search recurrence. It reconstructs the row masks and payments
from the geometry checks, charges 01 directly, tests the history
consistency and checks the complete transfer to each child.

| Two-pass candidate | Count |
|---|---:|
| Distinct interior records | 553,948 |
| Stop references | 97,647 |
| Proposed row uses | 3,361,189 |
| Reconstructed demands | 63,838,309 |
| Immediate successor checks | 16,449,721 |
| Checks tight at the first passing witness | 2,167,798 |
| Search stack depth | 143 |
| Maximum prefix length after following all references | 10,465 |

The candidate text has SHA-256
`cf2375a5002b78ee3c6e24ee232e5343cdc7a87c754a2c827bfe13bea2ffeb15`.
A third pass produced 564,736 records and maximum prefix length
11,654. The independent replay also accepted that version and
rejected mutations reducing a payment, adding a self reference
or changing a supplying row. The shorter two-pass version is the
current target for kernel replay.

## L228. Kernel-checked ordinary rows and transitions

[StripBurstMasks](HP3D/StripBurstMasks.lean) interprets each 12-bit
digit of a path description for the two singleton requests. Prepend
zero to a shorter mask when the direct step is permitted, and prepend
one when both kinds of positive length are permitted. Induction on
the digit count proves that every resulting word has a zero-bonus
quote in the physical catalogue. The numerical mask of the word
places the first bit at the high end. A common terminal block of zero
bits may be suppressed in a table index. The lookup requires the
omitted bits to vanish, so the index never aliases an unsupported
word.

The [two tables](HP3D/StripBurstRows.lean) have 175 entries per side.
Every entry gives the physical row identifier, interior length,
prepaid meter difference, shift and mask set. A separate byte per
possible successor on the opposite side stores the crossing count
and a high bit if the exit must be positive. The reserved byte 255
cannot supply a transition. There are 61,250 ordered pairs in total.
The proofs [on shape data](HP3D/StripBurstData.lean) check each meter
and compare the bytes to the entrance coordinates and the actual
count of adjacent extra sites. Every permitted transition has a row
amount at most 384. [StripBurstBundle](HP3D/StripBurstBundle.lean)
proves both lookup rules for a checked book, and
[StripBurstBook](HP3D/StripBurstBook.lean) supplies that book.
The calculation checks all joins, including ones the two-pass proof
does not use.

After running the L227 command from HP3D, regenerate the data with
`python3.13 Lean/tools/strip_burst_data.py .scratch/burst/geometry`
and build HP3D.StripBurstBook from Lean with two threads. The data
generator supplies no proof assumptions. The remaining work for
offer 3 is to connect the records themselves to the verified book,
including both children, the root credits and all propagated demands.

## L229. Executable check of both edges

A node records its required history, its four-bit window, its height
and tickets consisting of an age, side, row index and raw fee.
[StripBurstHistory](HP3D/StripBurstHistory.lean) interprets an age as
the length of a suffix of that history. The history of a child must be
a suffix of the parent's history followed by the bit consumed. Thus
every nonempty pending suffix in the child ends in precisely that bit.
The parent needs the suffix without its last bit. Only a decrease of
the age by one has to be tested.

[StripBurstDeposit](HP3D/StripBurstDeposit.lean) obtains a physical
payment by lookup. [StripBurstTicket](HP3D/StripBurstTicket.lean)
checks all requests of one child against the parent. A zero-age
request needs a matching row with a checked interior, correct side,
legal exit and enough credit. [StripBurstRecord](HP3D/StripBurstRecord.lean)
also checks the windows, histories and strict height descent.
Stops are represented by height zero copies of the destination table.

[Sample.verified](HP3D/StripBurstSample.lean) verifies both transitions
of the first 128 postorder records in the kernel. This checks local
implications only. The 128 records contain 1,246 requests and tend
to be closer to stops than the rest of the graph. No extrapolation
from this sample enters the proof. For reproduction use L227 with
two rounds, then run
`python3.13 Lean/tools/strip_burst_sample.py .scratch/burst`
from HP3D and build HP3D.StripBurstSample in Lean.

## L230. Comparing many credits at once

[StripBurstLane](HP3D/StripBurstLane.lean) represents a vector of n
integers in base 2B, with B = 2^k. Each digit of a safe vector lies
between zero and B−1. The upper bit of each field is free. Repacking
the digits recovers the integer exactly, provided it fits in n fields.

For input vectors X and Y add the vector of constant B to X, then
subtract Y. [StripBurstHigh](HP3D/StripBurstHigh.lean) proves that
each result digit is B+x−y, between 1 and 2B−1. No borrow crosses
a boundary. Keeping just the top bits gives a vector H whose entries
are B where x ≥ y and zero elsewhere. Equality with the whole marker
therefore certifies all requested inequalities.

[StripBurstMax](HP3D/StripBurstMax.lean) subtracts H shifted right by
k from H itself. The shift takes each selected bit to the low bit
of its own field, so the difference is B−1 in selected fields and
zero elsewhere. Mask the bitwise difference of Y and X with this
vector and XOR it into Y. The result has exactly the maximum in
each field and still meets the safety bound. This also handles a
tie or a vector of length zero. These lemmas apply to every width
and length. They are preparation for checking the two children of
a node with one payment computation.

## L231. Backward transfer of pending requests

[StripBurstFill](HP3D/StripBurstFill.lean) fills fields from a geometric
sum computed by one exact division. Safety can be checked by testing
the vector size and intersecting it with the reserved high bits.
Adding two safe vectors always fits in the full radix. A test of
the reserved bits then suffices to certify that the sum is safe too.
[StripBurstWindow](HP3D/StripBurstWindow.lean) uses the same sum
to implement L230 and proves that dropping whole fields shifts their
indices exactly, with zeros replacing the discarded fields at the
other end.

Use 24 age blocks of 350 fields each, 175 per side. Each field has
21 bits including the reserved bit. In [StripBurstDebt](HP3D/StripBurstDebt.lean)
a digit v in age block a represents every raw request r satisfying

    v ≥ 524288     and     r + 786432 ≤ v + 1200a.

Thus, taking the larger digit covers both children, even if one or
both digits represent no requests. To move a request of positive
age back one position, drop the first block and add d+1200 to each
remaining digit, where d is the local 10 invoice. Its eight cases
give −1200 ≤ d ≤ 800. For a child request of age a+1 the new digit
continues to pass the threshold and covers r+d at age a. Values in
previously unused fields cause no assumption about emptiness.
Should any reach the threshold they too have to be paid.

[StripBurstPull](HP3D/StripBurstPull.lean) proves this for both
children with one shared parent. Merging in a safe vector of new
row requests preserves both implications. The kernel test at full
width checks the boundary at fields 8049 and 8050, the two endpoints
and the rejection of an overflowing sum. The immediate requests
in the first block still need the separate physical payment test.

## L232. Fresh payments and the local transfer theorem

[StripBurstSeed](HP3D/StripBurstSeed.lean) places a selected raw fee r
at the field for its row and full interior length. The range
−100000 ≤ r ≤ 100000 suffices for a live field at any of the 24
ages. Combine those single entries by bitwise OR. Each resulting
field is at least as large as every contributor, even if a key
occurs twice. An overestimate would make the parent harder to
supply. The final vector still has to pass the safety check.

For one deposit, [StripBurstRate](HP3D/StripBurstRate.lean) requires
a checked vector of 350 amounts v. A nonzero amount must have
the opposite side, a legal exit, and

    v ≤ 524288 + 200 (successor prepaid amount + crossing count).

All amounts are bounded by 600000. Add r−d+262144 throughout, where
d is the local 10 invoice. This stays below 2^20. Where v was zero
the result is strictly below 524288 and cannot pay a fresh request.
Otherwise the defining inequality for a claim of age zero gives
exactly the payment inequality in L229. The full row interior must
fit a suffix of the actual node history.

[StripBurstFunds](HP3D/StripBurstFunds.lean) combines the resulting
bids by taking their field maxima, starting at 524287 everywhere.
A live request is always backed by a deposit from one of the two
merged bids. Its witness remains available because the combined
seed preserves every contributor. Finally compare against the first
350 fields of the combined child vector. This proves both immediate
payment conditions.

[Bid.transfer](HP3D/StripBurstTransfer.lean) joins that result to
L231. Given the book, backed bids, suffix checks and valid child
vectors, the executable arithmetic tests imply a valid parent
and both physical supply implications. This is a local theorem.
The rate data and all graph records still need concrete kernel
checks.

## L233. Payment tables and history tests

[StripBurstTariff](HP3D/StripBurstTariff.lean) gives both payment
vectors of each of the 350 source rows. Each vector has a field for
every oriented target, including zero entries for the source side.
The kernel checks all 245,000 fields in 14 portions of 25 rows.
[StripBurstPrices](HP3D/StripBurstPrices.lean) checks safety and
the cap, and bounds every positive payment by its legal join in
L228. [StripBurstChart](HP3D/StripBurstChart.lean) checks the
interior length and mask data carried by the short lookup. The
lookup is a binary decision tree, verified at every in-range key.

For reproduction run
`python3.13 Lean/tools/strip_burst_prices.py .scratch/burst/geometry`
after L227 and build HP3D.StripBurstTariff. All the emitted numbers
are candidates. The proof does not require the generator to be
correct.

[StripBurstPast](HP3D/StripBurstPast.lean) interprets a pair of
integers as a word of specified length with the low bits of the
second integer, first symbol at the high end. The code of a suffix
of length n is the whole code modulo 2^n. At fixed length, equal
codes imply equal words, including leading zeros.
[StripBurstMatch](HP3D/StripBurstMatch.lean) applies this fact to the
child's history after consuming a symbol and to a source row's
interior mask. The next task is to decode the chosen deposits of
each node and apply the packed transfer to the graph.

## L234. Replaying a dense block

[StripBurstBatch](HP3D/StripBurstBatch.lean) reads each 25-bit
deposit as a nine-bit row index and a signed fee biased by 32768.
Indices outside the book fail. Each accepted deposit checks its
interior and contributes one bid, with correctness by L232 and
L233. [StripBurstNode](HP3D/StripBurstNode.lean) verifies both
windows, histories and transfers before adding a parent.

[StripBurstRun](HP3D/StripBurstRun.lean) uses two backward indices
into the list of previously available records. An instruction is
one integer with two 16-bit references, a 32-bit frame, a nine-bit
count and the deposit stream, low bits first. The frame stores the
four-bit window followed by the five-bit history length and 23
history bits. The induction on instructions preserves any property
that holds for the inputs and passes from two children to a valid
parent on checked edges. [StripBurstExpand](HP3D/StripBurstExpand.lean)
expands a sparse input from 14-bit field indices and 20-bit values.
Every expanded vector is independently tested for safety.

[StripBurstTrial](HP3D/StripBurstTrial.lean) checks records 494592
through 495103, zero based. This aligned 512-record block has 6,205
selected deposits, the most in the two-pass candidate among full
aligned blocks of that size. Its 298 distinct external inputs include
21,784 listed requests before combining equal keys. This is a
conditional result about those inputs. The theorem also rejects
three mutations to the first instruction, a nonexisting reference,
a flipped window bit and a row number of 511.

Rebuild the independent verifier using L227 with the updated source.
Run `python3.13 Lean/tools/strip_burst_trial.py .scratch/burst` from
HP3D and build HP3D.StripBurstTrial in Lean. The optional last
argument of check_strip_burst now selects which interior records
to dump in full. This affects only the diagnostic output.

The first 1,024 records took 6.1 seconds in a local Lean test,
with 759 deposits. Block 360448 took 9.8 seconds with 3,164 deposits
and the dense block took 14.6 seconds. The latter used about 4.8 GB
peak resident memory. These tests exclude the global composition
and export checks. In particular, summaries read by a later block
still need to cover the corresponding verified records. At 512
instructions per block there are 1,082 blocks and 87,253 distinct
interior records used from another block, before including returns
to the 256 start tables.

## L235. Connecting separate continuations

[StripBurstForest](HP3D/StripBurstForest.lean) takes the union of
all closed systems for a fixed set of restart offers. This union
is closed since each witness supplies its own two children.
Conversely, a menu with valid edges into the union belongs to it.
Indeed the system of all such menus contains the union and is
itself closed. Adding credit to a menu preserves its outgoing
edges, hence also its membership.

[StripBurstPlayed](HP3D/StripBurstPlayed.lean) distinguishes a
menu in this union from one that may use a restart. Two children
of the latter kind produce a parent of the former kind. Take the
larger of their two rank bounds. The inequalities on both actual
descents remain strict. A stop places no constraint on this bound.
Thus individual blocks need no common height assigned in advance.

[StripBurstProduced](HP3D/StripBurstProduced.lean) proves that a
successful instruction stream prepends exactly one genuine fork per
instruction to its input list. Restrict exports to this new prefix.
This restriction prevents the proof from returning a restart
assumption as a paid root. [StripBurstReport](HP3D/StripBurstReport.lean)
compares an export to its freshly computed result. It requires the
same window and history, a safe export vector and domination of the
result by the maximum of the export and a constant 524287. A live
field exceeds this constant, so the export covers every live demand.
Enriching the menu as above preserves the verified fork.

## L236. A single chain of block obligations

The [bank](HP3D/StripBurstStore.lean) has 1,083 groups. Group zero
contains 256 terminal records. Groups 1 to 1,082 contain genuine
outputs selected from each successive block. There are 87,509
interior exports including all roots. Across all groups the stored
sparse descriptions have 5,581,600 fields. Every reference in
[StripBurstBank](HP3D/StripBurstBank.lean) names a strictly earlier
group and an existing position within it. A link proves all the
exports of one group from the usability of preceding groups.
[StripBurstLinks](HP3D/StripBurstLinks.lean) combines neighboring
intervals of links and proves their implications by strong induction.

A restart offer at a four-flag window is the physical credit menu
of a corresponding terminal evaluated on the empty history.
[StripBurstEntrance](HP3D/StripBurstEntrance.lean) bounds each credit
above by 1,048,576 using the field bound and nonnegative prepaid
amount. A field of at least 700,000 at a bare row covers raw credit
−90,000, and that row's prepaid amount is eight. Even after the
flag adjustment this gives physical credit at least −1,048,576.
[StripBurstStarts](HP3D/StripBurstStarts.lean) uses a single bare
offer with credit zero for every shorter window.

[StripBurstRoots](HP3D/StripBurstRoots.lean) requires a genuine
output for each terminal in a group of positive index, checks
the frame and verifies that the terminal covers that output. By
enrichment every terminal thus has its own genuine fork. The
histories are empty, so no nonempty suffix can be requested.
Taking the maximum of the finitely many heights supplies the
uniform bound in [StripBurstFinish](HP3D/StripBurstFinish.lean).

[StripBurstRestart](HP3D/StripBurstRestart.lean) checks all restart
conditions on the actual bank in the kernel. The remaining hypothesis
of Witness.sufficient is exactly the interval of links 1 through
1,082. The [pilot](HP3D/StripBurstPilot.lean) proves links 1 and
967, including their exports. These are the first and densest full
blocks. Their success does not imply the other links.

After L227 with two passes, regenerate the bank and pilot with
`python3.13 Lean/tools/strip_burst_bank.py .scratch/burst`.
Build HP3D.StripBurstRestart and HP3D.StripBurstPilot from Lean.
The optional flag `--ranges` also writes all the remaining candidate
link modules and their assembly, targeting HP3D.StripBurstPaid.
Two import chains allow the kernel to check the blocks from opposite
ends. Each range has at most six blocks. Lake preserves the completed
modules across restarts. An interrupted run can be resumed with
`LEAN_NUM_THREADS=2 lake build HP3D.StripBurstPaid` from Lean.
See STATUS for the audited portion so far.

## L237. First two collections of linked modules

Theorems span0 through span6 in [Range6](HP3D/StripBurstRange6.lean)
and its imports certify blocks 1–42. Theorems span175 through span180
in [Range175](HP3D/StripBurstRange175.lean) and its imports certify
blocks 1051–1082. Add the already checked link 967 once. The resulting
75 distinct links cover 38,364 instructions, 172,933 individual
deposits and 7,813 exported summaries. Each link is a kernel proof of
the conditional statement in L236. Only the continuous initial interval
can yet be deduced from the group zero assumptions alone.

To check these two collections with the committed files, build
HP3D.StripBurstRange6 and HP3D.StripBurstRange175 in Lean. Producing
new ranges from the generator is only needed to continue the replay.

## L239. Extending the two linked intervals

[Range17](HP3D/StripBurstRange17.lean) and its imports finish the
prefix through block 108. [Range166](HP3D/StripBurstRange166.lean)
and its imports cover the suffix starting at block 997. Add block
967 from the pilot. These are 195 distinct links, checking 99,804
instructions, 481,260 proposed deposits and 18,697 exports. Applying
the composition theorem at each shared endpoint joins adjacent
intervals without reusing any hypothesis from a later block.
Blocks 109–966 and 968–996 still separate the verified intervals.

Build HP3D.StripBurstRange17 and HP3D.StripBurstRange166 with the
committed sources to reproduce these two checks. The full replay
continues to use the L236 generation instructions.

## L243. Passing the pilot interval

[Range28](HP3D/StripBurstRange28.lean) finishes blocks 1–174.
[Range157](HP3D/StripBurstRange157.lean) and its imports cover
943–1082. The proof for 967 already supplied by the pilot is
used in Range161 and counted just once. These 314 distinct
links cover 160,732 instructions, 834,338 deposits and 27,947
exports. The remaining open interval at this checkpoint is
175–942. Each end has the same conditional link specification
as in L236. Rebuild HP3D.StripBurstRange28 and
HP3D.StripBurstRange157 from Lean to check the two intervals.

## L246. Through block 240 and back to block 883

The verified intervals are now 1–240 and 883–1082. The 440 links
contain 225,244 instructions, 1,241,001 deposits and 38,828
exports. The 642 links between them still need checking. As in
L236, every later interval proves an implication from usable
earlier summaries. This does not presume that its earlier
summaries have already been proved usable. Build
[HP3D.StripBurstRange39](HP3D/StripBurstRange39.lean) and
[HP3D.StripBurstRange147](HP3D/StripBurstRange147.lean)
to reproduce this checkpoint.

## L249. More than half of the links

[Range48](HP3D/StripBurstRange48.lean) reaches block 294.
[Range137](HP3D/StripBurstRange137.lean) reaches back to block
823. The 554 links thus far check 283,612 instructions, 1,620,766
deposits and 47,626 exports. The 528 remaining links are exactly
blocks 295–822. Until the two intervals meet, the conclusions in
the upper interval depend on still unverified earlier summaries.
Rebuild both named modules from Lean to reproduce this stage.

## L250. Exact grouped lookup for BURST

[StripBurstPages](HP3D/StripBurstPages.lean) instantiates the
sixteen-position lookup lemma of [L248](FLEX.md) in the BURST
verifier. Induction on the number of earlier records gives
identical inputs. Induction over the commands gives identical
output lists, including failure on both sides in the same cases.
The lookup lemma on each exported record then gives equality
of the complete Boolean checks.

The generator uses this theorem for Range51 through Range134.
The symbols and the proof obligations for the individual links
are unchanged. [Range51](HP3D/StripBurstRange51.lean) and
[Range134](HP3D/StripBurstRange134.lean) are the two first
uses on the actual data. With their imports they cover blocks
1–312 and 805–1082. The 590 links account for 302,044
instructions, 1,739,789 deposits and 50,079 exports. The open
interval at this checkpoint is 313–804.

## L253. Extending the proof to 698 links

[Range60](HP3D/StripBurstRange60.lean) and
[Range125](HP3D/StripBurstRange125.lean) now give intervals
1–366 and 751–1,082 by the span composition lemma. These
include the pilot once. They cover 357,340 instructions,
2,083,794 deposits and 57,935 exports. Blocks 367–750 remain.
Build both range modules from Lean to check the two intervals.

## L254. A further 96 links

[Range68](HP3D/StripBurstRange68.lean) gives blocks 1–414
and [Range117](HP3D/StripBurstRange117.lean) gives 703–1,082.
By interval composition these account for 794 links, 406,492
instructions, 2,371,864 deposits and 65,458 exports. This leaves
415–702. Rebuild both modules to check these intervals.

## L255. 890 links

[Range76](HP3D/StripBurstRange76.lean) and
[Range109](HP3D/StripBurstRange109.lean) give the two intervals
1–462 and 655–1,082, with 455,644 instructions, 2,659,571
deposits and 72,872 exports. Only blocks 463–654 remain.
Rebuild these two modules in Lean to check both intervals.

## L256. 974 links

[Range83](HP3D/StripBurstRange83.lean) and
[Range102](HP3D/StripBurstRange102.lean) give 1–504 and
613–1,082 by composition. These intervals cover 498,652
instructions, 2,957,154 deposits and 79,009 exports. Blocks
505–612 remain. Build the two range modules to replay.

## L258. 36 links left

[Range89](HP3D/StripBurstRange89.lean) completes the first
chain through block 540. [Range96](HP3D/StripBurstRange96.lean)
gives blocks 577–1,082. The 1,046 links cover 535,516
instructions, 3,224,549 deposits and 84,664 exports. Rebuild
both modules to check these intervals. The remaining links
are 541–576.

## L259. Payment for every finite flag word and an actual fold

[Range89](HP3D/StripBurstRange89.lean) completes 1–540 and
[Range90](HP3D/StripBurstRange90.lean) completes 541–1,082.
The [assembly](HP3D/StripBurstPaid.lean) appends the consecutive
intervals in increasing order. The common endpoint is 541 in
half-open notation. There is no gap, no duplicated block and no
free input at the join. Together the 1,082 links check 553,948
instructions, 3,361,189 deposits and 87,509 exported records.

Strong induction in the bank order discharges every hypothesis
about earlier records, starting with the terminal menus. Each
root now has a genuine fork before any restart. The 256 checked
returns and coverage of the initial windows give the uniform
extension bound of L236. Applying Witness.sufficient gives
**Affine.Paid 3** with no remaining hypotheses.

### Finite score consequence

Let a be any finite list of nonnegative gap sizes. Its word has
one H for each entry followed by that many P residues. Put n equal
to the length of a and G, R, T equal to the numbers of occurrences
of 1, 01 and 111 in its positive-gap flags. Count overlaps. There
are constants D and C independent of the input such that a valid
FCC fold of this word with at most (D+1)n straight runs has score S
satisfying

    742n − 1570G + 1340R + 1530T ≤ 200S + C.

Indeed let A denote the left side. By the payment theorem there
are fixed D and K and, for each word, a strip income v with

    200n − 200G + A ≤ 100v + K.

There is no rounding term since the denominator is 200. Lift the
strip to the actual gaps. The physical construction of StripValue
and maximization over the allowed run budget give

    v + 2G ≤ 2S + 2n + 2226 + 212D.

Multiply this inequality by 100 and add. Take C equal to
222600 + 21200D + K. The maximum is attained, and the score
is that of the walk of the attaining path. This gives the
[finite fold lemma](HP3D/StripFiniteOffer.lean), including
the empty list. It does not rely on passing to a limit.

[Burst.Witness.finite_fold and Packed.after_burst](HP3D/StripFlexAfterBurst.lean)
instantiate the estimate and discharge the BURST input of
Packed.finish. The seven remaining graph proofs suffice for
the all-length approximation theorem. The additive error above
belongs to this one estimate. The final comparison still has
no additive error.

Build HP3D.StripFlexAfterBurst from Lean with two threads.
The committed numerical data suffice to replay every step.
For independent regeneration see L227, L236 and L250.

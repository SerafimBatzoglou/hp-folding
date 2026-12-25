# Additional moves for the seven other strip estimates

## L238. Crossing rows and local prices

The seven estimates outside BURST are STEEP, base PLAIN and affine
offers 5, 6, 7, 19, 20. [StripFlexPrice](HP3D/StripFlexPrice.lean)
defines their local prices d. For each of the 32 windows xyzab
with first two bits x,y, it verifies the exact identity

    physical charge = d + 200 + shift · (y−x).

For the two basic charges the shift is zero. For the five affine
offers in order it is −300, −112, −240, −238, −958. This changes
the count of 01 to the count of 10. Unlike the ordinary BURST price,
two of these prices depend on the fifth flag. The check includes
both continuations, and bounds every d between −1200 and 900.

### Interfaces

Use an ordinary row i as the label for several actual rows. An
actual row may accept an incoming payment to i if it starts at the
same coordinate, contains all the extra sites of i at the entrance,
and is in the original physical catalogue. At the other end allow a
possibly different label j. The actual row must end at j's coordinate,
be at least as tall as j, and contain the extra sites of j selected by
the interior counting mask, translated up by the height difference and
still inside the mask.

For each contact direction, translation sends the support of the old
overlap injectively into the support of the new one. In the linear
encoding the translation adds 429 per level to both indices, leaving
the displacement unchanged. The new destination is at least as large
after the same shift. Truncating each count at 48 preserves the
inequality. [StripFlexAcross](HP3D/StripFlexAcross.lean) proves
the translation statement. [StripFlexEnds](HP3D/StripFlexEnds.lean)
uses it to preserve the crossing credit and the exit test. For an
exit advertised as positive the actual exit must differ from a
singleton zero.

### The payment

Put m(i) equal to the meter of i minus its H count, as in
[BURST](BURST.md). Interpret a label i at suffix u and raw fee r
as credit

    r − 200 (m(i) + |u|) − shift · x

for every admissible actual entrance at i. A move from label i to
exit label j consumes ux. For extra payment D it has to exhibit
the physical interior and exit and pay at least

    m(i) + |u| + 1 + D

before crossing into the next row. The interior has length at most
27, the exit has length from 1 to 28, and this first payment is
at most 640. A legal crossing of value v adds at most 384.
[StripFlexMove](HP3D/StripFlexMove.lean) constructs the corresponding
ordinary chain with cap 1024. Its exit uses only the plain payment,
so it remains available for the dense insertion argument.

To deliver raw credit s at a fresh label k it now suffices that

    s + d ≤ r + 200 (m(k) + D + v).

Substitution of the two physical credits and the exact charge
cancels the shift and all length terms. On a waiting step, just
s + d ≤ r suffices. [StripFlexSettlement](HP3D/StripFlexSettlement.lean)
gives both implications with any exit parameter of at least 27.
A pending label may therefore keep several possible rows open.

### The 44 concrete crossing paths

[StripFlexCrossing](HP3D/StripFlexCrossing.lean) tests both outer
interfaces of a three-level path, the length, allowed masks and
meter, and the difference of prepaid amounts between the actual
path and its entrance row. This difference is the extra payment
D above. With one flag as exit all interior flags are read literally.
[StripFlexTriples](HP3D/StripFlexTriples.lean) checks every one of
the 44 paths against the physical book in the kernel.

After the two-pass generation in BURST, run
`python3.13 Lean/tools/strip_flex_cross.py .scratch/burst/geometry`
from HP3D and build HP3D.StripFlexTriples from Lean. Independently
run `PYTHONPATH=. python3.13 Lean/tools/check_strip_flex.py`.
The latter reads the emitted triples, reconstructs their payments
and masks from the physical rows and checks the original search
menu. The 19,408 masks give 17,455 distinct moves after retaining
the best payment per key. It checked 19,272 interfaces and rejected
changes to a gain, an exit label and an interior mask.

These are local results. The remaining estimates need the other
kinds of row, a verified search certificate, and global composition.

## L240. Compressed interiors

A compressed flag 0 denotes the singleton block 0. A compressed
flag 1 can denote any nonempty block except the singleton 0.
Concatenating such choices defines a relation between the accepted
word c and the input f. Write h for the number of ones.

### Arbitrary expansions

[StripFlexStretch](HP3D/StripFlexStretch.lean) proves that any
typed path accepting c offers a payment v on f with

    |f| + h(c) ≤ |c| + h(f) + v,     v ≤ 4 |f|.

Indeed a singleton costs zero and changes neither quantity. On
a longer block w, a positive arc is still permitted and pays at
least |w| − h(w). For the upper bound a two-flag block can earn
up to seven, since each premium field has three bits. Longer
blocks receive just the plain payment. Summing over blocks proves
the claim. [StripFlexInterior](HP3D/StripFlexInterior.lean) lifts
the exact mask test to a typed path and applies this argument.

With a single final flag the meter is base + |c| + 1. Substituting
the inequality yields net gain D = h(c) − h(f). This covers
expanding several positive gaps at once, including a long gap
made up entirely of zeros. The gain can be negative.

### Paying one skipped H more accurately

For c = l 1 r, replace the indicated bit by yz. The digit is
the block of twelve bits of the path description d starting
at bit 12|l|, counting from the least significant bit.
[StripFlexExpand](HP3D/StripFlexExpand.lean) inducts over l.
The singleton steps earn zero, while yz uses exactly the
digit that allowed 1. All four pairs have length at least two
and may use that digit. The bid is the greater of the plain
payment and the endpoint payment for yz. The net gain is this
bid minus one for the extra input position.

[StripFlexDirectory](HP3D/StripFlexDirectory.lean) checks each
ordered list of terms against a shared table. One 169-bit slot
contains a 13-bit mask followed by up to thirteen twelve-bit
digits. The check compares the entire description to the physical
entry, checks membership of the mask among its allowed words,
and checks that the lengths of the two tables agree. It gives
a lookup theorem by induction on the list. [StripFlexSlots](HP3D/StripFlexSlots.lean)
checks both phases of the first 113 rows against these same
14,545 slots in the kernel.

[StripFlexWord](HP3D/StripFlexWord.lean) and
[StripFlexPair](HP3D/StripFlexPair.lean) prove the executable
test. For i bits before the pair and j after it, discard the
last j bits of the history number, read its next two low bits,
then retain i bits. Reassemble the masked prefix, a 1 and the
j-bit suffix. The test requires the original history to have
length at least i + j + 2, even when leading bits are zero.
Matching the selected slot proves that the reconstructed mask
is accepted and the resulting bid belongs to that very path.

### Exits and checks

[StripFlexConsume](HP3D/StripFlexConsume.lean) also covers
a skipped H on the exit. A pair yz there earns the plain cost
minus one. For all these moves the meter is at most 384 + 24,
the internal bid at most 4 times 27 and the exit at most 28,
within the cap 640. [StripFlexUsual](HP3D/StripFlexUsual.lean)
checks the base bound on all 350 shapes and proves the numerical
history tests for ordinary steps, doubled exits and crossings.

From HP3D, regenerate with
`PYTHONPATH=. python3.13 Lean/tools/strip_flex_slots.py`.
Build HP3D.StripFlexSlots and HP3D.StripFlexUsual from Lean.
For an independent check run
`PYTHONPATH=. python3.13 Lean/tools/check_strip_flex_slots.py`.
It reconstructs every accepted mask from the serialized blocks,
reverses the order for the original catalogue, and checks every
pair against endpoint_credits.txt. The 47,658 positive positions
give 190,632 payments, 77,363 above the plain payment. Corrupting
a mask, a mode or a positive-arc payment was detected separately.

These results concern local moves. The seven estimates require
global payment certificates. In particular the arbitrary expansion
theorem still needs a numerical choice of blocks for use in replay.

## L241. Blocks and the two child prices

[StripFlexCuts](HP3D/StripFlexCuts.lean) uses a binary mask on
adjacencies of an n-bit history suffix. Read it from right to left,
with bit zero governing the leftmost adjacency. At an unmarked
position prepend a singleton. At a marked position merge the
current flag with the first block of the remaining suffix and
put a 1 in the compressed word. At the end of the suffix there
is only a singleton. The merged block has at least two flags,
so it qualifies as a positive expansion. This proves the
stretching relation for every mask, even when the last marked
position has no successor. A check of the compressed word against
the shape then suffices for the gain in L240.

### Adjust both children before the comparison

[StripFlexLedger](HP3D/StripFlexLedger.lean) retains the 21-bit
encoding of BURST with 28 ages instead of 24. The new bound
accommodates 27 interior flags before the last flag. A field w
at age a admits raw fee r when

    w ≥ 524288    and    r + 786432 ≤ w + 1200a.

There are 350 oriented labels per age. For each child add its
own d + 1200 to all 9,800 fields. This is nonnegative by L238.
Check that no field reaches the reserved top bit, then take
fieldwise maxima. If both prices agree, merge first and add
just once. [StripFlexAlign](HP3D/StripFlexAlign.lean) proves
both versions cover fee r + d + 1200 for every original demand r
of the respective child. An extra demand created by increasing
a previously inactive field can only strengthen the test.

Shifting this maximum down one age block therefore requests
r + d at age a for every requested r at age a + 1. The offset
1200 cancels exactly. At age zero compare the adjusted demand
against all proposed moves with reference price −1200. For
a move with extra gain D the original fee is stored at the
entrance. Use the last row's rate table with fee increased by
200D when paying the next row. The immediate inequality is

    r + d + 1200 − 1200 ≤ fee + 200(D + m(next) + crossing).

It is the L238 condition. [StripFlexOffer](HP3D/StripFlexOffer.lean)
checks this implication using the physical join and the
previously verified rates. [StripFlexBacking](HP3D/StripFlexBacking.lean)
proves the property under combining bids. A maximum payment
always comes from one of the two offers. Their stored demands
are combined by bitwise OR followed by the field safety check,
so even a duplicate key cannot understate a required fee.

[StripFlexAdvance](HP3D/StripFlexAdvance.lean) uses suffix
agreement to identify the consumed flag on a waiting step.
[StripFlexFork](HP3D/StripFlexFork.lean) checks the two outgoing
windows and concludes both physical transfer premises of L238
from the same parent.

### Tests

Build HP3D.StripFlexTrial from Lean. [The test](HP3D/StripFlexTrial.lean)
uses the actual bare-row tariff, a deposit of zero and a second
request waiting at age three on label 174. The fresh payment
limits for the false and true continuations are 1158 and 1083
for plan 6, 1292 and 1125 for plan 19, and 1155 for both in PLAIN.
The kernel checks acceptance, the exact waiting and deposited
fields, and rejection of each one-unit increase separately.
It also rejects a bad window and overflow in both paths of the
alignment check. The result remains local until the bid streams
and the full graphs are checked.

## L242. Reading the proof stream

The lowest nine bits of each record select its type. The next
sixteen hold the fee with bias 32768. For any extended record the
next nine bits give the oriented ordinary label, numbered 0–349.
[StripFlexSale](HP3D/StripFlexSale.lean) limits the gain to the
interval [−128,128] and the interior to 27 flags. Thus both
the fee and the fee plus 200 times the gain lie within the safe
payment interval. [StripFlexDecode](HP3D/StripFlexDecode.lean)
and [StripFlexTriple](HP3D/StripFlexTriple.lean) verify each
record independently.

| Selector | Extra data after the fee | Total bits |
|---|---|---:|
| 0–349 | None, the selector itself is the ordinary label | 25 |
| 350–393 | None, subtract 350 to select one of 44 crossings | 25 |
| 394 | Ordinary label for a doubled exit | 34 |
| 395 | Ordinary label, 11-bit slot, 4-bit position | 49 |
| 396 | Ordinary label, 5-bit length, 27-bit cut mask | 66 |

For crossings only the selector and fee come from the search.
The physical table determines the two outer labels, orientation,
length, mask and gain. The same-side orientation index plus the
last label selects the previously verified table of payments to
the opposite side. Invalid selectors or failed checks reject the
stream. By induction on the requested record count,
[StripFlexStream](HP3D/StripFlexStream.lean) proves that a
successful parse combines only backed offers. Unread high bits
make no contribution.

### Testing one of every kind

Build HP3D.StripFlexReplay in Lean. On a history of ten zeros,
exit zero and fee zero, the test checks exact gains of 0, 1, 2,
2 and 21 on an ordinary bare row, a doubled exit, an interior
pair, two double blocks and the first crossing, respectively.
It also reads all five consecutively and checks the maximum.
The kernel rejects an unknown selector, an invalid oriented label,
a changed cut, a shortened history, a changed slot and a changed
pair position. The last two changes are inside the mixed stream.

### Why a computed record is a genuine fork

[StripFlexHeight](HP3D/StripFlexHeight.lean) attaches a finite
depth bound to a usable record. At every greater or equal depth,
with exit allowance at least 27, its physical requests supply
a covering tree with the past flag true. A newly computed record
has the stronger property for either past flag and any enlargement
of its requests. Indeed use one more than the larger child bound.
At any sufficient depth consume one flag and invoke the two child
trees at the remaining depth. The common bid proves each required
transfer by L238 and L241.

[StripFlexRun](HP3D/StripFlexRun.lean) reads two 16-bit backward
references, four lookahead flags, a five-bit history length,
27 history bits, an eleven-bit deposit count and the stream.
Each accepted instruction prepends one genuine fork to the list
of usable records. Induction proves that at completion the first
as many entries as instructions are all genuine forks. This
restriction prevents an unspent input credit from serving as
its own proof of a restart. Build HP3D.StripFlexRun for the
general result. The remaining work includes checking the actual
collections of records and their restart conditions.

## L244. From a bank of summaries to the approximation theorem

A summary stores the frame and a sparse list of fee fields.
[StripFlexReport](HP3D/StripFlexReport.lean) checks the full width,
requires equality of frames and compares its reconstructed fields
with those of a genuine fork. For this comparison only, raise
missing or tiny summary fields to 524287, one less than the active
threshold. Then every active request is preserved at its original
age and label. The genuine fork accepts any such enlargement.

[StripFlexBank](HP3D/StripFlexBank.lean) reads a block number in
twenty bits and a position in twelve bits. References must be to
strictly earlier blocks. By L242 every output selected from the
computed part is genuine, so every successful summary can be used
again. [StripFlexLinks](HP3D/StripFlexLinks.lean) concatenates
intervals of these implications. Strong induction makes every
summary in a positive block genuine once block zero is usable.

### Restart and termination

Block zero lists the possible starting credits. Each must have
empty history, safe fields and at least one bare field of at least
700000. [StripFlexEntry](HP3D/StripFlexEntry.lean) checks there
is a bare row on either side with prepaid amount 8. Its raw credit
can be taken as −90000, since −90000 + 786432 ≤ 700000. After
conversion the credit is at least −1048576. Every starting credit
is at most 1048576 by the field bound, nonnegative prepaid amount
and the price shift of magnitude at most 1000.

[StripFlexStarts](HP3D/StripFlexStarts.lean) asks for a start at
each four-bit window and adds one bare choice for shorter windows.
Every block-zero entry is usable after a flag has been consumed,
since it is a legal stop. Now apply the positive-block induction.
[StripFlexRoots](HP3D/StripFlexRoots.lean) requires each starting
entry to dominate a genuine fork from a positive block. Thus it
is also genuine. The argument uses the weaker property for the
initial induction, so it cannot justify an immediate return to an
unchanged starting state.

[StripFlexCertified](HP3D/StripFlexCertified.lean) shows that
all requests at an empty history have empty pending suffix.
Take the maximum k of the finitely many depth bounds. Every root
starts a covering tree before any flag has been consumed, at depth
k and with exit allowance max(27,k). This proves Train.Certified.

[StripFlexTarget](HP3D/StripFlexTarget.lean) applies that result
to STEEP, base PLAIN, 5, 6, 7, 19 and 20. The first two use
the verified basic strip schedules and the last five use the
affine invoices with denominator 200. With BURST this meets the
hypotheses of the comparison through G and implies ThreeQuarters.
Build HP3D.StripFlexTarget from Lean to reproduce the implication.
The proof is conditional on all seven numerical certificates and
the BURST estimate. A successful search alone discharges none of
these premises.

## L245. Two complete candidates and a separate physical replay

Start with sixteen windows in each orientation and eight guesses
for the price vector in each case. For every branch of a prefix,
keep the best attainable amounts at each of the 350 labels. A
payment is allowed to stop at the next flag if it covers an entire
starting vector for the new window. Otherwise recurse on that
flag. On return, retain only the demands actually used, replacing
simultaneous demands at the same age and label by their maximum.
Compute the shortest history that retains all these moves and both
children. The same proof can serve another branch ending with that
history and window if all its demands can be met there.

This is a search heuristic. The order of eviction from the cache,
which prices initially looked promising and the apparent depth of
the search play no role in validation. After each root, lower
its prices to its actual demands, retaining a bare fallback of
at least −20000. Repeat the search once with these new prices.
The output order requires a strictly earlier instruction or a
starting credit for each child. The two actual graph heights below
are much larger than the recursive search depths of 123 and 121.

| Two passes | Offer 7 | Offer 19 |
|---|---:|---:|
| Roots | 256 | 256 |
| Instructions | 325,876 | 569,195 |
| Height | 5,276 | 6,098 |
| Stops | 60,244 | 107,911 |
| Deposits | 1,197,568 | 2,049,473 |
| Distinct demands summed over records | 19,301,367 | 33,248,705 |
| Fresh transfers | 5,259,726 | 9,850,675 |
| Waiting transfers | 19,954,816 | 34,824,038 |

[The producer](tools/strip_flex.cpp) uses a precomputed move menu.
[The second checker](tools/check_strip_flex.cpp) reads the proofs
without that menu, reconstructs the physical costs, checks the
transfers, and exports only the summaries required across block
boundaries. For each of the two graphs it rejected a self-loop,
an unknown selector, an insufficient deposit and an incomplete
root list. Regenerating offer 7 reproduced both binary files
byte for byte. These are checks outside the trusted proof.

From HP3D, for q equal to 7 or 19, use a scratch directory per q.

```sh
q=7
dir=".scratch/verify$q"
PYTHONPATH=. OPENBLAS_NUM_THREADS=1 python3.13 Lean/tools/strip_flex.py "$dir" "$q" 2
python3.13 Lean/tools/strip_flex_bank.py "$dir/proof" "$dir/tags" --ranges
```

The first command with Python checks the expected digest and runs
the independent replay and mutation tests. The second emits the
Lean modules, including all intervals for that offer. Run in a
fresh checkout to avoid rewriting files under a running build.
The kernel must still check the starts, restarts and every block
through the corresponding StripFlex7Paid or StripFlex19Paid target.

## L247. Starts, restarts and two kernel-checked blocks of offer 7

The two-pass data for offer 7 split into 637 blocks of at most
512 instructions. The [store](HP3D/StripFlex7Store.lean) and its
sixteen imported tables contain 62,552 summaries, including the
256 starting entries, with 1,978,725 nonzero fee fields.

[Restart](HP3D/StripFlex7Restart.lean) checks all initial credits,
coverage of the sixteen windows, and every transfer from an entry
to its proposed positive-block root. Thus by L244 it suffices
to prove the links for the half-open interval [1,638). The
[pilot](HP3D/StripFlex7Pilot.lean) proves block 1 and block 541,
the one with most deposits. Together they check 1,024 instructions,
3,885 deposits and 340 exports. The second link is conditional
on its earlier inputs. Neither this check nor the root matches
alone give a complete estimate.

Build HP3D.StripFlex7Pilot and HP3D.StripFlex7Restart in Lean.
The range generator now imports StripFlexLinks at the first
interval to supply the composition theorem.

## L248. Exact lookup in groups of sixteen

[StripFlexPages](HP3D/StripFlexPages.lean) preserves the Boolean
answer of the original block verifier, including on malformed
inputs. Looking up position i after skipping a groups of sixteen
returns exactly the original option at 16a+i. Induction on a
uses the index identity for list drop, with no length assumption.
Take i equal to the remainder and a equal to the quotient. Apply
this to the lookups during loading, replay and export. Induction
on the number of inputs and on the instruction list now gives
equality of the whole functions. In particular L244 applies as
written. The new proof of a link still uses kernel reduction.

On this machine the original and grouped checks of block 1 took
10.7 and 5.7 seconds, respectively. Block 541 took 30.2 and 16.9
seconds. These are individual measurements under concurrent load.
To repeat them, import HP3D.StripFlex7Pilot and HP3D.StripFlexPages.
For each of the two pilot declarations, time a fresh example
proving that Packed.block returns true with the given arguments,
and another with Packed.Pages.verify, both by decide +kernel.

[Range6](HP3D/StripFlex7Range6.lean) now covers the first 42
blocks by composition. With the second pilot block that makes
43 links, 22,016 instructions, 52,676 deposits and 6,937 exports.
The generator preserves the first eight ranges of offer 7 and
uses the new equivalent check from Range8 on. Future plans can
use it from their first block.

### Additional candidates

For these two graphs use the L245 commands with q equal to 5 or
6 and one pass instead of two. Neither graph is yet certified in
Lean. Both passed physical replay, including every opening.

| One pass | Offer 5 | Offer 6 |
|---|---:|---:|
| Instructions | 5,602,150 | 4,381,315 |
| Graph height | 28,411 | 14,421 |
| Restarts | 738,427 | 795,938 |
| Deposits | 26,737,759 | 16,067,963 |
| Total demands | 457,514,434 | 213,158,959 |
| Fresh transfers | 130,414,060 | 94,004,990 |
| Waiting transfers | 479,673,754 | 223,711,941 |

On offer 5, cutting only the first deposit at the opening fork
did not spoil the payment. The other deposit could still cover
it. The insufficient-payment test now lowers **every** deposit at
that fork. With that correction both graphs reject all four
mutations. This also suggests pruning redundant bids in future
searches.

## L250. Offer 7 through block 78

[Range12](HP3D/StripFlex7Range12.lean) joins the prefix
1–78 using the original check through block 48 and the
equivalent grouped check thereafter. With pilot block 541
this gives 79 links, 40,448 instructions, 109,056 deposits
and 12,288 exports. Rebuild HP3D.StripFlex7Range12 in Lean
to check both forms of the proof.

## L251. Removing redundant deposits

[The reducer](tools/strip_flex_reduce.hpp) reads a complete
candidate in dependency order. Reconstruct the two child lists.
Pass each waiting request to the parent, decrementing its age
and adding the local price. For a fresh request, find the minimum
fee required of each compatible bid. It is the child's fee plus
the local price less the proposed gain and crossing credit, with
the same prepayment adjustment as in L238.

At a fixed key the original deposit and the waiting requests
give an affordable ceiling equal to their maximum. Choose a
bid covering as many uncovered fresh requests as possible within
its ceiling. Its fee is the maximum required by those requests,
bounded below by the minimum encodable fee. A bid can serve
many requests because the physical theorem proves a separate
existence statement for each possible successor. Merge all fees
at one key by maximum and retain just the chosen bids.

The resulting demands are no larger than the originals. Shorten
the history only as far as allowed by every remaining age and
by the two child suffixes. An earlier record with the same
window, a matching suffix and no larger demands can replace
the current one. Rebuild the initial fees from the new root
demands with the same bare fallback. Removing unreachable nodes
and renumbering in the original order preserves acyclicity.
These arguments motivate an untrusted optimization. Both the
external checker and Lean work on its finished output without
relying on how it was obtained.

| Offer | Initial instructions | Retained instructions | Initial deposits | Retained deposits |
|---|---:|---:|---:|---:|
| 5 | 5,602,150 | 5,575,520 | 26,737,759 | 16,667,333 |
| 6 | 4,381,315 | 4,349,826 | 16,067,963 | 10,622,542 |
| 19 | 569,195 | 566,636 | 2,049,473 | 1,350,191 |

All three smaller graphs passed independent physical replay.
For 19 a fresh generation starting with the geometry, the
prices and the two-pass search reproduced the compact graph
and its export data byte for byte. Both the original and the
smaller graph for 19 passed all four negative tests. An
exploratory reduction of offer 7 was also successful but the
ongoing kernel proof retains the graph in L245.

From HP3D for offer 19 run

```sh
dir=.scratch/verify19
PYTHONPATH=. OPENBLAS_NUM_THREADS=1 python3.13 Lean/tools/strip_flex.py "$dir" 19 2 --trim
python3.13 Lean/tools/strip_flex_bank.py "$dir/compact" "$dir/compact_tags" --ranges
```

For offers 5 and 6 use one search pass and a separate directory
for each. For the **unpruned** base PLAIN and offer 20 candidates
use the L245 procedure with q equal to 2 and 20 respectively
and one pass. Both completed 256 roots and passed independent
replay. PLAIN has 7,894,520 instructions and 32,227,702 deposits,
with maximum height 23,062. Offer 20 has 8,189,087 instructions,
40,120,274 deposits and maximum height 42,056. All the numerical
results in this section still require their kernel proofs.

## L252. Offer 19 entry proof and the first two checks

The compact graph for 19 splits into 1,107 blocks of at most
512 instructions. Its [store](HP3D/StripFlex19Store.lean) and
28 tables have 109,879 summaries with 2,658,211 fee fields,
including the 256 starts. [Restart](HP3D/StripFlex19Restart.lean)
proves each start affordable with a bare fallback, verifies that
the starts cover all 16 windows and matches each start to a root.
By L244 the missing hypothesis is now precisely the span of
links from 1 through 1,107.

The [pilot](HP3D/StripFlex19Pilot.lean) proves links 1 and 937.
The latter has the most deposits. Together they check 1,024
instructions, 2,775 deposits and 323 exports. Their conclusion
for each export is conditional on the earlier inputs listed in
its block. Build HP3D.StripFlex19Pilot and HP3D.StripFlex19Restart
from Lean after generating the compact data as in L251.

### Additional compact graphs

Use the L251 commands with plans 2 and 20 and one pass each.
The independent checker accepted both smaller graphs, and on
both original graphs rejected a cycle, an invalid selector, an
insufficient fee and a missing root.

| Plan | Instructions | Deposits | Fresh requests | Waiting requests |
|---|---:|---:|---:|---:|
| PLAIN | 7,851,250 | 20,976,859 | 141,884,120 | 328,219,045 |
| 20 | 8,143,987 | 24,799,629 | 140,069,686 | 428,178,817 |

The counts include only reachable instructions. These two
compact candidates still need Lean checks.

### Saving the STEEP search

The generator may restart a one-pass STEEP search at a logged
group of roots. A finished root contains all its newly generated
children in postorder. Every new non-root is referenced at least
once within that prefix. Root calls never enter the reuse table,
so precisely the unreferenced records are roots. Reconstruct
their demands in order. A child's waiting fees shift one age
back with the local price added. The stored deposits already
supply all the fresh requests. Take maxima at equal keys and
reinsert the non-roots in record order with the same bounded
eviction rule. At a root update its starting fees and use them
to improve the possible exits. Each nonterminal edge was a visit,
including a cache hit. Thus the visit count is twice the number
of records plus the number of roots less the number of stops.

STEEP deposits are serialized in label order so that changing
the order of internal demand tests does not affect the file.
A run through four roots followed by a restart through eight
reproduced the eight-root candidate byte for byte. Recovery
also reconstructed the first 40 roots of a running search
from 7,309,208 records and recovered the logged 13,286,874 visits.
The resumed graph undergoes the same independent and kernel
checks as a fresh graph. Recovery is outside the proof.

From HP3D use a separate new destination for each restart.
The progress log records a flushed boundary every eight roots.
Here the third column counts records.

```sh
export PYTHONPATH=. OPENBLAS_NUM_THREADS=1
mkdir -p .scratch/steep
python3.13 Lean/tools/strip_flex.py .scratch/steep 1 1 2>.scratch/steep/log
# If interrupted after the first logged boundary
n=$(awk '/^[0-9]+ roots, [0-9]+ instructions,/{n=$3} END{print n}' .scratch/steep/log)
mkdir -p .scratch/continued
python3.13 Lean/tools/strip_flex.py .scratch/continued 1 1 \
  --resume-steep .scratch/steep/proof "$n" 2>.scratch/continued/log
```

## L253. Offer 7 through block 132

[Range21](HP3D/StripFlex7Range21.lean) and pilot block 541
prove 133 links. They cover 68,096 instructions, 216,654
deposits and 18,945 exports. This leaves 133–540 and 542–637.
Build HP3D.StripFlex7Range21 from Lean to reproduce this check.

The [generator](tools/strip_flex_bank.py) now reads both input
files incrementally. It keeps one four-byte address per instruction
and stores variable-length payloads in indexed temporary files.
Start references are implicit. All other valid references have
a strictly positive block number, so a missing export is detected
by a zero address. The new version regenerated all 127 files of
offer 7 and all 217 of offer 19 byte for byte, including their
pending ranges. A full conversion of offer 6 used about 77 MB
of peak resident memory for 8,496 blocks, 804,828 summaries and
18,553,596 fields. This measures generation only. The Lean
proofs for 6 still have to run.

## L254. Quicker ordinary moves and exact prices

The [chart](HP3D/StripFlexChart.lean) first divides the ordinary
index by 16. A smaller decision tree handles each quotient.
Lean verifies equality of the length, shift, bit mask and both
price rows at every one of the 350 indices. Thus the selected
record is the original record.

The [ordinary decoder](HP3D/StripFlexLiteral.lean) can use the
selector k directly as a column. If k is below 175 the side
is zero and the remainder is k. Otherwise the side contributes
175 and the remainder is k−175. Let r be the unsigned fee
field. The deposit at age n uses the integer

    r − 32768 + 786432 − 1200 n = r + 753664 − 1200 n.

Conversion to a natural on the left equals truncated subtraction
on the right. At the exit the repeated supplement is

    r − 32768 + 1200 + 262144 = r + 230576.

Ordinary rows have length at most 23. This discharges the length
test, and the ordinary extra gain is zero. The same recognition
test still decides whether the move is allowed. For the other
selectors use the original decoder. Induction on the count of
deposits now gives the identical optional bid for every stream.

The [price table](HP3D/StripFlexRateTable.lean) uses twelve bits
for the local price plus 1200. Check both continuation bits in all
16 windows for all seven plans. Taking a remainder modulo 16
preserves the low four bits, so the check applies to an arbitrary
header. Equality of the two prices is equivalent to equality
of the shifted natural numbers. In either case the two checks
add exactly the same amounts before merging the fee vectors.

[Fast.verify_eq](HP3D/StripFlexFast.lean) follows by applying
the two identities to each pair of children. Induction over
the instruction stream preserves success with the identical
node list, or failure. The bank checks are those of L248.
This proves equality of Boolean results even on malformed blocks.

Regenerate the chart from HP3D with
`python3.13 Lean/tools/strip_flex_chart.py` and build
HP3D.StripFlexFast in Lean. The generator now uses this theorem
for the nonpilot ranges outside offer 7. On the two dense pilots
541 of 7 and 937 of 19, the respective complete checks took
13.2 and 10.7 seconds with L248, and 10.4 and 8.4 seconds
with the new theorem on the same machine. These sample times
are independent of the mathematical claim.

[Range0 of 19](HP3D/StripFlex19Range0.lean) combines the
first pilot link with five more. Including 937 this gives
seven links with 3,584 instructions, 5,173 deposits and
1,477 exports. [Range29 of 7](HP3D/StripFlex7Range29.lean)
covers blocks 1–180. With 541 this is 181 links, 92,672
instructions, 305,620 deposits and 23,963 exports.

## L255. Grouping literals without changing the proof

The [decoder](HP3D/StripFlexPacket.lean) reads up to 32 integers
from a literal in the generated files. Each field uses 19 bits
for its length followed by that many bits of data. This fits both
the largest possible summary and the longest instruction, since
66 + 34 × 9,800 and 79 + 66 × 2,047 are both below 524,288.

Write the first field v in k bits and let w stand for the rest.
The encoding is k + 2¹⁹(v + 2ᵏw). Remainder and quotient by 2¹⁹
give k and v + 2ᵏw. Taking the low k bits now gives v, and
shifting by a total of 19 + k gives w. The lemma Packet.head
proves this for every field, including the zero-width case,
with any remaining list. Each output is still passed through
the same kernel verifier. The marked noncomputable definitions
require no code generation for the numerical constants.

In a trial with the five new links of 19 in Range0, the main
object file was 625 KiB after suppressing compilation and
80 KiB after grouping. The original C output alone occupied
3.2 MiB. Kernel checking time was similar in the two smaller
versions. The [generator](tools/strip_flex_bank.py) preserves
the existing pilot and table files of 6, 7 and 19. For 6 and
19 an independent integer unpacking in Python recovered the
same 4,348,802 and 563,052 commands as the previous generator
in all 1,416 and 184 updated files respectively. For larger
new stores each selector is also broken into smaller functions
of the quotient by the shelf width and powers of sixteen.

[Range1 of 19](HP3D/StripFlex19Range1.lean) proves the six
links 7–12 with this decoder. Including the first range and
the dense pilot gives 13 links, 6,656 instructions, 8,573
deposits and 2,567 exports.

[Range37 of 7](HP3D/StripFlex7Range37.lean) now gives the
first 228 links. With 541 that is 229 links, 117,248
instructions, 400,078 deposits and 28,714 exports. Build
HP3D.StripFlex19Range1 and HP3D.StripFlex7Range37 from Lean
to reproduce both milestones.

## L256. Reading back the numbers

[Range45 of 7](HP3D/StripFlex7Range45.lean) extends the
prefix to 276 links. With 541 this checks 141,824 instructions,
492,069 deposits and 33,462 exports by the same composition
lemma. Build HP3D.StripFlex7Range45 from Lean to reproduce it.

A separate [reader](tools/strip_flex_readback.py) checks the
conversion of a whole graph once the sources have been generated.
It parses the literal lists and packets, expands imported addresses
through previous export lists and reconstructs both children from
the growing stack. It compares every head, bid label and fee with
the graph, every summary field with independently computed tags and
every root with the footer. This is a diagnostic for numerical
transcription. Lean checks the actual terms including selector
logic, physical implications and inequality directions.

From HP3D with all the emitted files present, run

```
python3.13 Lean/tools/strip_flex_readback.py Lean/HP3D/StripFlex7 .scratch/proof7b .scratch/ftags7b
python3.13 Lean/tools/strip_flex_readback_checks.py Lean/HP3D/StripFlex19 .scratch/lite19 .scratch/lt19
```

The [second test](tools/strip_flex_readback_checks.py) reads
offer 19 once and then changes a single bit in each of five
separate trials. The changed child index, deposit, imported
address, initial fee and root were all rejected. Only in-memory
copies were changed.

## L257. Direct evaluation and the entry proof for 6

[DirectInputs](HP3D/StripFlexDirectInputs.lean) recurses on
the number of pages to skip. Each step drops sixteen entries,
so induction gives the same optional lookup as before. Two
further inductions on the number of sparse fields and on the
number of imported references give exactly the same inputs,
including failure for any forward or out-of-range reference.

[DirectBids](HP3D/StripFlexDirectBids.lean) uses the primitive
Boolean arithmetic tests and explicitly named natural number
operations. The suffix bound is the same inequality and the
residue test uses the same modulus. The ordinary bids use
k ≤ 349 exactly when k < 350. The exceptional moves use
the previous decoder. The accepted fields and the two
bitwise combinations are unchanged. Inducting on the number
of bids therefore gives identical optional results.

[Direct](HP3D/StripFlexDirect.lean) puts these equalities
together. Both children must agree on the suffix and the next
window. The two prices, the merged demands, the seed and the
payment test agree. Induction on the command list then gives
the same stack or failure. Equality of the export tests proves
equality of the final Booleans for every plan, table and block.
The theorem Direct.link thus retains all the physical and
numerical checks of L244.

For a timing comparison on two dense blocks, build the new
module, import the two pilot files as well, and time the same
link with Packed.Fast.link and Packed.Direct.link using
`#time` and `set_option Elab.async false`. In a local trial
on 541 of 7 and 937 of 19, the Boolean equality checks took
10.76 and 9.33 seconds for Fast and 7.56 and 6.54 for Direct.
The generator uses Direct from range 2 of 19 and from the
first range of the five larger families.

### Offer 6

The [store](HP3D/StripFlex6Store.lean) and 213 tables contain
804,828 summaries with 18,553,596 fields including the starts.
[Restart](HP3D/StripFlex6Restart.lean) proves that every start
can be paid by the fallback, that every initial window is present
and that all 256 restart references match. As in L252 this leaves
the span of all 8,496 links. The [pilot](HP3D/StripFlex6Pilot.lean)
proves 1 and 4,108, including the block with the most deposits.
Together they cover 1,024 instructions, 2,282 deposits and
304 exported records.

Use the regeneration commands of L251 with plan 6 and one
pass. Build HP3D.StripFlexDirect, HP3D.StripFlex6Pilot and
HP3D.StripFlex6Restart from Lean. The numerical readback of
L256 also matched all the fields for 6, 5 and 2.

## L258. Four rejection proofs and the first direct checks

[DirectTest](HP3D/StripFlexDirectTest.lean) proves that block
1 of 19 verifies in the kernel, then proves failure on four
changes. Use a reference to the current block for the first
import. In the first instruction use child 65,535, change
move 72 to 397, or set the encoded fee to zero. Each change
is made alone. The last one sets the raw fee to −32,768.
Build HP3D.StripFlexDirectTest to reproduce these checks.

The following are cumulative counts by span composition,
including the two pilot links once each. The new links for
6 and 19 apply Direct.link. Build the linked modules with
Lake. The numerical readback also passed for 20, completing
the L256 diagnostic for all six finished Flex candidates.

| Plan | Range module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 6 | [0](HP3D/StripFlex6Range0.lean) | 1–6, 4,108 | 3,584 | 4,214 | 1,657 |
| 7 | [51](HP3D/StripFlex7Range51.lean) | 1–312, 541 | 160,256 | 562,775 | 36,964 |
| 19 | [2](HP3D/StripFlex19Range2.lean) | 1–18, 937 | 9,728 | 12,561 | 3,664 |

From HP3D run `python3.13 Lean/tools/strip_counts.py` for
an independent count from the Git index. The [counter](tools/strip_counts.py)
ignores further work outside the index and decodes the actual
command lists. It checks that every block cited in a span has
a link declaration, counts each link once, and counts exports
in the corresponding tables. It also reports whether a payment
module is present. These are source counts. Use the Lean audit
to verify the declarations.

## L259. Seven graph hypotheses

[AfterBurst](HP3D/StripFlexAfterBurst.lean) discharges the
extra BURST hypothesis of L244. The full proof of the first
estimate and its separate score theorem are in [BURST](BURST.md).

[Range58 of 7](HP3D/StripFlex7Range58.lean) extends the
checked prefix to 354. Including 541 there are 355 links
covering 181,760 instructions, 644,874 deposits and 40,790
exports. [Range16 of 19](HP3D/StripFlex19Range16.lean)
extends its prefix to 102. With 937 this checks 103 links,
52,736 instructions, 95,991 deposits and 16,887 exports.
Build both range modules and HP3D.StripFlexAfterBurst to
reproduce this step.

## L260. Shorter packets and four build chains

For stores of 1, 2 and 20, start another packet before a field
would put the current packet over 4,096 bits. Keep a field of
more than that size intact in a packet of its own. The original
limit of 32 fields per packet also applies. L255 gives the same
output by induction on the number of fields in each packet.
Command lists keep the original grouping. On one representative
table (shelf 40 of 5, with its numerical definitions imported
directly) this reduced elapsed time from 7.11 to 3.88 seconds
at the cost of a larger object, 686 KiB instead of 493 KiB.

For STEEP construct two chains of shelves, even and odd. Build
the selector only after importing both ends. Select proof ranges
for each of four workers by their index modulo four. A link is
a theorem conditional on the usability of all earlier groups.
It requires no earlier link theorem. Hence these four chains may
be proved separately. Import their four ends, concatenate the
ranges in their original order in groups of 128, then append
the resulting intervals. The same Span.append proof enforces
the endpoints at *both* levels. To limit work to a single chain
build the last range in that residue class explicitly.

The [schedule test](tools/strip_flex_bank_checks.py) covers zero
and oversized fields and a tail after 32 fields. In a temporary
Lean module it assembles 769 empty blocks in 129 ranges with
the actual generator. Lean accepted the resulting span and
rejected duplication of the first part in place of the last
part. The fixture makes no restart or payment claim. Run
`python3.13 Lean/tools/strip_flex_bank_checks.py` from HP3D after
building HP3D.StripFlexDirect and HP3D.StripFlexPacket.

The real links extended at this checkpoint use the previous
grouping. Counts include each pilot once. The range results
compose as in L258.

| Plan | Range module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 6 | [10](HP3D/StripFlex6Range10.lean) | 1–66, 4,108 | 34,304 | 40,279 | 13,975 |
| 7 | [62](HP3D/StripFlex7Range62.lean) | 1–378, 541 | 194,048 | 684,496 | 43,048 |
| 19 | [24](HP3D/StripFlex19Range24.lean) | 1–150, 937 | 77,312 | 160,789 | 23,283 |

## L261. 921 links of the extended graphs

The three checked prefixes extend to blocks 198, 444 and
276 respectively. Each still has one additional, denser
pilot block. As before, a prefix accepts only earlier inputs,
so the link induction from the initial entries applies through
its final block. These counts include each pilot just once.

| Plan | Range module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 6 | [32](HP3D/StripFlex6Range32.lean) | 1–198, 4,108 | 101,888 | 160,064 | 33,186 |
| 7 | [73](HP3D/StripFlex7Range73.lean) | 1–444, 541 | 227,840 | 809,090 | 49,258 |
| 19 | [45](HP3D/StripFlex19Range45.lean) | 1–276, 937 | 141,824 | 321,449 | 37,351 |

Rebuild the three modules with Lake and run the L258 counter
for the current totals. A fresh conversion with L260 produced
the same 127 files of 7 and 217 of 19 byte for byte. For
PLAIN and 20 only the 384 and 398 shelf files respectively
changed. Reading and comparing the decoded lists confirmed
every number was retained. These conversion checks cover
the whole candidates, including the pending ranges.

## L262. Full STEEP candidate and independent physical replay

A single pass finished all 256 roots after 57,124,655 visits.
The untrimmed graph has 31,101,568 records, 252,999,910 deposits
and 5,078,737 stops. The maximum recursive search depth was
155. Reuse of earlier proofs makes the longest path through
the resulting graph much longer, 298,686 forks. These numbers
are distinct. The [independent replay](tools/check_strip_flex.cpp)
of the search output accepted the whole graph, including
5,876,043,226 requested fields. The counters for incoming
requests include 1,469,837,918 fresh and 6,478,318,121 waiting
requests. They count uses in both children before merging.
The original deposit counts were

| Ordinary | Crossing | Extra exit | Pair | Arch |
|---:|---:|---:|---:|---:|
| 230,784,245 | 1,058,097 | 463,949 | 8,332,585 | 12,361,034 |

The original run began before L252. Regenerating its complete
prefix with the revised serializer reproduced every frame, child
and deposit up to ordering, and the identical footer, including
the start fees. The [comparator](tools/check_strip_order.cpp)
sorts a copy of each old deposit list and compares the resulting
pairs one at a time. It saw 23,853,406 nontrivial reorderings.
A small test rejected an unsorted copy, a truncated footer,
trailing bytes, a changed fee, a changed frame and a changed
footer field. The separately generated geometry, menu and
physical row data also matched byte for byte.

From HP3D reproduce the canonical version with

```sh
PYTHONPATH=. OPENBLAS_NUM_THREADS=1 python3.13 Lean/tools/strip_flex.py .scratch/steep 1 1
```

The script checks the digest of the untrimmed, ordered graph.
If the original file is available the comparison command is

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Werror Lean/tools/check_strip_order.cpp -o .scratch/check_order
.scratch/check_order .scratch/proof1 .scratch/steep/proof
```

The comparison is optional. All seven Flex estimates now have
complete numerical candidates checked outside Lean. This does
not establish the corresponding Lean span theorems.

### Verified prefixes

The following ranges use the L258 count convention. Rebuild
each module with Lake. Their proofs apply link induction to the
prefix and keep the dense pilot conditional until the intervening
links are supplied.

| Plan | Range module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 6 | [53](HP3D/StripFlex6Range53.lean) | 1–324, 4,108 | 166,400 | 273,013 | 50,395 |
| 7 | [82](HP3D/StripFlex7Range82.lean) | 1–498, 541 | 255,488 | 920,071 | 53,892 |
| 19 | [65](HP3D/StripFlex19Range65.lean) | 1–396, 937 | 203,264 | 471,303 | 49,817 |

## L263. Offer 5 and a continuous prefix past the pilot of 7

The [store](HP3D/StripFlex5Store.lean) for 5 combines 273
shelves. It contains 964,347 summaries with 31,327,287 fields,
including the 256 starts. [Restart](HP3D/StripFlex5Restart.lean)
establishes the bare fallback, coverage of all 16 windows and
all return references as in L252. It leaves exactly the span
of 10,890 blocks. [Pilot](HP3D/StripFlex5Pilot.lean) proves
the first and densest links. Use the L251 commands for plan 5
with one pass. Build HP3D.StripFlex5Pilot and HP3D.StripFlex5Restart
in Lean to check this step.

The prefix of 7 now includes 541. The span containing that
link uses the pilot theorem directly. This supplies an unbroken
chain of implications from the initial records through block
570. The other two ongoing chains still have a separate pilot.
Build the named range modules and use the L258 counter to
reproduce the totals.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 5 | [Pilot](HP3D/StripFlex5Pilot.lean) | 1, 10,108 | 1,024 | 2,691 | 340 |
| 6 | [80](HP3D/StripFlex6Range80.lean) | 1–486, 4,108 | 249,344 | 446,144 | 68,368 |
| 7 | [94](HP3D/StripFlex7Range94.lean) | 1–570 | 291,840 | 1,076,794 | 58,735 |
| 19 | [90](HP3D/StripFlex19Range90.lean) | 1–546, 937 | 280,064 | 659,037 | 64,815 |

### Ordered STEEP replay

The L262 canonical graph passed the independent checker and
all four rejection tests. The physical inputs, deposit counts,
depth and number of fresh and waiting requests match. One
diagnostic changes when sorting deposits. The checker uses
the first successful bid and records how often it paid exactly
the requested amount. This happened 174,258,006 times before
sorting and 189,995,127 times afterwards. A different bid can
have a different surplus. Both checks require a nonnegative
surplus for every fresh request. Lean takes the maximum of
all available bids at each target.

## L264. Offer 7 for every finite gap word

[Range106](HP3D/StripFlex7Range106.lean) finishes the last
block. [The assembly](HP3D/StripFlex7Paid.lean) appends the
107 consecutive spans to give the half-open interval [1,638).
This proves all 637 links covering 325,876 instructions,
1,197,568 deposits and 62,296 exports. The two pilots occur
once each. Adding the 256 initial records gives 62,552
summaries.

Induct on the group number. Every predecessor of a new link is
available because it is either an initial menu or a genuine fork
in an earlier group. The link gives genuine forks for the new
exports. In particular the root matched to each start is a
genuine fork. The [restart](HP3D/StripFlex7Restart.lean) checks
that all 256 matches hold and every initial window has a start.
By [certified](HP3D/StripFlexCertified.lean) these finitely many
roots have a common finite bound on their heights. The local
charge identity of L238 turns the resulting certificate into the
payment for invoice 7.

Explicitly, as in [BURST L259](BURST.md#l259-payment-for-every-finite-flag-word-and-an-actual-fold),
let n be the length of the gap list. On the flags indicating
positive gaps, count occurrences of 1, 01, 111 and 1111 as
G, R, T and W. Count overlaps. The flag charge gives fixed
constants D and K and a strip income v for every list such that

    200n − 200G + 720n − 85G − 240R − 45T + 85W ≤ 100v + K.

The denominator is 200. Applying
[Affine.finite_fold](HP3D/StripFiniteOffer.lean) yields constants
D and C and a valid FCC fold with at most (D+1)n straight runs
and contact score S satisfying

    720n − 85G − 240R − 45T + 85W ≤ 200S + C.

[Packed.fold7 and Packed.after_7](HP3D/StripFlexAfter7.lean)
prove this bound and discharge offer 7 in the full theorem.
Six graph hypotheses remain. Run
`LEAN_NUM_THREADS=2 lake build HP3D.StripFlexAfter7` from Lean
to reproduce the proof, including BURST. The full numerical
data are committed.

The [prefix of 6](HP3D/StripFlex6Range102.lean) now reaches
618. With 4,108 this checks 316,928 instructions, 587,288
deposits and 83,522 exports. The [prefix of 19](HP3D/StripFlex19Range113.lean)
now reaches 684. With 937 this checks 350,720 instructions,
820,998 deposits and 77,656 exports.

### STEEP after reduction

The L251 reduction retained 31,019,738 instructions and
123,674,467 deposits before removing unreachable records.
After removal the independent checker accepted 30,985,949
instructions and 123,520,486 deposits. It found 3,272,138,617
requested fields, 1,057,512,102 fresh requests, 3,640,642,617
waiting requests, 5,035,838 stops and height 298,673. It
rejected all four negative tests on this graph as well.

Run the command in L262 with `--trim` to check both digests
and to regenerate the reduced graph. Run the following from
HP3D to generate the 60,520 block checks and compare the
numbers with the original files.

```sh
dir=.scratch/steep
python3.13 Lean/tools/strip_flex_bank.py "$dir/compact" "$dir/compact_tags" --ranges
python3.13 Lean/tools/strip_flex_readback.py Lean/HP3D/StripFlex1 "$dir/compact" "$dir/compact_tags"
```

The external checks do not yet prove the STEEP payment in Lean.

## L265. STEEP table conversion and interval checks

The full readback matched 60,520 blocks with 30,985,949
instructions and 123,520,486 deposits. It checked 4,653,830
summaries holding 294,356,824 fields against the separate
physical replay. These counts include the starts. The first
73 even shelves through [144](HP3D/StripFlex1Shelf144.lean)
compile. They are data, with no claim of a paid link yet.

### A separate assembly check

The first schedule test removed the namespace terminators
when it combined the sample modules. In the production files
a reused variable in the generator caused the final module to
end with the name of its last part. Also, the last shelf has
one entry, so its unused selector argument caused a warning
treated as an error. The generator now keeps the namespace
and part names distinct and explicitly marks singleton
arguments unused. Both cases are in the regression tests.

The [full assembly test](tools/strip_flex_layout.py) checks
the namespaces, shelf contents by index, range dependencies,
pilot references and reachability of the 11,605 modules.
For each part it reads the actual endpoint types of the
constituent ranges. It gives Lean a theorem taking exactly
those spans as arguments with the original append expression
as proof. It does the same for the final join. Lean accepted
all 79 such implications and the final implication to the
span from 1 to 60,521. In particular, the four-link tail
ends in the right place. These implications are conditional.
The actual range and restart proofs are still necessary.

Run the checks after L264 generation with

```sh
python3.13 Lean/tools/strip_flex_bank_checks.py
python3.13 Lean/tools/strip_flex_layout.py Lean/HP3D
```

### Verified ranges for the other estimates

Each prefix follows from the preceding span by the same
induction. The totals include one outlying pilot apiece.
The counter now skips shelves with no applicable link and
requires it found every requested block. Reading all shelves
gave the same counts.

| Plan | Range module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| 5 | [26](HP3D/StripFlex5Range26.lean) | 1–162, 10,108 | 83,456 | 154,836 | 26,608 |
| 6 | [131](HP3D/StripFlex6Range131.lean) | 1–792, 4,108 | 406,016 | 787,242 | 103,225 |
| 19 | [141](HP3D/StripFlex19Range141.lean) | 1–852, 937 | 436,736 | 1,032,422 | 92,684 |

## L266. PLAIN entry and restart proofs

The [PLAIN store](HP3D/StripFlex2Store.lean) uses 384 shelves
for 1,434,291 summaries with 38,983,067 fields. The
[restart proof](HP3D/StripFlex2Restart.lean) verifies all the
initial credits and bare fallbacks, covers all 16 windows and
checks the return references for all 256 starts. It remains
to show that every block produces its advertised outputs
from the earlier inputs. [Pilot](HP3D/StripFlex2Pilot.lean)
does this for 1 and 3,515. Use L251 with plan 2, one pass
and reduction. Build HP3D.StripFlex2Pilot and
HP3D.StripFlex2Restart from Lean.

The 19 proof now includes its dense pilot 937 inside the
verified prefix. The other prefixes extend by composition
as in L258. Rebuild these modules for the following totals.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| PLAIN | [Pilot](HP3D/StripFlex2Pilot.lean) | 1, 3,515 | 1,024 | 2,693 | 430 |
| 5 | [40](HP3D/StripFlex5Range40.lean) | 1–246, 10,108 | 126,464 | 260,452 | 37,514 |
| 6 | [146](HP3D/StripFlex6Range146.lean) | 1–882, 4,108 | 452,096 | 898,769 | 114,069 |
| 19 | [157](HP3D/StripFlex19Range157.lean) | 1–948 | 485,376 | 1,163,971 | 99,719 |

## L267. Offer 19 for every finite gap word

The [last range](HP3D/StripFlex19Range184.lean) ends at
1,108. The [assembly](HP3D/StripFlex19Paid.lean) joins all
185 spans to prove 1,107 consecutive links. They check 566,636
instructions, 1,350,191 deposits and 109,623 exports. Adding
the 256 initial records recovers all 109,879 summaries of L252.

By induction in the group order each export now has a real
fork. [Restart](HP3D/StripFlex19Restart.lean) matches such
a fork to every start. Taking the common bound on their heights
as in L264 gives the certificate for the 19 price plan, so
[Packed.paid19](HP3D/StripFlexAfter19.lean) follows from the
local charge identity. Here the fifth flag matters. At a window
beginning with four ones the correction is −167 precisely when
the fifth flag is zero. Flags beyond the end are zero, so this
includes a run of at least four ones ending the input.

Write n for the number of gaps, G for the number of positive
ones and R for occurrences of 01. Write K for occurrences of
11110 with the stated padding. Equivalently, every maximal run
of at least four ones contributes exactly once, at the start of
its final four flags. By Affine.finite_fold there are constants
D and C independent of the word and a valid FCC fold of the
encoded gap list with at most (D+1)n straight runs and score S
such that

    720n − 45G − 238R − 167K ≤ 200S + C.

[Packed.fold19 and Packed.after_19](HP3D/StripFlexAfter19.lean)
give the finite score bound and insert the payment into the
full approximation proof. Five graph hypotheses remain.
Build HP3D.StripFlexAfter19 from Lean to reproduce this step.

[Range60 of 5](HP3D/StripFlex5Range60.lean) now reaches 366.
With 10,108 this covers 187,904 instructions, 424,759 deposits
and 50,652 exports. [Range170 of 6](HP3D/StripFlex6Range170.lean)
reaches 1,026. With 4,108 this covers 525,824 instructions,
1,075,534 deposits and 130,878 exports. These follow by the
same interval composition as L258. The even STEEP tables
through [470](HP3D/StripFlex1Shelf470.lean) have compiled.

## L268. Entry and restart for offer 20

The [store](HP3D/StripFlex20Store.lean) has 398 shelves for
1,288,142 summaries (including 256 starts) with 41,403,658
fields. The [restart proof](HP3D/StripFlex20Restart.lean)
checks the starts, coverage of the windows and all return
references. Its remaining hypothesis is the span from 1 to
15,908, with the right endpoint excluded. A return reference
alone does not justify the summary it names. Each block must
supply that implication from its own earlier inputs. The
[pilot](HP3D/StripFlex20Pilot.lean) proves it for two blocks
using Pages.link. Reproduce with L251 for plan 20, one pass
and reduction, then build HP3D.StripFlex20Pilot and
HP3D.StripFlex20Restart from Lean.

The other three prefixes extend by L258. These totals count
the first pilot once, even where the prefix includes it.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| PLAIN | [40](HP3D/StripFlex2Range40.lean) | 1–246, 3,515 | 126,464 | 253,693 | 42,565 |
| 5 | [96](HP3D/StripFlex5Range96.lean) | 1–582, 10,108 | 298,496 | 695,893 | 74,602 |
| 6 | [210](HP3D/StripFlex6Range210.lean) | 1–1,266, 4,108 | 648,704 | 1,376,258 | 154,968 |
| 20 | [Pilot](HP3D/StripFlex20Pilot.lean) | 1, 12,955 | 1,024 | 2,692 | 332 |

## L270. Four simultaneous interval proofs

For each of PLAIN, 5, 6 and 20, apply Direct.link to each
new block and join adjacent intervals with Span.append.
For 20 the first interval uses the first pilot for block 1.
The other pilot remains separate in all four cases. As in L258
a verified interval certifies the implications for its blocks,
with the input hypotheses coming from earlier groups. Build
the linked modules to reproduce the following totals.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| PLAIN | [63](HP3D/StripFlex2Range63.lean) | 1–384, 3,515 | 197,120 | 414,078 | 60,991 |
| 5 | [117](HP3D/StripFlex5Range117.lean) | 1–708, 10,108 | 363,008 | 857,694 | 87,627 |
| 6 | [234](HP3D/StripFlex6Range234.lean) | 1–1,410, 4,108 | 722,432 | 1,550,598 | 169,101 |
| 20 | [15](HP3D/StripFlex20Range15.lean) | 1–96, 12,955 | 49,664 | 90,653 | 16,626 |

The STEEP table now has 592 compiled shelves, even indices
through [980](HP3D/StripFlex1Shelf980.lean) and odd through
[201](HP3D/StripFlex1Shelf201.lean). No STEEP link is counted.

## L271. Faster lookups and separate STEEP parts

[Lookup.verify_eq](HP3D/StripFlexLookup.lean) identifies the
new Boolean with the original block test for *all* plans, banks,
block indices, import counts, addresses and command lists.

First, exposing sixteen nested list cases gives the tail after
sixteen entries, or the empty list at the first missing entry.
These seventeen cases prove equality with dropping sixteen.
Consequently a sequence of such skips and a lookup inside the
last page have exactly the Direct behavior. This applies to
incoming summaries, child references and exported summaries.
In particular going past the end cannot fetch a default node.

Second, the [sheet selector](HP3D/StripFlexLookupChart.lean) uses
primitive comparisons at each branch. The kernel compares all
five fields of each of the 350 ordinary entries with the old
selector. A key at most 349 uses that equality. All larger keys
take the same exceptional decoder as before. A key at most 393
occupies 25 bits and the remaining keys retain the old length
test. Substituting into the recursion proves equality of the
bid streams, node evaluations and replays. Equality of the two
boundary checks then proves equality on whole blocks. Hence
Lookup.link has the same soundness theorem as Direct.link.

[LookupTest](HP3D/StripFlexLookupTest.lean) separately verifies
the genuine block and rejects all four single edits from L258
in the kernel. On a timing sample of STEEP blocks 3,003, 5,763,
9,669 and 11,895, total elapsed time fell from 24.03 to 19.52
seconds. The trial used only the first 300 shelves, sufficient
because all references are backward. To time these checks after
building the complete store, use the same command, import count
and address in both verify calls with `#time`, `by decide +kernel`
and asynchronous elaboration disabled as in L257. Timing is
diagnostic only.

### Build and reproduction

Use the [bank generator](tools/strip_flex_bank.py) with the same
arguments as before. With `--ranges --check` it compares every
expected file with the generated text without writing. Existing
pilot proofs are retained. The first Lookup range is 0 for
STEEP, 128 for PLAIN and 20, 192 for 5 and 320 for 6.
The earlier ranges of these four plans keep Direct.

For STEEP align each import chain with exactly one of the 79
parts from L265. The first range of a part imports the common
pilot and Lookup. Each later range imports the previous one.
The last range in part j is min(128j+127,10086), starting at
j = 0. The final file imports these 79 ends and the restart.
The independent [layout check](tools/strip_flex_layout.py)
verifies the imports and the exact ordered list of intervals in
each part and in the final assembly. The local test accepted
the two parts in the reverse build order and rejected substituting
the first for the second. The full layout test reached 11,605
modules and Lean again accepted the 79 conditional joins and
the final implication. Individual links remain to be proved.

Reproduce these checks after generating the full STEEP sources
as in L264. From Lean run
`lake build HP3D.StripFlexLookupTest HP3D.StripFlexPacket`.
From HP3D use the two commands in L265. To rebuild the two
selectors use `python3.13 Lean/tools/strip_flex_chart.py`.

### Verified intervals

As in L258 the second pilot counts once for each plan.
All four extensions below still use Direct.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| PLAIN | [85](HP3D/StripFlex2Range85.lean) | 1–516, 3,515 | 264,704 | 576,489 | 76,807 |
| 5 | [138](HP3D/StripFlex5Range138.lean) | 1–834, 10,108 | 427,520 | 1,027,698 | 99,339 |
| 6 | [257](HP3D/StripFlex6Range257.lean) | 1–1,548, 4,108 | 793,088 | 1,711,862 | 185,777 |
| 20 | [38](HP3D/StripFlex20Range38.lean) | 1–234, 12,955 | 120,320 | 250,434 | 34,834 |

The STEEP table has 791 compiled shelves, even through
[1,184](HP3D/StripFlex1Shelf1184.lean) and odd through
[395](HP3D/StripFlex1Shelf395.lean).

## L272. First production use of Lookup

[PLAIN range 128](HP3D/StripFlex2Range128.lean) first applies
Lookup.link at block 769. The proof for each block now follows
from L271 and the tested Boolean. The resulting Link type is
identical to the one provided by Direct. In particular the
interval ending at 769 and the interval starting there concatenate
by the same Span.append theorem as before. The other prefixes
still use Direct. Build the linked files for these cumulative
counts, including both pilots once per plan.

| Plan | Module | Blocks | Instructions | Deposits | Exports |
|---|---|---|---:|---:|---:|
| PLAIN | [132](HP3D/StripFlex2Range132.lean) | 1–798, 3,515 | 409,088 | 907,551 | 108,363 |
| 5 | [180](HP3D/StripFlex5Range180.lean) | 1–1,086, 10,108 | 556,544 | 1,367,912 | 124,555 |
| 6 | [303](HP3D/StripFlex6Range303.lean) | 1–1,824, 4,108 | 934,400 | 2,050,310 | 215,988 |
| 20 | [82](HP3D/StripFlex20Range82.lean) | 1–498, 12,955 | 255,488 | 564,941 | 65,130 |

Every even shelf of STEEP through [1,512](HP3D/StripFlex1Shelf1512.lean)
and the odd shelves through [791](HP3D/StripFlex1Shelf791.lean)
compile. Separately, using the L271 generator with `--ranges --check`
matched the complete local candidates for 1, 2, 5, 6 and 20
byte for byte, including the proof calls and all imports. As of
this checkpoint only the indicated subsets have been checked in
Lean and included in the repository.

## L273. Every strip now has a restart proof

The [STEEP store](HP3D/StripFlex1Store.lean) imports both
complete shelf chains, 1,514 tables in all. It contains
4,653,830 summaries with 294,356,824 fields, including the
256 initial records. By [Restart](HP3D/StripFlex1Restart.lean)
these records have valid menus and bare fallbacks, cover every
initial window, and match return references from the store.
The remaining hypothesis in sufficient is the half-open span
[1,60521). For its first group and for group 36,370,
[Pilot](HP3D/StripFlex1Pilot.lean) already proves the required
implications using Pages.link. As in L268, the entry conditions
do not supply validity of the intervening groups.

Rebuild HP3D.StripFlex1Pilot and HP3D.StripFlex1Restart
from Lean. All eight plans now have the restart proof.
The other four unfinished plans have reached the Lookup ranges.
Build the last linked module in each chain for these totals.
Each row counts both pilots once.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [Pilot](HP3D/StripFlex1Pilot.lean) | 2 / 60,520 | 1,024 | 3,746 | 192 |
| PLAIN | [233](HP3D/StripFlex2Range233.lean) | 1,405 / 15,335 | 719,360 | 1,696,607 | 175,307 |
| 5 | [270](HP3D/StripFlex5Range270.lean) | 1,627 / 10,890 | 833,024 | 2,107,009 | 177,788 |
| 6 | [407](HP3D/StripFlex6Range407.lean) | 2,449 / 8,496 | 1,253,888 | 2,842,999 | 276,472 |
| 20 | [170](HP3D/StripFlex20Range170.lean) | 1,027 / 15,907 | 525,824 | 1,236,759 | 119,488 |

Together with the completed graphs in L259, L264 and L267,
the proofs cover 9,336 links, 4,779,580 instructions, 13,796,068
deposits and 1,008,675 exports. Run
`python3.13 Lean/tools/strip_counts.py` from HP3D on this
checkpoint to recover the individual indices and totals.

## L274. First two complete STEEP parts

The first two parts supply all links for the intervals
[1,769) and [769,1537). Apply Span.append in order to
the consecutive ranges. The third part extends coverage
through 1,812. Independently, the fourth part already gives
the links from 2,305 to 2,466. This last interval certifies
a conditional implication about earlier groups. It cannot be
used to skip the gap between 1,812 and 2,305. Block 36,370
remains a separate pilot. For each of the other four plans,
the listed range ends a consecutive prefix as in L272.

For STEEP build each linked range to reproduce its chain.
For a completed part j the range indices run from 128j to
128j+127, capped at 10,086, as in L271. The complete join
of all parts in StripFlex1Paid is still outstanding.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [127](HP3D/StripFlex1Range127.lean), [255](HP3D/StripFlex1Range255.lean), [301](HP3D/StripFlex1Range301.lean), [410](HP3D/StripFlex1Range410.lean) | 1,975 / 60,520 | 1,011,200 | 2,687,233 | 221,556 |
| PLAIN | [395](HP3D/StripFlex2Range395.lean) | 2,377 / 15,335 | 1,217,024 | 2,975,980 | 278,711 |
| 5 | [414](HP3D/StripFlex5Range414.lean) | 2,491 / 10,890 | 1,275,392 | 3,440,192 | 258,494 |
| 6 | [587](HP3D/StripFlex6Range587.lean) | 3,529 / 8,496 | 1,806,848 | 4,232,965 | 385,579 |
| 20 | [319](HP3D/StripFlex20Range319.lean) | 1,921 / 15,907 | 983,552 | 2,549,471 | 203,810 |

Across the eight plans the proofs now cover 15,119 of
113,974 links with 7,740,476 instructions, 21,794,789
deposits and 1,607,578 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L275. Offer 6 passes the second pilot

[Range 684 of 6](HP3D/StripFlex6Range684.lean) starts at
4,105 and ends just before 4,111. Five links come from Lookup.
The sixth, block 4,108, is the original pilot. Using this
theorem immediately after 4,105, 4,106 and 4,107
gives consecutive coverage and adds no new count for 4,108.
The resulting prefix now reaches block 4,626.

For STEEP the first five parts cover blocks 1 through 3,840.
The sixth extends through 4,146 and the seventh supplies
4,609–4,800 separately. Keep 36,370 as the unjoined pilot.
The argument for all five plans is the interval composition
of L274. Rebuild each linked range to recover its chain.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [383](HP3D/StripFlex1Range383.lean), [511](HP3D/StripFlex1Range511.lean), [639](HP3D/StripFlex1Range639.lean), [690](HP3D/StripFlex1Range690.lean), [799](HP3D/StripFlex1Range799.lean) | 4,339 / 60,520 | 2,221,568 | 7,055,120 | 441,775 |
| PLAIN | [552](HP3D/StripFlex2Range552.lean) | 3,319 / 15,335 | 1,699,328 | 4,227,293 | 377,101 |
| 5 | [560](HP3D/StripFlex5Range560.lean) | 3,367 / 10,890 | 1,723,904 | 4,764,480 | 340,923 |
| 6 | [770](HP3D/StripFlex6Range770.lean) | 4,626 / 8,496 | 2,368,512 | 5,633,297 | 481,470 |
| 20 | [460](HP3D/StripFlex20Range460.lean) | 2,767 / 15,907 | 1,416,704 | 3,878,938 | 273,414 |

Across the eight plans the proofs now cover 21,244 of
113,974 links with 10,876,476 instructions, 31,468,076
deposits and 2,174,111 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L276. PLAIN covers both pilots

At [PLAIN range 585](HP3D/StripFlex2Range585.lean) the
pilot for 3,515 supplies the fifth link between 3,511 and
3,517 exclusive of the latter endpoint. The range joins
without a gap. The verified PLAIN prefix now reaches 4,620.
Offer 6 has a full prefix through 6,180, while 5 and 20
still have one separate pilot each.

For STEEP the first eight complete parts and the next
partial part supply 1–6,834. The two further intervals
6,913–7,476 and 7,681–8,040 and the pilot 36,370 remain
separate. Apply the L274 argument to each interval, with
no implication across an uncovered index. The table links
the last new module to build in each chain.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [767](HP3D/StripFlex1Range767.lean), [895](HP3D/StripFlex1Range895.lean), [1023](HP3D/StripFlex1Range1023.lean), [1138](HP3D/StripFlex1Range1138.lean), [1245](HP3D/StripFlex1Range1245.lean), [1339](HP3D/StripFlex1Range1339.lean) | 7,759 / 60,520 | 3,972,608 | 13,537,109 | 734,453 |
| PLAIN | [769](HP3D/StripFlex2Range769.lean) | 4,620 / 15,335 | 2,365,440 | 6,068,712 | 507,656 |
| 5 | [761](HP3D/StripFlex5Range761.lean) | 4,573 / 10,890 | 2,341,376 | 6,653,532 | 457,095 |
| 6 | [1029](HP3D/StripFlex6Range1029.lean) | 6,180 / 8,496 | 3,164,160 | 7,553,000 | 630,448 |
| 20 | [660](HP3D/StripFlex20Range660.lean) | 3,967 / 15,907 | 2,031,104 | 5,794,857 | 371,004 |

Across the eight plans the proofs now cover 29,925 of
113,974 links with 15,321,148 instructions, 45,516,158
deposits and 2,960,084 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L277. Offer 6 for every finite gap word

The [last range](HP3D/StripFlex6Range1415.lean) spans
8,491 through 8,496. The [full proof](HP3D/StripFlex6Paid.lean)
joins all 1,416 ranges. The interval [1,8497) checks 4,349,826
instructions, 10,622,542 deposits and 804,572 exports. Adding
the 256 starts gives exactly 804,828 summaries.

Every group uses only earlier references. Inducting over the
full span therefore establishes the forks for all these exports.
The [restart proof](HP3D/StripFlex6Restart.lean) matches the
starts to such forks. Taking a common height bound for the
256 witnesses, as in L264, and using the local price identity
proves the payment for invoice 6.

Let n be the number of gaps. Give each positive gap a one and
each zero gap a zero. Count occurrences of 1, 01, 111 and 11011
as G, R, T and Z, allowing overlaps. The last pattern detects a
single zero with at least two ones on each side. Substituting
these terms from [invoice 6](HP3D/StripNine.lean) into the
finite fold theorem gives constants D and C and a valid fold
of every gap list, using at most (D+1)n straight runs, with
contact score S satisfying

    714n − 72G − 112R + 10T + 75Z ≤ 200S + C.

[Packed.fold6 and Packed.after_6](HP3D/StripFlexAfter6.lean)
give the bound and use the payment in the approximation proof.
Only STEEP, PLAIN, 5 and 20 remain. Build HP3D.StripFlexAfter6
from Lean and the linked chain ends below to recover this step.

Sixteen complete STEEP parts are included. The prefix reaches
12,828, with separate intervals 13,057–13,164 and 13,825–13,842
and the pilot 36,370. Use the L274 argument for each interval.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [1151](HP3D/StripFlex1Range1151.lean), [1279](HP3D/StripFlex1Range1279.lean), [1407](HP3D/StripFlex1Range1407.lean), [1535](HP3D/StripFlex1Range1535.lean), [1663](HP3D/StripFlex1Range1663.lean), [1791](HP3D/StripFlex1Range1791.lean), [1919](HP3D/StripFlex1Range1919.lean), [2047](HP3D/StripFlex1Range2047.lean), [2137](HP3D/StripFlex1Range2137.lean), [2193](HP3D/StripFlex1Range2193.lean), [2306](HP3D/StripFlex1Range2306.lean) | 12,955 / 60,520 | 6,632,960 | 24,335,068 | 1,152,302 |
| PLAIN | [1117](HP3D/StripFlex2Range1117.lean) | 6,708 / 15,335 | 3,434,496 | 8,912,015 | 700,653 |
| 5 | [1063](HP3D/StripFlex5Range1063.lean) | 6,385 / 10,890 | 3,269,120 | 9,633,817 | 612,680 |
| 6 | [1415](HP3D/StripFlex6Range1415.lean) | 8,496 / 8,496 | 4,349,826 | 10,622,542 | 804,572 |
| 20 | [967](HP3D/StripFlex20Range967.lean) | 5,809 / 15,907 | 2,974,208 | 8,774,816 | 521,967 |

Across the eight plans the proofs now cover 43,179 of
113,974 links with 22,107,070 instructions, 68,187,206
deposits and 4,051,602 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L278. Half of the numerical links checked

The first 25 STEEP parts cover all 19,200 links through the
end of [range 3199](HP3D/StripFlex1Range3199.lean).
The next part extends the prefix to 19,626. Three independent
intervals, 19,969–20,376, 20,737–21,060 and 21,505–21,576,
supply additional implications. Keep the pilot at 36,370
separate. As in L274, these intervals depend on the validity
of earlier inputs and cannot discharge a missing interval.

For PLAIN both pilots are in the prefix. For 5 and 20 the
extra pilot is still outside. Apply L271 at each new link and
append consecutive spans. Build the linked chain ends to
reproduce the totals. Both the number of links and the number
of instructions checked exceed half of the full set.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [2175](HP3D/StripFlex1Range2175.lean), [2303](HP3D/StripFlex1Range2303.lean), [2431](HP3D/StripFlex1Range2431.lean), [2559](HP3D/StripFlex1Range2559.lean), [2687](HP3D/StripFlex1Range2687.lean), [2815](HP3D/StripFlex1Range2815.lean), [2943](HP3D/StripFlex1Range2943.lean), [3071](HP3D/StripFlex1Range3071.lean), [3199](HP3D/StripFlex1Range3199.lean), [3270](HP3D/StripFlex1Range3270.lean), [3395](HP3D/StripFlex1Range3395.lean), [3509](HP3D/StripFlex1Range3509.lean), [3595](HP3D/StripFlex1Range3595.lean) | 20,431 / 60,520 | 10,460,672 | 39,996,403 | 1,731,932 |
| PLAIN | [1502](HP3D/StripFlex2Range1502.lean) | 9,018 / 15,335 | 4,617,216 | 12,038,808 | 917,325 |
| 5 | [1412](HP3D/StripFlex5Range1412.lean) | 8,479 / 10,890 | 4,341,248 | 12,868,937 | 788,851 |
| 20 | [1309](HP3D/StripFlex20Range1309.lean) | 7,861 / 15,907 | 4,024,832 | 12,016,694 | 683,011 |

Across the eight plans the proofs now cover 57,111 of
113,974 links with 29,240,254 instructions, 93,452,332
deposits and 5,185,119 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L279. Offer 5 for every finite gap word

[Range 1814](HP3D/StripFlex5Range1814.lean) closes the
last interval. The [assembly](HP3D/StripFlex5Paid.lean) joins
1,815 ranges to cover [1,10891). This supplies all 10,890
implications with 5,575,520 instructions, 16,667,333 deposits
and 964,091 exports. Including the 256 starts gives 964,347
summaries.

By induction on the group number each input to an implication
is justified by an initial record or an earlier fork. Apply the
[restart proof](HP3D/StripFlex5Restart.lean) to the resulting
exports. As in L264 the finite set of witnesses has a common
height bound. The local charge identity gives the payment for
invoice 5. [Packed.fold5](HP3D/StripFlexAfter5.lean) now
gives constants D and C independent of the finite list of n
gaps and a valid fold with at most (D+1)n straight runs whose
contact score S satisfies

    720n − 75G − 300R + 300T − 300W ≤ 200S + C.

On the binary flags for positive gaps, G, R, T and W count
1, 01, 111 and 1111 respectively, including overlaps.
A maximal run of m ones contributes max(m−2,0) to T and
max(m−3,0) to W. Thus the net last two terms award 300
exactly once per run of at least three ones.

[Packed.after_5](HP3D/StripFlexAfter5.lean) discharges the
corresponding hypothesis of after_6. Build HP3D.StripFlexAfter5
and the following range ends to reproduce this step. The first
36 STEEP parts are complete. The prefix reaches 28,344 with
additional intervals 28,417–28,722, 29,185–29,520 and
29,953–30,108 plus the pilot at 36,370. The separate intervals
have the L274 interpretation.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [3327](HP3D/StripFlex1Range3327.lean), [3455](HP3D/StripFlex1Range3455.lean), [3583](HP3D/StripFlex1Range3583.lean), [3711](HP3D/StripFlex1Range3711.lean), [3839](HP3D/StripFlex1Range3839.lean), [3967](HP3D/StripFlex1Range3967.lean), [4095](HP3D/StripFlex1Range4095.lean), [4223](HP3D/StripFlex1Range4223.lean), [4351](HP3D/StripFlex1Range4351.lean), [4479](HP3D/StripFlex1Range4479.lean), [4607](HP3D/StripFlex1Range4607.lean), [4723](HP3D/StripFlex1Range4723.lean), [4786](HP3D/StripFlex1Range4786.lean), [4919](HP3D/StripFlex1Range4919.lean), [5017](HP3D/StripFlex1Range5017.lean) | 29,143 / 60,520 | 14,921,216 | 58,498,689 | 2,381,458 |
| PLAIN | [1939](HP3D/StripFlex2Range1939.lean) | 11,640 / 15,335 | 5,959,680 | 15,725,275 | 1,155,179 |
| 5 | [1814](HP3D/StripFlex5Range1814.lean) | 10,890 / 10,890 | 5,575,520 | 16,667,333 | 964,091 |
| 20 | [1714](HP3D/StripFlex20Range1714.lean) | 10,291 / 15,907 | 5,268,992 | 15,835,402 | 882,784 |

Across the eight plans the proofs now cover 73,286 of
113,974 links with 37,521,694 instructions, 123,258,189
deposits and 6,447,512 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L280. STEEP covers both pilots

[Range 6061](HP3D/StripFlex1Range6061.lean) appends
three new links, the pilot at 36,370 and two further links.
The prefix now reaches 36,642, including all of the first
47 complete parts. Separate intervals certify 36,865–37,374,
37,633–37,962, 38,401–38,520 and 39,169–39,270.

As in L274 the remaining input hypotheses are precisely why
the checked intervals do not yet imply the STEEP payment.
PLAIN reaches 13,716 consecutively. Offer 20 includes the
prefix through 12,234 and the pilot at 12,955. Rebuild the
linked chain ends to recover these intervals.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [4735](HP3D/StripFlex1Range4735.lean), [4863](HP3D/StripFlex1Range4863.lean), [4991](HP3D/StripFlex1Range4991.lean), [5119](HP3D/StripFlex1Range5119.lean), [5247](HP3D/StripFlex1Range5247.lean), [5375](HP3D/StripFlex1Range5375.lean), [5503](HP3D/StripFlex1Range5503.lean), [5631](HP3D/StripFlex1Range5631.lean), [5759](HP3D/StripFlex1Range5759.lean), [5887](HP3D/StripFlex1Range5887.lean), [6015](HP3D/StripFlex1Range6015.lean), [6106](HP3D/StripFlex1Range6106.lean), [6228](HP3D/StripFlex1Range6228.lean), [6326](HP3D/StripFlex1Range6326.lean), [6419](HP3D/StripFlex1Range6419.lean), [6544](HP3D/StripFlex1Range6544.lean) | 37,704 / 60,520 | 19,304,448 | 76,964,965 | 2,998,106 |
| PLAIN | [2285](HP3D/StripFlex2Range2285.lean) | 13,716 / 15,335 | 7,022,592 | 18,660,199 | 1,325,547 |
| 20 | [2038](HP3D/StripFlex20Range2038.lean) | 12,235 / 15,907 | 6,264,320 | 18,814,957 | 1,035,667 |

Across the eight plans the proofs now cover 85,867 of
113,974 links with 43,963,166 instructions, 147,638,944
deposits and 7,387,411 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L281. PLAIN for every finite gap word

[Range 2555](HP3D/StripFlex2Range2555.lean) checks the
five final links 15,331–15,335. The [assembly](HP3D/StripFlex2Paid.lean)
joins 2,556 ranges to cover [1,15336). The 15,335 links account
for 7,851,250 instructions, 20,976,859 deposits and 1,434,035
exports. With the 256 starts this gives 1,434,291 summaries.

Induct on the group number. Each link receives genuine starts
or forks supplied by earlier links. Its exports are therefore
genuine too. The [restart proof](HP3D/StripFlex2Restart.lean)
covers each start with a fork and the finitely many heights
admit one common upper bound. This proves the local certificate.

The [base score proof](HP3D/StripFlexBase.lean) uses n flags,
G ones and F occurrences of 10, with no successor for the
last flag. PLAIN charges 920 per zero and 645 per one, less
112 per occurrence of 10. Induction on the flags therefore gives

    Dense.basic = 200(n − G) + 720n − 75G − 112F.

The same induction gives the STEEP bill as
200(n − G) + 744n − 138G − 145F. For either bill, a verified
certificate supplies constants D, K and income v with bill
at most 100v + K. Applying the physical strip estimate to
the attained score cancels 200(n − G). Take C equal to
222600 + 21200D + K. Thus [Packed.fold2](HP3D/StripFlexAfter2.lean)
gives a valid fold with at most (D+1)n straight runs and

    720n − 75G − 112F ≤ 200S + C.

[Packed.after_2](HP3D/StripFlexAfter2.lean) applies PLAIN.
It still needs STEEP and 20. The latter now covers 1–13,662
including its dense pilot. Rebuild HP3D.StripFlexAfter2 and
the linked ends of the unfinished chains.

| Plan | Last new range in each chain | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [6143](HP3D/StripFlex1Range6143.lean), [6271](HP3D/StripFlex1Range6271.lean), [6399](HP3D/StripFlex1Range6399.lean), [6527](HP3D/StripFlex1Range6527.lean), [6655](HP3D/StripFlex1Range6655.lean), [6783](HP3D/StripFlex1Range6783.lean), [6911](HP3D/StripFlex1Range6911.lean), [7039](HP3D/StripFlex1Range7039.lean), [7167](HP3D/StripFlex1Range7167.lean), [7270](HP3D/StripFlex1Range7270.lean), [7363](HP3D/StripFlex1Range7363.lean), [7477](HP3D/StripFlex1Range7477.lean), [7561](HP3D/StripFlex1Range7561.lean), [7683](HP3D/StripFlex1Range7683.lean) | 44,442 / 60,520 | 22,754,304 | 89,746,304 | 3,529,483 |
| PLAIN | [2555](HP3D/StripFlex2Range2555.lean) | 15,335 / 15,335 | 7,851,250 | 20,976,859 | 1,434,035 |
| 20 | [2276](HP3D/StripFlex20Range2276.lean) | 13,662 / 15,907 | 6,994,944 | 21,149,749 | 1,138,270 |

Across the eight plans the proofs now cover 95,651 of
113,974 links with 48,972,304 instructions, 165,071,735
deposits and 8,129,879 exports. Counts are cumulative and
include each pilot once. Use the L273 counter to list the indices.

## L281a. Recovered intervals and proof dependencies

The first 69 STEEP parts are consecutive. Each has 128 ranges
of six links, giving 69 × 128 × 6 = 52,992. For each part j
from 0 to 68 rebuild HP3D.StripFlex1Range followed by the
decimal value of 128j+127. The offer 20 chain now covers
2,611 consecutive ranges. As before, each link supplies an
implication from earlier summaries. Additional links are needed
to close the two graphs.

An interruption stopped the workers but preserved their completed
modules. Repeating a Lake target reuses the intact build cache
and checks any missing dependencies. Each part can also be built
from the committed sources without a cache of local modules.

The audit now traverses the kernel dependencies of
[after_2](HP3D/StripFlexAfter2.lean) first. For each completed
plan it requires every numbered link, the start and window
checks, the restart proof, the full interval and its payment.
It also requires the signed upper bound, the profile comparison,
the bounded-turns theorem and the search time proof. This test
runs before adding other local declarations to the traversal,
so importing an unused certificate cannot satisfy the test.

| Plan | Range reference | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [8831](HP3D/StripFlex1Range8831.lean) | 52,992 / 60,520 | 27,131,904 | 107,188,609 | 4,156,680 |
| 20 | [2610](HP3D/StripFlex20Range2610.lean) | 15,666 / 15,907 | 8,020,992 | 24,419,882 | 1,277,188 |

The cumulative totals across all eight plans are 106,205 of
113,974 links, 54,375,952 instructions, 185,784,173 deposits
and 8,895,994 exports. The [index counter](tools/strip_counts.py)
counts each pilot once. Starting with the proof alone, the
[Lean audit](Audit.lean) reaches 234,072 declarations
and checks the presence of all 37,547 links in the
6 completed plans.

## L282. Offer 20 for every finite gap word

[Range 2651](HP3D/StripFlex20Range2651.lean) supplies the
last link, 15,907. The [assembly](HP3D/StripFlex20Paid.lean)
joins all 2,652 ranges to cover [1,15908). The 1,287,886
exports and 256 starts give 1,288,142 summaries.

Induction on group number justifies all inputs and hence every
export. [The restart proof](HP3D/StripFlex20Restart.lean)
matches all 256 starts with genuine forks. A common bound on
the finitely many heights therefore suffices for all starts.
Apply the local charge identity for [invoice 20](HP3D/StripNine.lean).
With denominator 200, the charge for n flags is the raw value
plus 200 times the number of zero flags. The [physical score
lemma](HP3D/StripFiniteOffer.lean) cancels that last term.

Write G, R, T and W for counts of 1, 01, 111 and 1111 in the
positive-gap flags. Count every starting position, including
overlaps. Padding by zero on the right cannot add any of these
patterns since each ends in a one. [Packed.fold20](HP3D/StripFlexAfter20.lean)
gives fixed D, C and, for every gap list, a physical fold with
at most (D+1)n straight runs and score S satisfying

    720n + 368G − 958R − 387T − 56W ≤ 200S + C.

Rebuild HP3D.StripFlexAfter20. Its theorem after_20 needs
only STEEP. At this checkpoint the first 71 STEEP parts are
complete. The other checked chain ends are ranges 9181, 9303,
9421, 9511, 9618, 9741 and 9856. Each imports all earlier
ranges in its own part.

| Plan | Range reference | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [9856](HP3D/StripFlex1Range9856.lean) | 56,532 / 60,520 | 28,944,384 | 114,685,048 | 4,412,003 |
| 20 | [2651](HP3D/StripFlex20Range2651.lean) | 15,907 / 15,907 | 8,143,987 | 24,799,629 | 1,287,886 |

The cumulative totals across all eight plans are 109,986 of
113,974 links, 56,311,427 instructions, 193,660,359 deposits
and 9,162,015 exports. The [index counter](tools/strip_counts.py)
counts each pilot once. Starting with the proof alone, the
[Lean audit](Audit.lean) reaches 300,790 declarations
and checks the presence of all 53,454 links in the
7 completed plans.

## L282a. Every STEEP part has checked ranges

Parts 0–73 are complete. The remaining five chains end at
[9590](HP3D/StripFlex1Range9590.lean),
[9697](HP3D/StripFlex1Range9697.lean),
[9818](HP3D/StripFlex1Range9818.lean),
[9940](HP3D/StripFlex1Range9940.lean) and
[10028](HP3D/StripFlex1Range10028.lean). Each checked
range joins six implications. Within each part append them
in order as in L271. This gives coverage of 1–57,546,
57,601–58,188, 58,369–58,914, 59,137–59,646 and
59,905–60,174. The missing lengths are 54, 180, 222, 258
and 346. They sum to 1,060. A gap prevents applying induction
to all later ranges. The last five parts still need their ends
and the combined payment.

| Plan | Range reference | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [10028](HP3D/StripFlex1Range10028.lean) | 59,460 / 60,520 | 30,443,520 | 121,161,578 | 4,599,314 |

The cumulative totals across all eight plans are 112,914 of
113,974 links, 57,810,563 instructions, 200,136,889 deposits
and 9,349,326 exports. The [index counter](tools/strip_counts.py)
counts each pilot once. Starting with the proof alone, the
[Lean audit](Audit.lean) reaches 300,790 declarations
and checks the presence of all 53,454 links in the
7 completed plans.

## L283. STEEP and the unconditional theorem

[Range 10086](HP3D/StripFlex1Range10086.lean) gives
60,517–60,520. The first 78 parts each join 128 six-link
ranges. Part 78 joins 102 such ranges and this four-link end.
Thus 78 × 768 + 102 × 6 + 4 = 60,520. The [assembly](HP3D/StripFlex1Paid.lean)
proves the span [1,60521) using all 10,087 ranges. With the
256 starts we have 4,653,830 summaries.

Start the induction with the checked initial summaries. The
inputs of each link refer only to earlier groups, so the
verified implication proves its exports genuine. The
[restart proof](HP3D/StripFlex1Restart.lean) now provides a
genuine fork for every start. Bound the finitely many witness
heights by their maximum. As in L281 the STEEP charge is
200(n − G) + 744n − 138G − 145F, where G counts positive
gaps and F counts transitions from positive to zero. Subtract
200(n − G) using the physical strip bound. This proves
[Packed.fold1](HP3D/StripFlexAfter1.lean). For some fixed
D and C, every list of n gaps admits a physical fold with
at most (D+1)n straight runs and score S satisfying

    744n − 138G − 145F ≤ 200S + C.

The [previous reduction](HP3D/StripFlexAfter20.lean) has one
argument, a STEEP certificate. Supply W1.paid. The result is
[Packed.after_1](HP3D/StripFlexAfter1.lean) of type
[HP3D.ThreeQuarters](HP3D/Target.lean), with no hypotheses.
Rebuild HP3D.StripFlexAfter1 to check this implication and
all its inputs. The proof includes both physical branches,
the comparison with every competing fold and the polynomial
time bound for one deterministic single-tape machine.

| Plan | Range reference | Verified links | Instructions | Deposits | Exports |
|---|---|---:|---:|---:|---:|
| STEEP | [10086](HP3D/StripFlex1Range10086.lean) | 60,520 / 60,520 | 30,985,949 | 123,520,486 | 4,653,574 |

The cumulative totals across all eight plans are 113,974 of
113,974 links, 58,352,992 instructions, 202,495,797 deposits
and 9,403,586 exports. The [index counter](tools/strip_counts.py)
counts each pilot once. Starting with the proof alone, the
[Lean audit](Audit.lean) reaches 554,664 declarations
and checks the presence of all 113,974 links in the
8 completed plans.

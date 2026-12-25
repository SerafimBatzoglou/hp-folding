# Three fifths when H letters are isolated

**T2.** In the [same model](README.md), the deterministic
[algorithm](promote.py) achieves at least three fifths of optimum
on every finite string with no HH. No restriction is made on
the P runs. This replaces the four-sevenths bound for this class.
The proof uses only ten local rules. It does not require a
finite-size correction by exhaustive folding.

## The opening and the extra contact

Use the [rhombus](README.md#a-rhombus-and-a-column) through the
fourth H. There are five H edges. With fewer than four H letters
the earlier construction is optimal, and with four it already pays
five against an upper bound of eight from (2). Assume there are
\(h\ge5\) H letters.

Continue along the column \(x=1\) starting at height 1.
A move from height i to \(i+1\) normally consumes one positive
gap. A **promotion** consumes two, putting the intervening H
at a common neighbor of the two column sites and forming a
triangle. The first move will be ordinary. This ensures that
the H at \((1,2)\) neighbors the very first H at \((0,1)\).

Every H edge scores. The initial five edges, the extra edge just
identified, one edge per ordinary move and three per promotion
give a score of at least
\[
                         h+2+t,
\]
where t counts promotions. Indeed the moves consume \(h-4\)
gaps in all. Finish with the suffix along the column above the
last H.

## Rows reserved on either side

Index the horizontal rays on the left by their height and those
on the right by their height minus one. Thus ray i on either
side contains the common neighbor of the column sites at i and
\(i+1\). Write S for one P and L for at least two P's.

* S needs ray i. L can use rays \(i-1,i\) or \(i,i+1\) on one
  side by the two-column routing rule in the first note.
* A promotion of SS, SL or LS needs rays \(i-1,i,i+1\) on
  one side. Here is the exact path. Work in coordinates
  \((u,v)\mapsto(1+v,i+u)\) and first use the left side.
  The H sites are \((0,0),(0,-1),(1,0)\).
  For a P count a on the first leg put \(k=\lfloor a/2\rfloor+1\).
  Use the k sites in column \(-1\) at depths 1 through k, then
  column 0 at depths \(1+a-k\) down through 2. Depth d means
  coordinate \(v=-d\). For the second count b use column 0 at
  depths 2 through \(1+\lfloor b/2\rfloor\), then column 1 at
  depths \(\lceil b/2\rceil\) down through 1. An empty range
  contributes nothing. At both switches the change in v is
  0 or 1 while u increases by one. When a or b equals one its
  leg is the single point in the outside column. Thus at most
  one leg uses column 0 below the tip. For the right side swap
  a and b, reverse the path and map \((u,v)\) to \((1-u,-v)\).

Each side records its first available ray relative to i, clipped
from below at \(-1\) because we never need older rays. The
initial pair is \((1,0)\). Indeed the opening uses heights at
most 1 to either side. If a reservation relative to i is
\([l,r]\), require that the recorded value be at most l, then
replace it by r since the next move starts at \(i+1\).
On the other side decrease the record by one with floor \(-1\).
These rules imply disjointness of all interiors. The first
promotion is impossible at the initial pair, so the extra
contact above is guaranteed.

## A ten-rule certificate

At every move both records are at most 1 and at least one is
at most zero. At a block boundary name the sides A and B so
that their pair is coordinatewise at most \((1,0)\). This is
possible initially and after any legal block. Smaller records
only give more choices.

In the following table A or B takes one gap on the indicated
side, using relative ray 0 for S or rays 0 and 1 for L.
Lower case uses rays \(-1,0\) for L. A star takes two gaps
as a promotion on side B. The last column is the record pair
after starting at \((1,0)\), before any interchange of sides.

| Prefix | Actions | Final pair |
|---|---|---|
| L | B | (0,1) |
| SLL | BAB | (0,1) |
| SSSS | BA* | (-1,1) |
| SSSL | BA* | (-1,1) |
| SSLS | BA* | (-1,1) |
| SLSS | BA* | (0,1) |
| SLSL | BA* | (0,1) |
| SSLLS | BAA* | (0,1) |
| SSLLLS | BAba* | (-1,1) |
| SSLLLL | BABABA | (1,0) |

These prefixes partition every possible six-letter continuation.
Each pays at least \(2m-3q\) in units of ten per star,
where m is the number of gaps and q the number of long gaps in
that prefix. If no prefix is available at the end, the remainder
is empty or one of S, SS, SL, SSS, SSL, SLS, SSLL, SSLLL.
Each has \(2m-3q\le6\). Read such a remainder by ordinary
moves on alternating sides starting with B. Therefore if L
now denotes the long gap count in the entire input,
\[
                       10t\ge 2(h-4)-3L-6.
\]
The earlier [bound (2)](README.md#an-endpoint-aware-conflict-bound)
implies
\[
 10\,\mathrm{score}\ge12h+6-3L\ge6\,\mathrm{OPT}.
\]

The implementation maximizes t by keeping the best number of
promotions for each prefix and record pair. Prefixes with
different numbers of promotions can finish at different heights,
but the records are relative and suffice for the same next
moves at every height. Thus it can always match the table.
There are only nine pairs and each transition consumes one or
two gaps. Constructing the fold takes linear time. As in the
first note, comparing scores also has a deterministic polynomial
implementation. For inputs with consecutive H letters the code
falls back to the earlier rhombus if a zero occurs in the suffix.

## Validation

Run `python3 -B promotion_check.py`. It tests the ten rules by a
separate transition implementation, checks the two implementations
on every pair of records and length category, and verifies the
coverage and terminal calculation. It also checks the two legs
for both orientations and counts up to 99 plus 1,000 and 1,001.
Full walk checks include 8,184 binary gap signatures with three
through twelve gaps, and 21,844 lists over lengths 1, 2, 3 and 6
with polar tails. The proof above is for arbitrary lengths.

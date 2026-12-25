# An extra contact from the two endpoints

**Theorem.** For the ordinary free-end square HP problem, suppose
there is no HH and the H sites of one parity X are at pairwise
index distances at least four. Write Y for the other parity.
It suffices for the exact \(3/8\) guarantee of [solve.best](solve.py)
that either

* every Y has a Y two indices away, or
* X spacings are at least six, with no Y having both an X three
  indices earlier and an X three indices later.

All distances are linear. In particular X spacings of at least
eight suffice with **arbitrary** Y spacings and arbitrary X-Y
distances other than one. The second alternative closes the
free-end exception in [the earlier result](BALANCE_ENDS.md)
and also permits X-Y distances of three. The first alternative
was proved in [PIVOT.md](PIVOT.md).

## Joining the ends

Let a word of even length \(n\ge4\) have H's at positions zero
and \(n-1\). For a selection of H sites in
\(\{2,\ldots,n-3\}\) with no two consecutive and with X spacings
at least four, there is a fold scoring at least
\[
                      1+F-\min(I,C+J).
\]
Here \(F,I,C,J\) are the nested matching and three charges of
[PIVOT.md](PIVOT.md#a-quantitative-statement-on-arbitrary-inputs),
all evaluated on the selection alone.

Indeed, draw the even circle of **original** residues with no
padding. Every advance between selected sites crossing from the
last index to the first has length at least \(2+1+2=5\).
This is exactly the seam property used in the three-state proof.
No seam can create a short X pair, an adjacent pair, or a charge
at distance three or four. Thus all the promised contacts among
selected sites still hold. The bond used to close the circle
between positions zero and \(n-1\) becomes one more contact when
we return to the linear problem. Its endpoints were unselected,
and they are nonconsecutive in the original chain. If \(F=0\)
a rectangle of width one and height \(n/2-1\) provides this
contact directly. The construction [joined](pivot.py) retains
the quadratic matching time bound.

## Applying the extra contact

In the second alternative of the theorem the two charges \(C,J\)
are both zero. Use all H sites with the padded construction.
The [numerical argument](BALANCE.md#consequences-for-square-hp)
applies because every pair of its maximum matching is attained.
The case of two Y endpoints with one extra X uses the
[saturation argument](BALANCE_ENDS.md#the-endpoint-obstruction),
which only needs the absence of HH and of X spacings of two.
Two extra X's use the [two-run calculation](BALANCE_ENDS.md#two-extra-xs),
which only needs the token counts and attainment of the matching.

This leaves equal counts \(m=4k+1\) and two H endpoints of
opposite parities. The word has even length. With \(k=0\) a
single contact gives the result. For \(k\ge1\), omit both endpoints
from the selection. No HH ensures that the remaining H's lie in
the required interval. Deletion cannot create a new pair at
distance four or a new configuration counted by \(J\), since
distances are measured before deletion. The remaining \(4k\)
sites of each parity give \(8k\) X tokens and \(4k\) Y tokens.
By the [strict two-to-one bound](BALANCE.md), \(F>3k\). Joining
the endpoints therefore gives at least
\[
                       1+(3k+1)=3k+2 .
\]
The optimum is at most \(2m+1=8k+3\) by the degree bound, and
\(3(8k+3)/8=3k+9/8<3k+2\). This finishes the proof. It uses
the strict inequality on a smaller matching and does not require
any improvement to its constant.

## Checks

[check_joined.py](check_joined.py) tests all eligible selections
and parity choices through even length 22, with the two residues
next to the endpoints also labeled H. It adds 500 balanced tests
of the endpoint case and 400 tests allowing charges. It checks
the walks and recomputes nonconsecutive contacts directly from
index pairs, separating the endpoint contact from selected pairs.
On 12,380 walks it verified 40,639 inner contacts and all 12,380
endpoint contacts. In 233 examples the number of inner contacts
was strictly smaller than the unrestricted token maximum.
These figures are for the original endpoint construction at
commit a446288. With the subsequent [square improvement](SHARE.md)
the same test gives 41,200 inner contacts and only 83 such examples.
Reproduction commands are in [STATUS.md](STATUS.md#reproduction).

# Choosing both parities and allowing an omitted H

**Update.** [S65](FLANK.md) only needs one of the flanking
gaps to be at least five. The quadratic selection routine now
uses this relaxation.

**Update.** [S63](SHARPEN.md) improves both count bounds and
settles more one-omission cases. The selector now uses the stronger
bounds. The original numerical statements below remain valid.

The input is a finite linear HP string on the four-neighbor square
grid. Write \(m\) for its smaller count of H's by index parity and
\(U=\min_i(2h_i+e_i)\), where \(h_i\) and \(e_i\) count H sites and H
endpoints of each parity. Then \(\mathrm{OPT}\le U\le2m+2\).
We count nonconsecutive adjacent H pairs and allow both ends to be free.

**One-omission theorem.** Suppose that after ignoring at most one H,
the remaining H sites satisfy the [S59 condition](HOOK_PAIRS.md)
on the padded circle for some choice of X. Then the polynomial-time
[solver](solve.py) gives at least \(3\,\mathrm{OPT}/8\) if any of
the following holds.

* The original parity counts are equal.
* \(U\le 2m\), or the endpoints are H's of opposite parity.
* \(m\equiv3\pmod4\).

In particular this covers balanced words with no HH for which
all HPH occurrences on one parity share one H, with no restriction
on HPH on the other parity. It also allows HH. Ignoring an H
never shortens the word or changes the parity of any site.

**Selection theorem.** On arbitrary inputs the algorithm optimizes
the numerical score guarantee (2) below over *all* legal selections,
including both parity choices and the optional unpadded closure.
The additional time and space are quadratic in the input length.
For example, if \(m\ge27\) and some padded selection has smaller
count at least \(9m/10\) and larger count at least twice its
smaller count, the solver attains three eighths, with no conditions
on unselected sites. The unrestricted target remains open.

## The guarantee from two counts

A selection consists of H sites at their original indices. Add
four P's if the word length is even or five if odd to make the
padded circle. In the unpadded variant require an even word
length at least four, both endpoints H and a gap of at least
three from the last selected site across the seam to the first.
In both variants require no selected sites consecutive on the
circle. Call one index parity X and the other Y. Between successive
selected Y's, either successive selected X sites have gaps at least
four, or there are exactly two of them, a pair two steps apart
with at least five steps to the flanking Y on either side.

Write \(x,y\) for the selected counts of X,Y, assumed positive.
Use [S61](SURPLUS.md) with \(s\) greedily grouped Y pairs of
gap two, \(\ell=y-2s\) singletons and \(B=y-s\) partner units.
Let \(a=\max(x,B)\), \(q=\min(x,B)\) and
\[
                   f=\left\lceil\frac{q(2a-q+1)}{2a}\right\rceil .
\]
Define \(h(x,y,s)\) as the maximum of the following bounds,
including conditional entries only when applicable.
\[
\begin{array}{ll}
3f,\quad 4f-\ell,\quad
\lceil(3q+\min(q,s))/2\rceil & \text{always},\\
3(q+1)/2+1 & q\text{ odd and }s>0,\\
\left\lceil
 \big(2x(3B+s)-4B^2+\ell^2+3B\big)/(2x)
\right\rceil & x>B .
\end{array}                                                     \tag{1}
\]
All entries bound the maximum nested matching weight \(H\) from
below in half-contact units. Indeed an unweighted matching of
\(f\) pairs exists by S61 at unequal token counts, or the
[strict balanced result](STRICT.md) for equal counts including the
trivial single pair. At most \(\ell\) of these pairs are light.
For the third entry take \(q\) centers and \(q\) units with as many
S's as possible. Split these \(2q\) tokens into equal halves.
Each half's partners can be matched in reverse order against the
other half's X's by equality of the counts. The two weights sum to
\(3q+\min(q,s)\). For the odd entry use the [S49 argument](JUNCTION_WEIGHT.md#enough-units)
on the same sublist. Two windows of length \(q\), starting and
ending at an S respectively, together count at least \(q\)
partners including that S twice. One gives \((q+1)/2\) or more
partners including the S. The last entry is S61 with \(C\ge B\).

Set \(h_0=\min_{0\le s\le\lfloor y/2\rfloor} h(x,y,s)\). Our
guarantee, rounded in *whole contacts*, is
\[
 g(x,y)=\max\left\{\left\lfloor h_0/2\right\rfloor,
   \min\left(y,\left\lfloor3(\lceil x/2\rceil+1)/2\right\rfloor,
          \left\lceil h_0/2\right\rceil\right)\right\}.           \tag{2}
\]
This follows directly from the [S59 floor construction](HOOK_PAIRS.md)
and [S60 weighted test](INSIDE.md#a-stronger-weighted-drawing-test).
On the unpadded circle add **one** to (2). The contact between
endpoints obtained by opening the cycle is distinct from every
claimed edge. Indeed a seam gap of at least three precludes selecting
both endpoints, and the drawing only credits nonconsecutive edges
on the circle, including in the hook moves.

For a fixed \(x\), (2) is nondecreasing in \(y\). Compare an entry
with \(s>0\) at \(y\) to \(s-1\) at \(y-1\). This keeps \(B\)
fixed and the new \(\ell\) at the larger \(y\) is one smaller.
Every term is nondecreasing, including the final numerator which
increases by \(2x-2\ell-1>0\) when present, with \(\ell\) at the
larger \(y\). When \(s=0\), (1) equals \(3f\) since \(f\le B\)
and the last entry before rounding is exactly three times the
unrounded bound on \(f\). As \(B\) increases through \(x\), the
unrounded expression increases up to \((x+1)/2\) and then
is \(x-x(x-1)/(2B)\), also nondecreasing. Taking the minimum
preserves the comparison. Set the guarantee to zero for empty colors.

### Useful consequences

Let \(z=\min(x,y)\). The [S60](INSIDE.md) and [S61](SURPLUS.md)
numerical arguments use just the bounds in (1), so
\[
       g>3z/4,\qquad
       x\ne y\ \Longrightarrow\ g\ge\min(y,\lceil3(z+1)/4\rceil).
                                                                    \tag{3}
\]
For clarity at equal counts, \(B=x\) gives \(3f>3x/2\) and
\(B<x\) gives \(2xH\ge3x^2+3B\) from (1). Thus \(h_0>3x/2\)
and the two other caps in (2) also exceed \(3x/4\).

We need a strict improvement on one side:
\[
                         x<y\quad\Longrightarrow\quad
                         g(x,y)>3(x+1)/4 .                        \tag{4}
\]
Only \(x=4k+3\) needs attention by (3). We prove
\(h_0>3(x+1)/2\). When \(B<x\), equation (5) of S61 has
\(D+3B>3x\). At \(B=x\), \(s>0\), so use the odd entry.
At \(B>x\) the unrounded bound on \(f\) is at least
\(x-x(x-1)/(2(x+1))>(x+1)/2\) since \(x>1\). In (2) both
caps allow \(3k+4\), proving (4).

For the density example, let the larger count be at least \(2z\).
If \(x\ge2y\), equation (5) of S61 gives \(2h_0\ge 3y+y/2\).
If \(y\ge2x\), then \(B\ge x\). Either \(s\ge x/2\), so
the balanced sublist bound gives \(2h\ge 3x+x/2\), or
\(B>3x/2\), giving \(f\ge2x/3\). Consequently
\(2h_0\ge 7z/2\ge 63m/20>3m+4\) for \(m\ge27\). Since \(h_0\)
is integral this gives \(\lfloor h_0/2\rfloor\ge
\lceil3(m+1)/4\rceil\), as required.

## Finding the best selection

[selection.py](selection.py) scans the actual residues. Just before
a position record the distance from the last selected H capped at
five, and one of four tags.

| Tag | Meaning |
|---|---|
| Y | The last site is Y. |
| A | Just one X follows the previous Y, with gap at least five. |
| X | The current ordinary X run cannot acquire a two-step pair. |
| T | The current run is a two-step pair. |

Skip freely. Take only H sites at gap at least two. A Y resets
the tag to Y, requiring gap at least five after T. An X after Y
sets A for a gap at least five and X otherwise. An X after A or
X sets X at gap at least four. At gap two it requires A and sets
T. An X after T is forbidden. An X–X gap is even because the
circle has even length. After taking a site, the next distance
is one, and after skipping increase it by one up to the cap.

Enumerate the initial tag and distance, requiring the identical
state at the end. The padded case starts at distance five.
At the first take require a gap of at least three, enforcing the
additional seam condition. Any legal selection with both colors
induces such a traversal. Conversely in an accepting traversal
the actual Y's reset the tag and each take resets the distance.
Thus a full circuit establishes the stated meanings even at the
seam. Discard final records missing either color.

For each initial state, current state and X count retain the
maximum Y count and a trace. This is safe because future moves
are the same and (2) is nondecreasing in that count. A prefix
with no takes has an additional restriction at the first take.
A positive Y count dominating such an empty prefix has already
discharged that restriction. There are constantly many states
per X count and at most linearly many counts at each position.
Evaluating (1) for all possible \(s\) at each surviving final
X count and drawing a best trace preserve quadratic time and space.

[solve.best](solve.py) needs this additional optimization only
when earlier candidates fall short of \(3U/8\). Its early return
on the three-arm family is exact. The direct optimizer returns the
value and witness even when an earlier solver already suffices.

## Proof of the one-omission theorem

Use the [unrestricted small-count theorem](UNIVERSAL.md) for
\(m\le3\). Assume \(m\ge4\). The full-list case follows
from S61, so ignore one H. The two retained counts are at least
\(m-1\), and at most one can be that small. Thus (3) gives at
least \(\lceil3m/4\rceil\) contacts. To check the cap by \(y\)
when one site is missing, \(m-1\ge\lceil3m/4\rceil\) for \(m\ge4\).
This suffices at \(U\le2m\) or
\(m\equiv3\bmod4\).

Suppose both endpoints are H of opposite parity. Reverse the
description if necessary so position zero is X and the last
position Y. Keep the original indices throughout.

* If the X endpoint is selected, remove it from the selection.
* If it was already omitted and the Y at index one is selected,
  remove that Y.
* If zero was already omitted and two is the start of a short
  X pair, remove X at two. It cannot be adjacent to a selected Y
  at one.
* If none of the three rules apply, keep the selection.

This is a legal unpadded selection. If the endpoint Y was omitted
originally, the first remaining site has index at least two and
the last is at most \(n-2\). The new seam gap is at least four
and any opposite-parity gap there is at least five. No two X runs
are joined by removing an X. If the endpoint Y remains, the
first remaining index is again at least two. Only a first X
at index two could have a flanking Y gap below five relevant to
a short pair. When X at zero was selected, that X at two already
belonged to the short pair with zero and is now alone. When X at
zero was originally omitted, the pair starting at two might instead
have been allowed by the padding. The third rule leaves only its
second X, at gap five from the endpoint Y.
If Y at one was removed, it was the first Y after the endpoint
Y on the circle with no selected X between them. Its removal
preserves all other pair conditions. In all cases we lose at
most one additional site. Reversing the description does not
change either the cyclic condition or the seam gap.

If both counts are still at least \(m-1\), (3) gives strictly more
than \(3(m-1)/4\). The only way a count drops to \(m-2\) is when
both ignored sites are X. In that case (4) gives the same strict
inequality. Opening the seam now gives at least
\[
                  2+\lfloor3(m-1)/4\rfloor
                        \ \ge\ \lceil3(2m+1)/8\rceil.
\]
This covers opposite H endpoints. With equal original counts,
\(U>2m\) requires exactly those endpoints, finishing the proof.

## Reproduction

~~~
python3 check_selection.py
python3 audit_selection.py
python3 audit_seam_selection.py
python3 check_small.py 15
~~~

* [Direct subset enumeration](check_selection.py) compared all 10,188
  tables and 14,304 traces for every input through length ten and
  500 longer inputs. It reconstructed 2,258 optimizer walks including
  849 that omitted H's on both parities.
* [The numerical and physical audit](audit_selection.py) checked
  1,530,000 count triples and 86,516 independent matching optima.
  Of 480 balanced one-omission walks with opposite H endpoints, 450
  were outside full-list S59, 202 had an endpoint HH, and 269 used
  selections omitting two H sites.
* [The seam audit](audit_seam_selection.py) checked 60,882 selections
  including 705 with the omitted initial H followed by a short pair
  starting at index two. It also drew 900 walks, 180 per boundary case.
* With the optimizer included, [the full solver](solve.py) again
  passed all 65,520 comparisons against exact optima at lengths four
  through fifteen. The smallest observed positive-optimum ratio was
  one half. This is a finite observation.

The checks supplement the proof, pending external review and formal
verification.

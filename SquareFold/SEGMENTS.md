# A reflection bound allowing arbitrary runs, even singletons

Work on the four-neighbor square lattice with a linear HP word and
two free ends. Count only nonconsecutive H contacts. Write \(m\)
for the smaller number of H's of either index parity. If \(m=0\),
the optimum is zero. Otherwise list the H's circularly, giving each
its index parity as color. As in [MIXED_RUNS.md](MIXED_RUNS.md)
write the maximal run sizes \(x_0,y_0,\ldots,x_{r-1},y_{r-1}\)
and put \(Z=\sum_{i,j}\min(x_i,y_j)\). A boundary is marked when
its two H's are consecutive on the original backbone. Among the
boundaries preceding runs of each color \(b\), write \(h_b\) for
the number of marks and \(\ell_b=r-h_b\) for the remaining count.

**Theorem.** With no restrictions on run sizes, gaps, ends or
surplus H's, the polynomial algorithm [segments.py](segments.py)
returns a fold of score at least
\[
 \boxed{\left\lceil\frac1r\left(
 Z+\sum_{b=0}^1\left(\frac{\ell_b(\ell_b-1)}4
                -\frac{h_b\ell_b}3-h_b\right)\right)\right\rceil.}       \tag{1}
\]
In particular [solve.best](solve.py) achieves three eighths of optimum

* for **every** input with all parity runs singletons, and
* if all runs have size one or two and **either**
  \(r\ge130\) **or** \(m\ge178\), as well as for \(m\le16\).

The bound (1) is useful on many additional inputs. It does not imply
the unrestricted three-eighths result.

## Reflections and switches

Use the \(r\) reflections of [MIXED_RUNS.md](MIXED_RUNS.md), pairing
run \(s+k\) with \(s-1-k\) modulo \(2r\) for \(0\le k<r\) at cut
\(s\). Call each paired set of runs a block. Its \(q\) rungs use
the shorter length \(q\) on both arms, going away from the cut.
An unused H is always physically drawn. Let \(S\) be the sum of
these lengths and \(C\) the number of marks at the two cap boundaries
\(s,s+r\). Classify the \(r-1\) internal switches by the two
**original** boundary marks at \(s+k,s-k\).

* G has neither mark.
* M has one.
* U has both.

Write \(G,M\) also for their counts. We will prove a score of at least
\[
                        S-C+G/2-M/3 .                            \tag{2}
\]
The switch letters refer to changes of color in the H list. They
are separate from the letters denoting geometric moves below.

Append the usual two or three P's. Rungs within a block have even
advances of at least two on both arms, and a change of block has
two odd advances. Use the [nested rung moves](CHAIN.md#rung-paths).
Each retained rung earns one except a unit cap. A marked cap
boundary may cease to give a unit cap if unused H's intervene.
No other rung can be covalent. As in [the previous construction](MIXED_RUNS.md)
a unit cap is a single horizontal backbone edge and the additional
contacts of B and Z are still noncovalent.

We measure a gain relative to keeping every rung. Dropping a rung
costs one. Use ordinary even links within each block unless otherwise
specified. They preserve clear rays and also work from spent.
We use the following rules.

* P resets to clear from either state on two unit advances or on
  two odd advances at least three.
* From clear, B on odd advances earns one per nonunit side and
  leaves spent. When we say B on M we only use the fact that at
  least one side is nonunit. If the other side also becomes long,
  all the same lower bounds apply.
* Z on two even advances earns one from clear and leaves spent.
* Dropping the last rung before a switch or the first after it,
  from a block of size at least two, lengthens both advances by
  positive even amounts. This **repair** permits P at cost one.
* Bypassing a singleton block between two switches makes an even
  step. A link costs one net and preserves clear rays if supplied.
  A Z from clear breaks even. Bypassing two singleton blocks between
  three switches gives two odd advances of at least three. P then
  costs two net, or B from clear breaks even.

The last two rules use only the parity and minimum lengths of the
advances. No actual residues are deleted.

## A string of M and G switches

Consider a consecutive string of switches where both advances on
every G are at least three, and at least one advance on every M is
at least three. Block lengths are arbitrary positive integers.
Start clear. Neither the first nor the last block needs to be
shortened in the following construction. We can gain at least
\[
                          G/2-M/4.                                 \tag{3}
\]
The final state may be spent.

Here are the details of the grouping. An MM pair from clear can
finish clear for gain at least \(-1\), or finish in an arbitrary
state for gain at least zero. If the intervening block is a
singleton, bypass it by an even link or Z respectively. Otherwise
take B and repair the second switch by dropping the tail of the
intervening block. This gives zero gain and finishes clear.

At the start of the unprocessed string, take the first applicable
complete group in the following table. All these groups finish clear.
The stated gains are lower bounds.

| Group | Gain | Construction |
|---|---:|---|
| MG | 1 | B then P |
| MMG | 0 | MM with arbitrary output then P |
| MMMG | 0 | The terminal MMM rule below followed by P |
| MMMM | −1 | Four-switch rule below |
| GG | 2 | B then P |
| GMG | 1 | P then MG |
| GMMG | 1 | Terminal GMM below followed by P |
| GMMM | 0 | Four-switch rule below |

If none applies the whole remaining string is one of the following
terminal groups, or empty.

| Group | Gain | Construction |
|---|---:|---|
| M | 1 | B |
| MM | 0 | MM with arbitrary output |
| MMM | 0 | If the middle switch can be repaired from either neighboring block, take B, repair, B. Otherwise bypass both singleton blocks by B |
| G | 2 | B |
| GM | 1 | P then B |
| GMM | 1 | B on G. If the block between the M's is a singleton, bypass it by a link. Otherwise repair the first M from that block, then take B |

For the two four-switch rules number the three intervening blocks
1 through 3.

* **MMMM.** If block 1 or 3 has size at least two, use two MM
  pairs finishing clear. One breaks even. Otherwise, if block 2
  has size at least two, use B, repair the second switch by dropping
  the first rung of block 2, and finish with MM returning clear.
  If all three are singletons, take B on the first switch and P
  bypassing blocks 2 and 3.
* **GMMM.** Take B on G for two. If block 1 or 2 has size at least
  two, repair the second switch from that block and finish with MM
  returning clear. Otherwise, if block 3 has size at least two,
  bypass block 2 by a link and repair the fourth switch from block 3.
  If all three are singletons use P bypassing blocks 2 and 3.

Every row meets (3). The choice of group uses at most four switches
of look-ahead. Since complete groups leave both rays free and their
end blocks intact, they concatenate. When a terminal group is used,
we can finish with a cap or a switch restoring clear rays.

## Keeping unit switches in the presence of singletons

An unequal block with \(q=1\) can require a choice between the
first and last H of its longer run. We cannot simply assume that
every U retains both its unit advances. Instead reserve a set of
nonadjacent U switches. On each maximal consecutive U string do
the following.

* Reserve its last switch.
* Also reserve every other switch from its first through its
  third-to-last, starting with the first.

Thus a U string of length one is reserved. Length two has just its
second switch reserved. Length at least three has both extreme
switches reserved and at most two unreserved switches in any
internal gap. Nonadjacency makes all these choices possible.
For \(q=1\) use the last H of each arm if its outgoing switch is
reserved, and otherwise use the first. For \(q\ge2\) use the first
\(q-1\) and last H on each arm. Every reserved switch now has both
unit advances and hence resets via P.

Within a U string of length at least three, between two reserved
switches there are at most two switches of any actual types. A
two-unit switch resets for free. One remaining switch can take B
and two can take the MM rule with arbitrary output. This costs
nothing net, and the next reserved switch restores clear rays.

It remains to check a string of M and G switches just before a
U string of length two. There can be one extra unreserved switch
at its end. If this extra switch still has both unit advances, take P.
Otherwise treat it as one additional M in (3). For \(M\ge3\),
\[
                 G/2-(M+1)/4\ \ge\ G/2-M/3 .
\]
For \(M=0,1,2\) the integer gain is at least
\(\lceil(2G-M-1)/4\rceil\). This suffices except possibly for
\(M=1\) and odd \(G\). In that case the extended string is
\(G^a M G^b M\) with \(a+b\) odd. If \(a\) is odd, pair the initial
G's except the last. For \(b=0\) take the terminal GMM on the last
G together with both M's, for total gain at least \(a\). For even
\(b\ge2\) use P on the last initial G, then MG, pairs GG and the
terminal GM, for total gain at least \(a+b-1\). If \(a\) is even, use GG pairs on that
prefix, then MG, GG pairs and a final B on M. In either case the
gain is at least \((G+1)/2\). Thus the extra switch is covered.
The same argument permits an empty preceding string.

This proves (2) with every endpoint choice justified. The program
optimizes over steps retaining or bypassing at most two intervening
rungs and records one clear-ray bit. All preceding schedules lie
in this search. At each cut it keeps the first and last rungs and
subtracts only actual covalent rungs. It chooses the best result
and reconstructs the walk. It takes \(O(rh+n)\) time for \(h\) H's
and \(n\) letters, with \(O(n)\) working space.

## Summation and corollaries

As proved in [MIXED_RUNS.md](MIXED_RUNS.md#sum-over-cuts), over all
cuts every opposite pair of runs meets once, every boundary is a
cap once, and each unordered pair of distinct boundaries of the
same parity occurs in one switch. Summing (2) and taking the best
integer score gives (1).

In twelfths the correction in (1) for one color is
\[
        7\ell^2+(9-4r)\ell-12r .
\]
Completing the square gives the simpler bound
\[
                V\ \ge\ Z/r-2r/21-11/7-27/(56r).
\]
For all singletons, \(Z=r^2,\ r=m\). At \(m\ge17\) the last bound
exceeds \(3m/4+3/4\), enough by the degree bound. For smaller
\(m\) use [UNIVERSAL.md](UNIVERSAL.md).

For sizes one or two, write \(e=0\) for equal totals and \(e=1\)
otherwise. We have \(Z\ge r^2+(m-r)(m+e-r)\), by counting each
meeting of two size-two runs. Hence
\[
 V-3m/4\ \ge\ \frac{19r}{1344}
        +\frac{(m-11r/8)^2}{r}-\frac{11}{7}-\frac{27}{56r}.
\]
For \(r\ge170\) this exceeds \(3/4\). For \(1\le r<170\) and
\(\max(17,r)\le m\le2r\), [check_segments.py](check_segments.py)
minimizes the twelfths correction over integers \(0\le\ell\le r\)
and tests both possible values of \(e\) with \(m+e\le2r\).
The required integer score is \(\lceil(6m+3+3e)/8\rceil\).
Only 1,766 triples escape this coarse estimate, all with
\(10\le r\le129\) and \(17\le m\le177\). They may still pass (1)
with the actual marks or satisfy other proved criteria. This gives
the claimed sufficient conditions.

The same script checks 429,415 drawings from 92,262 words. It
verifies every credited edge, injectivity, unit steps, the cut
bound and the sum of the bounds against direct counts. See
[STATUS.md](STATUS.md#reproduction) for the commands.

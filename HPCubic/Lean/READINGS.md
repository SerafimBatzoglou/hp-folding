# Balanced input and opposite readings

The input is an arbitrary word. The [retention rule](CubicHP/Retention.lean)
uses the priority in [cyclic.retain_turns](../cyclic.py). All positions
are zero based. Call consecutive H's in the ordered H list a switch
if the first is at an even position and the second at an odd position.

**Retention.** Every H can have only one immediate predecessor and
only one immediate successor in the H list. No H is both endpoints
of different switches since the parities would disagree. Pairing
the two endpoints therefore gives a bijection. Let its size be d.
Both parity pools contain at least d members, so \(d\le k\), where
k is the smaller pool size. Keep every endpoint. In each of the two
pools keep a remaining H precisely when fewer than \(k-d\) remaining
H's of its parity precede it. By induction on the prefix length the
number added is the minimum of this quota and the number available.
Thus exactly k of each parity survive.

[Tally](CubicHP/Tally.lean) counts occurrences of a predicate before
a given position. For zero-based rank r the timestamp is the number
of positions j for which the count through j is at most r. It equals
the backbone length when r is absent. At a valid rank this formula
inverts the prefix count at a kept position. In particular the \(2k\)
timestamps are strictly increasing, each indexes an original H, and
reindexing by rank preserves both parity counts. P's and unused H's
still occupy their full spacings.

**Rotation.** Take \(L=N+2+(N\bmod 2)\), where N is the word length.
Let E(i) count the even stamps in the first i. The pivot is the first
minimum of \(2E(i)-i\). To compute it using natural numbers maximize
\(2k+i-2E(i)\) in reverse index order, breaking ties in favor of the
last index visited. This expression is nonnegative since \(E(i)\le
i\le 2k\). For \(k>0\) the selected pivot is strictly below \(2k\),
since both endpoints have height zero. Start there, adding L to the
timestamps after wraparound. [Pivot](CubicHP/Pivot.lean) verifies that
all original ranks occur, the times increase over a span shorter than
L, reducing modulo L recovers the H's and parities are unchanged.

**The cut.** Read the rotated timestamps forward using even H's as
primaries. Read backward using odd H's as primaries, replacing time
t by \(2L-t\), the translation by \(2L\) of the negative time in
[branches.arcs](../branches.py). This preserves all differences and
parities. Every forward prefix has nonnegative even-minus-odd height
because the pivot is minimal and the full height is zero. The complementary
reverse prefix has exactly the same odd-minus-even height. Thus at
every cut both heights are the same \(d\ge0\), with \(k+d\) primaries
and \(k-d\) secondaries in total. [Readings](CubicHP/Readings.lean)
proves these equalities even for empty sides.

[RetainTime](CubicHP/RetainTime.lean) and
[ReadingTime](CubicHP/ReadingTime.lean) prove polynomial cost using
bounded tests, counting and maximization on the bit machine. The
rank formulas may repeat work in exchange for simpler proofs. The
Lean theorem requires polynomial time and makes no linear time claim.

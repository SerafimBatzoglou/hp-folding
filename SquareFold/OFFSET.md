# Using short gaps at run boundaries to pay for interior short gaps

A second bound on arbitrary words complements [the marked-gap bound](LEDGER.md).
It detects favorable HPH patterns even in words without HH.

Add the usual two or three P's to make an even circle. Choose a
balanced list of \(m\) H's of each parity, where \(m\) is the
smaller original count. On the two separate cyclic lists of selected
H's of a fixed parity, classify successive gaps.

* S has length two.
* R contains an opposite-parity H at distances at least three
  from both ends along the gap. Any such H in the original word
  qualifies, including one omitted from selection.
* L is any other gap.

On each list count adjacent changes between S and R in either direction,
including the cyclic join, and subtract the number of S's. Sum for the
two lists to obtain \(D\), and maximize to get \(D_*\). For a one-site
list the single gap goes all the way around. For no minority H, use zero.

Equivalently, an S pays one if both neighbors are R, costs one if
neither is R, and otherwise breaks even. For balanced words without
HH, read the circular list of all H's. An HPH comprising an entire
monochromatic run pays one, an HPH strictly inside a run costs one,
and one at a single end breaks even.

**Theorem.** [offset.py](offset.py) produces a polynomial-time fold
of score \(V\) satisfying
\[
             4V\ge 3m+D_*-6-2c .
\]
Here \(c\) is the least number of covalent edges across a cut of the
chosen balanced H list into halves of size \(m\). It is at most one
by cutting at the added P's. It is zero in particular for words
without HH. Consequently \(D_*\ge9+2c\) suffices for the exact
three-eighths ratio since \(\mathrm{OPT}\le 2m+2\). The same
inequality with a specific selection's \(D,c\) holds if we use
that selection instead. The guarantee is on the original linear
word with free ends.

## Contact bound on a pair of arms

Use a list of \(q\ge1\) nested opposite-color pairs with constant
left color, in the notation of [the arm lemma](LEDGER.md).
There are \(n=q-1\) transitions. Each transition label consists
of two letters, each in L,R,S, giving the gaps on the two arms.
Let \(s\) count S's, \(r\) count adjacencies RS or SR along
either arm, and \(e\) count S's in the first and last transitions,
counting twice for \(n=1\). All counts vanish for \(n=0\).

We claim a realizable bonus \(b\) beyond the rungs with
\[
                  4b\ \ge\ 2n-2s+2r+e .
\]
As usual deduct one for every rung originally covalent on the
backbone. These can occur only at the outside ends.

Use the [Z and ordinary link moves](STRIP.md#geometric-transitions).
For two long sides, use the [same-arm detour](DETOUR.md) on every
R side whose incoming ray is clear, leaving both outgoing rays
clear. This is allowed simultaneously since the left path is in
\(x\le0\) and the right in \(x\ge1\). Credit one bonus per detour.
For two successive transitions RS,SR or SR,RS we may use the
[staggered switches](STAGGER.md#two-switches-for-staggered-gaps).
Both short spacings enable their respective extra contacts so we
earn two bonuses. The replacement rung has both spacings at least
three from the former extremes on its two arms. Its endpoints lie
strictly within different old gaps and it is noncovalent. The
switch construction requires only the distances to the chosen
interior H's. The same proof works in the presence of other HH's.

For labels \(t,u\) let \(G(t,u)\) be the best total bonus on the
two steps by these rules when starting and ending with both rays
clear. The table has rows \(t\) and columns \(u\) in the order
LL, LR, LS, RL, RR, RS, SL, SR, SS.
\[
\begin{pmatrix}
1&1&0&1&2&0&0&0&1\\
1&2&1&2&3&1&1&1&1\\
1&2&0&1&2&0&1&1&1\\
1&2&1&2&3&1&1&1&1\\
2&3&2&3&4&2&2&2&2\\
1&2&0&1&2&0&1&2&1\\
1&1&1&2&2&1&0&0&1\\
1&1&1&2&2&2&0&0&1\\
1&2&1&2&2&1&1&1&1
\end{pmatrix}.
\]
For two steps compare each entry to its transpose. Writing \(s(t)\)
for the number of S's in one label and \(r(t,u)\) for the number
of arms with RS or SR in those two steps gives
\[
 G(t,u)+G(u,t)\ \ge\ 2-s(t)-s(u)+2r(t,u).
\]
The table is checked directly in [check_offset.py](check_offset.py).
A single transition with both rays initially clear and unrestricted
output always earns at least one by Z. A singleton required to
leave both rays clear always has a link.

Take the four schedules of [the previous proof](LEDGER.md).
Use both alternating groupings of length two, then both in the
opposite order, exchanging arms so the left reading stays forward.
Exchanging arms does not change the table by reflection. Each
adjacent pair of labels occurs once in each direction, and each
boundary transition appears as a singleton in both directions.
For \(n=1\) there are four singleton choices. Thus the four bonuses
sum to at least
\[
       2(n-1)-2s+e+2r+2=2n-2s+e+2r
\]
for \(n>0\). Take the best. This proves the claim.

## Cutting the two cyclic lists

Fix a cut attaining \(c\). As in [the marked-gap proof](LEDGER.md),
pair all selected even H's from the first half against the odd H's
from the other, and separately use the opposite orientation. Rung
counts sum to \(m\) and covalent costs are at most \(c\) in total.
An empty list may still use the lower bound minus two for four
times its score.

The two cyclic gap lists are divided into the four linear gap
lists of these arms by omitting at most four gaps, at most two
per color. If a color lies entirely within one half just one gap
is omitted. Each remaining consecutive pair of gaps stays together
on its arm. Start with the cyclic contribution \(2D_*\) and
compare it with the sum of \(-2s+2r+e\) for the two drawings.

* An omitted S gains two for its deletion and can cost at most four
  in lost adjacencies.
* For a lost adjacency between an omitted R and a retained S, the
  retained S lies at an end of its arm and receives one back from
  \(e\). Thus each omitted R costs at most two in total. Count
  an adjacency with both letters omitted only at the omitted S.
* An omitted L costs nothing.

This comparison is valid for a two-gap circle, where both ordered
adjacencies count and a lone remaining gap counts at both ends.
Hence the total contribution is at least \(2D_*-8\).
For the two scores \(V_1,V_2\) the arm bound gives
\[
       4(V_1+V_2)\ge6m-4+2D_*-8-4c .
\]
The better score satisfies the theorem.

## Optimizing the selection

The minority list is fixed. The majority list's contribution depends
on its own choices and the full word. Scan every position of majority
parity on the enlarged circle in two-step increments. In addition
to the number chosen, store the label \(a\) of the last completed gap
and the current label \(b\) that would close a gap if we chose this
position \(i\). There are nine such states per count.

Choosing an H adds \([ab\in\{\mathrm{SR},\mathrm{RS}\}]-[b=\mathrm S]\)
and gives the next state \((b,\mathrm S)\). Skipping leaves \(a\)
unchanged and changes S to L since the new gap has length four.
For a longer gap the new label is R if already R or if site \(i-1\)
is H, since this is precisely the newly eligible site three steps
before the new end. Otherwise the new label is L. Enumerate initial
states and require the same final state and exactly \(m\) choices.
For positive \(m\) a choice resets the open gap, so cyclic consistency
forces the true labels and counts all adjacencies exactly once.
Trace back a maximizing selection.

The search and all half cuts use \(O(n^2)\) operations in the word
length. Within a cut the searched gaps on an arm are disjoint.
The algorithm draws only the winning schedule. Run
`python3 check_offset.py` for the table, 66,429 ordered pairs of gap
lists through five transitions, 1,000 longer variable-spacing arm
tests, exhaustive comparison with all choices of majority H's for
all 8,191 words through length 12, and 1,000 further random words.

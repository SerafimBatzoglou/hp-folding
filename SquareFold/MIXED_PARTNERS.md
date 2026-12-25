# Odd partner clusters alongside consecutive pairs

**S121 theorem.** Take a finite linear HP string on the ordinary
four-neighbor square lattice with both ends free. Select H sites with
no two consecutive and call the two index parities X and Y. A cluster
is a maximal list of selected sites spaced two indices apart. On each
parity form the clusters with linear distances. Then read the lists
cyclically, with a break in clustering across the cut.

* X clusters have size one or two. Y clusters have size at least two.
* Between successive size-two Y clusters, count the **other Y sites**.
  When this count is below four, mark both size-two clusters as light.
  Count also the interval from the last to the first, even if there
  is just one size-two cluster. Every other Y cluster is heavy.
* Each light site has index distance at least five from every selected X.
* In the circular list of all selected sites, each maximal consecutive
  stretch of heavy Y sites has even length. Both X and light Y interrupt
  a stretch. The number of **sites** in the stretch must be even.
  Its individual clusters can have odd sizes.

For the smaller selected count \(z\ge3\), the algorithm in
[mixed_partners.py](mixed_partners.py) constructs an injective
unit-step walk of the original string with at least
\[
                          \left\lceil 3(z+1)/4\right\rceil
\]
nonconsecutive adjacent H pairs. It maximizes \(z\) over these selections
in polynomial time. The drawing argument uses a finite verification.

Consequently [solve.best](solve.py) guarantees **three eighths of
optimum with no additive loss** if the full H list qualifies in
either orientation. Each contact uses both parities. With \(m\)
the smaller original H count, the maximum degree available at a site
is two plus one at a free end, so \(\mathrm{OPT}\le 2m+2\).
Thus even with HH a selection attaining \(z=m\) suffices. The small
values of \(m\) are covered by [S110](PREFIX_SHARDS.md). One can
also compare the displayed bound with three eighths of the degree
bound for the original string. The unrestricted ratio remains
[15/44](ROUNDING.md).

For example, alternate an X run of cluster sizes
\(2,1,1,2,2,2,2,2,2\) with a Y run of sizes \(3,3,2,2,3,3\)
as many times as desired. Use gaps four between clusters in a run
and three between runs. Both runs have 16 sites. The two middle Y
clusters are light and the two heavy stretches have six sites each.
The odd Y clusters prevent the full-list test of [S119](CLUSTER_PAIRS.md).
Consecutive size-two Y clusters prevent that of [S120](DENSE_PARTNERS.md).
Exchanging X and Y fails the center condition in both tests.

## 1. Computing a selection

Allow extra size-two Y clusters to be labeled light as long as the
distance and even-stretch conditions hold. Removing any extra labels
keeps these conditions, since replacing a light pair with two heavy
sites joins even stretches with an even piece. This freedom simplifies
the dynamic program.

Use pieces of consecutive sites at spacing two. An X piece has size
one or two, a light piece has size two and a heavy piece has size
two through seven. The minimum gap between pieces is four if either
is light, three if either is X and neither is light, and two otherwise.
The numerical parity of indices is always respected. Thus X pieces
and light pieces are whole clusters. Two heavy pieces can merge.

Track one bit giving the parity of the heavy stretch in progress.
Before appending X or light require even parity and retain zero.
Each heavy piece adds its size modulo two. To implement the separation
test, ignore X and use four states.

| State | Meaning |
|---|---|
| 0 | No restriction on the next Y piece |
| 1 | A size-two piece followed by a three |
| 2 | The last Y piece was a heavy two |
| 3 | The last Y piece was a light two |

A heavy two needs state 0 and leaves 2. A light two needs 0 or 3
and leaves 3. A three from 2 or 3 leaves 1. Every other piece of
size at least three resets to 0. State 1 excludes even a light two
following a light two and a three. Such a three would have to form
an odd heavy stretch, which is already excluded. Thus the test is
exact on legal pieces. Require both the spacing state and the parity
bit to agree at the two ends, trying all eight initial choices.
The cyclic interpretation follows by repeating the finite sequence.
Conversely the preceding pieces in a cyclic list determine a
consistent state, taking zero if no two occurs.

A true size-two Y cluster must be one piece. In particular two such
clusters separated by fewer than four other Y sites force both pieces
light, even if other pieces have merged elsewhere. Conversely one
can spell every eligible selection using whole clusters, cutting
lengths above seven into fours until a final length from four to
seven remains. No extra two is created this way. Padding by four
or five P's to even length satisfies every gap condition at the seam.

For each prefix, state, bit, X count and indicator of a light last
piece, keep a maximum Y count and a trace. Skip the last letter or
finish an allowed piece there. For a piece starting at \(j\) and
minimum gap \(g\), look up the prefix through \(j-g\), using the
empty prefix for negative indices. The previous light indicator
sets this minimum gap. Larger Y counts dominate at identical keys
because all later tests use only the key and available prefix.
This proves the selection claim with quadratic time and space.

## 2. A symmetric matching with both kinds of partners

Partition each heavy stretch into consecutive pairs, each worth a
single token of price four. The two sites of the pair may be in
different clusters. Each light cluster supplies two tokens of price
three. Each X supplies one center. Prices are in half contacts.

On this circular list take a maximum-price nested matching of centers
to partner tokens. In order from some cut the matched tokens must
read \(i_1,\ldots,i_q,j_q,\ldots,j_1\), with \(i_k\) matched to
\(j_k\). The recurrence in [cluster_pairs.maximum](cluster_pairs.py)
drops either end of an interval or joins the two and continues
inside. Here both directions use identical labels. Call the optimum
price \(H\).

We show \(2H\ge3(z+1)\). For the arithmetic alone, retain
\(x=z\) centers and any \(y/2\) complete Y pairs, where
\(y=z+(z\bmod 2)\). This is possible because all Y sites were
partitioned into pairs. Every resulting matching is permitted on
the original token list. Keep the full list for drawing.

Write \(s\) for the number of heavy pairs retained, \(\ell=y-2s\)
and \(B=y-s\) for the light and total partner token counts.

* If \(B\ge x\), match against any \(x\) of the partners. By the
  strict [S63 bound](SHARPEN.md), the cardinality is greater than
  \((x+1)/2\). Every pair costs at least three.
* If \(B<x\), use [S119 Section 2, equation (1)](CLUSTER_PAIRS.md)
  on this identical pair of readings. The bound requires only a
  circular list of X, heavy and light tokens, with the indicated
  prices. The marked-run overlap sum is at least \(B\). Hence
  \[
  \begin{split}
   2xH &\ge 2x(4B-\ell)-4B^2+\ell^2+3B+s\\
       &= 3x^2-3(y-x)^2+4s(y-x)+2y+\ell .
  \end{split}
  \]
  If \(y=x+1\), then \(s\ge2\), so the last line exceeds
  \(3x^2+2x\). If \(y=x\) and \(\ell>0\) the same strict
  inequality holds. In each case integrality of \(2H\) suffices.
* In the remaining case \(y=x,\ \ell=0\), use S63 with \(x\)
  centers and \(b=x/2\ge2\) partners all worth four.
  Then \(2H>8(b-b(b-1)/(2x))=3x+2\).

This argument also permits no heavy pairs at all. No terminal
reservation or hook bonus is used.

## 3. Reassigning an entire block

Read one arm forward, the other backward. Split the matched pairs
into maximal blocks with X on the same arm. A run is a maximal
monochromatic interval of the selected list, by index parity.
Each used Y run belongs to just one arm and block. Indeed, across
each cut the nearest matched sites have opposite colors. A run
cannot supply both sides of that cut. And between two blocks using
Y on the same arm, that arm has to supply an X.

For a block with \(q\) matches take the interval on the Y arm from
the beginning of its first used Y run to the end of its last used
Y run, in reading order. Include **all** Y runs in between, even
ones entirely skipped by the matching. This extension crosses no
matched X. The used intervals in successive blocks remain disjoint
and the two cuts can be placed in the remaining gaps.

If the interval has \(a\) heavy pairs, assign the first
\(\min(q,a)\) of them. Supply the remaining \(t=\max(0,q-a)\)
matches from the first light pairs, two matches per pair with
one in the last if \(t\) is odd. Merge these assignments in their
physical order and take the original \(q\) X sites in order.

| Group | X sites | Y sites | Half contacts |
|---|---:|---:|---:|
| Heavy | 1 | 2 | 4 |
| Light B | 1 | 2 | 3 |
| Light C | 2 | 2 | 6 |

The block earns \(3q+\min(q,a)\), at least its original price.
Reassignment over the **whole interval** ensures that heavy sites
are a prefix of its heavy list. Truncating independently in each
run could introduce short clusters in the middle.

Here are the exact spacing consequences needed below.

1. X gaps in a block are even, at least two, with no consecutive
   twos. Taking a subsequence cannot create new two-step gaps.
2. Heavy clusters have size at least two, apart from possible
   truncation of the last cluster at the end of the block.
   Between heavy twos there are at least four other heavy sites.
   Between a heavy two and the nearest light on either side there
   are also at least four intervening heavy sites when that light
   is present. To see this, go from a heavy two in either direction
   to the next original size-two cluster. At least four sites from
   larger clusters must intervene. All are heavy and they survive
   whenever both ends of this interval are used. Omitting light
   clusters therefore cannot invalidate the spacing. We can check
   a truncated final cluster as a prefix of its original size.
3. Each light group is a complete cluster of two. Consecutive
   light groups need no intervening sites. Between different
   clusters a within-block Y advance is even and at least four.
4. A change of orientation has both advances odd and at least
   three. **After C the new X advance is at least five** by the
   light-site distance condition, including across the padding.

## 4. Finite drawing induction

For every sequence described in Section 3 we certify a drawing
of at least half the total price, rounded up. Use the contact
interfaces, two pending lists and moves of [S83](SWING.md),
with the double openings of [S84](REPACK.md). In particular the
opening uses the first two Y sites of one cluster at spacing two
if a double on Y is chosen. An initial C can also open with both
X sites at their actual even spacing. A horizontal interface
records the free outgoing rays as two bits. A vertical interface
records which arm is low.

For a prefix retain a set of records. A record specifies an
interface, pending advances on the two arms and a lower bound
on twice the earned contacts minus all prices read. Different
records may use different drawings. Feed one group and subtract
its price. Try every sequence of moves consuming nonempty prefixes
of both arms, including stopping immediately after the feed.
Keep suffixes of at most two sites per arm. At a switch require
that the preceding block has started on both arms, pass over the
pending sites and include at least two extra steps for each on
its own arm in the odd advances. A pending initial odd advance
detects an unstarted block. An opening uses its actual contact
count. These operations are detailed in
[S119 Section 4](CLUSTER_PAIRS.md). Only the labels 2 and 4
occur for ordinary gaps here, so no marked-gap move occurs.

The finite control needed to generate the inputs is as follows.

* Reset the X and Y histories at changes. Track whether the last
  X gap was two, including the internal gap of C.
* Inside a heavy stretch, count the current cluster length up to
  four. At its end a two requires zero outstanding debt and
  sets debt two, a three decreases positive debt by one, and
  any larger cluster clears it. A light group can follow a
  completed heavy cluster only at zero remaining debt. After
  light allow another light, or start heavy with debt two.
  Thus a heavy two cannot come too soon after a light. Allow
  termination or a switch at any group boundary.
* A change enters X on label five after C and three otherwise.
  Its Y entry is always labeled three. These odd labels are lower
  bounds. The label two is exact and four stands for any even
  length at least four.

At each successor check that some record has nonnegative balance.
At a fixed input control state a set covers another if every
record of the latter can be simulated with identical pending
lists, at least its balance and all its interface promises.
Extra horizontal rays can be ignored. Thus one can replace a new
set that covers a previously retained set by that weaker set in
the induction. The root and a closed collection of such sets
prove the assertion for all finite lengths. Dropping low balances
and capping high ones only weakens the induction.

[The first check](check_mixed_partners.py) uses X-relative
coordinates and the S119 transition on groups. It drops balances
below −16 and caps at two or three according to parity. It checks
**776 states including the root and 7,818 edges**.
[The second check](replay_mixed_partners.py) uses physical arm
order and independently enumerates moves from the S83 replay.
It guesses complete cluster lengths as in S120, retaining a
repeatable state for lengths at least four. It drops balances
below −12, caps at one and uses only five as the lower bound
when skipping any positive number of sites on a change. It
searches 46,934 edges and separately rechecks **27,740 edges of
a closed set of 1,508 states including the root**.

The actual [scheduler](swing.py) uses exact spacings and keeps
the best score at each interface and pair of physical suffixes.
It includes every move in this induction. The opposite colors
and separation at the two cuts give odd cap lengths at least
three. The [drawing routine](bilateral.py) includes all pending
and unselected sites, then removes the padding. The walk is
self-avoiding and all counted contacts survive. This proves the
score bound by Section 2. The scheduler is polynomial because a
record uses constantly many indices and there are linearly many
groups. The solver can omit a candidate when the current score
already meets the claimed bound or the three-eighths degree test.
The early rail case is handled in S110.

## 5. What arbitrary skips can and cannot do

There is a limitation to the one-block strategy proposed after S120.
Use exactly eight X sites with gaps \(2,4,2,4,2,4,2\). Supply as
many Y sites as desired in successive clusters of two with gaps
\(2,4,2,4,\ldots\). No parity switch or extra interior H is present.
Even allowing arbitrary skips of Y, the ordinary S83 move scores
with a double opening cannot certify 16 contacts in this block.

Every move uses at least one X and earns at most two. Thus every
move including the opening must consume one X and earn two.
Record the horizontal mask with X on the left, or V for X low,
and the parity of the index of the last used Y, numbering from
one. Write * for either parity and E for even. The exact possibilities
after each center are

| Center | Reachable states |
|---:|---|
| 1 | 0*, 2E, V* |
| 2, 3 | 0*, V* |
| 4, 5 | V* |
| 6, 7 | VE |
| 8 | none |

For example a horizontal opening leaves the partner ray free only
at a two-step internal gap, hence at an even Y. On the next short
X advance a slide then loses that ray. From mask zero a short X
advance scoring two must turn vertical. In V a short X advance
requires the very next Y at distance two and ends even. From
that even position a four-step X advance requires an internal
partner gap of two to stay saturated, ending even again. The
last short X advance is therefore impossible. The audit replays
the table in both move orientations. For each positive Y index
jump, lengths one, two and three represent all possibilities for
the ending parity and whether the actual gap is two. No longer
gap threshold on Y changes a two-contact transition in these
reachable states. This is an obstruction to those move scores
in one orientation block. It says nothing negative about the
optimum, which can use a different drawing, or about the
unrestricted approximation goal.

One independent local improvement may help weaken the switch
condition. In V put the low site at \((0,0)\), the high one at
\((0,1)\), with both rays to the left free and all rows above
one free. At a change suppose both incoming pairs have internal
gap two. The high arm advances \(2a+3\) to its first site and the
low arm \(2b+3\), with \(a,b\ge0\). Interpolate these waypoints,
omitting repetitions.

\[
\begin{aligned}
\text{high: }& (0,1),(0,2),(a,2),(a,3),(-1,3),(-1,4),(-2,4),\\
\text{low: }& (0,0),(-b-1,0),(-b-1,1),(-1,1),(-1,2),(-2,2),(-2,3).
\end{aligned}
\]

The first sites are \((-1,3)\) and \((-1,2)\), reached at the
stated distances. The paths on levels zero and one stay left
of the old sites. At level two they have disjoint horizontal
ranges. At level three the low arm ends strictly left of the
high arm's range. Both left rays at the new vertical edge and
the higher half-plane remain free. The first high site touches
both low sites and the last high site touches the last low site,
giving three contacts. This extra move is independent of the
S121 theorem. The case with a longer internal gap on the high
arm still needs a different argument.

## 6. Reproduction

Run in SquareFold with assertions enabled.

~~~sh
python3 check_mixed_partners.py
python3 replay_mixed_partners.py
python3 audit_mixed_partners.py
python3 audit_dense_partners.py
python3 audit_cluster_pairs.py
~~~

[The audit](audit_mixed_partners.py) compares 2,168 selection
optima with direct subset enumeration. It inspects 274 physical
folds, including 223 pairs crossing cluster boundaries, 750
two-center groups and 416 orientation changes. It also tests six
full solver calls, the unlimited-skip obstruction and 1,089
choices of the new local switch lengths. The S119 and S120 audits
passed unchanged. External review and formal verification are
pending.

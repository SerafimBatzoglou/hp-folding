# Packing odd clusters into a two-token matching

**S120 theorem.** On the ordinary four-neighbor square lattice,
consider a finite linear HP word, with both ends free. Count only
adjacent H pairs at nonconsecutive indices. Select H sites with
no two consecutive. Call the index parities X and Y and denote the
selected counts by \(x,y\).

A **cluster** on one parity is a maximal list of selected sites two
index steps apart. Record the cluster sizes in order on that parity,
ignoring the other parity. Use linear gaps, so there is a break
between the last and first selected sites. For the following spacing
conditions read each list of sizes cyclically.

| Case | X clusters | Y clusters |
|---|---|---|
| A | Each has size one or two. | Every size is at least two. Between successive size-two clusters there are at least four **other Y sites**. |
| B | Each has size at most three. The two clusters on each side of every triple are singletons. | Every size is at least three. |

In A, a single size-two cluster must have at least four other
Y sites on the circuit back to itself. Another description of the
condition is that the size list contains neither \(2,2\) nor
\(2,3,2\), even across the cut or on repeating the list. In B a
triple can be followed by any number of singleton clusters
starting at two, then by another pair or triple.

**Either case gives three eighths of optimum with no additive loss
when the full list is selected.** Either parity can serve as X.
There is no bound on the number of changes between parities and
no extra restriction on the gaps between opposite parities.
In particular, every Y cluster can have odd size. For example take
X cluster sizes repeating \(3,1,1,1\) and Y sizes all three, with
two Y clusters per repetition. All counts can be arbitrarily large
and balanced. [S119](CLUSTER_PAIRS.md) requires even Y clusters
and excludes X triples. Keep S119 for its unrestricted number
of adjacent size-two clusters in the Y list.

More generally give **two tokens per selected X** and **one per
selected Y** in order around a circle. For either case and any
nested matching of \(F\) opposite tokens, the polynomial algorithm
[dense_partners.py](dense_partners.py) draws the entire linear word
with at least \(F\) contacts. This includes selections from words
with HH. For the combined solver a sufficient test is
\[
                  8 f(2x,y)\ \ge\ 3U,                                \tag{1}
\]
where \(f\) is the [S63 count bound](sharpen.py) in Section 1
and \(U\) is the degree bound for the **original** word. The new
drawing lemma is computer-assisted. The unrestricted theorem stays
open.

## 1. Why the token count suffices

A nested matching uses distinct tokens in order
\(i_1,\ldots,i_F,j_F,\ldots,j_1\) from some cut with \(i_t,j_t\)
of opposite parities. The maximum is computed by [a circular
interval recurrence](capacity.py) that drops either end or
joins the ends and continues inside.

For \(a\ge b\ge2\) tokens of the two colors, [S63](SHARPEN.md)
gives the following simultaneous lower bounds for the maximum.
\[
              F>b-\frac{b(b-1)}{2a},\qquad
              F\ge\min\left(\lfloor a/2\rfloor,\
                       b-\frac{b(b-1)}{2(a+1)}\right).
\]
Let \(f\) be the least integer meeting both, sorting its arguments
first, with \(f=b\) when \(b<2\). It is nondecreasing in either
argument. For fixed larger count the two expressions before the cap
increase with \(b\) through \(a\), and for fixed smaller count they
increase with \(a\). Sorting and the integer cap and roundings
preserve monotonicity.

Each grid contact uses one site of each index parity. For the
whole word let \(m\) be the smaller H count. A site contributes
at most two contacts plus one if at a free end. Taking the smaller
of the two parity capacities gives \(U\le2m+2\), or \(U\le2m+1\)
if the counts agree. Assume \(m\ge7\) for the arithmetic below.
[S110](PREFIX_SHARDS.md) covers all smaller cases.

* At \(x=y=m\), strictness gives \(F>3m/4+1/4\). Integrality gives
  \(F\ge3(2m+1)/8\), since the strict lower bound lies on the
  quarter-integer grid.
* At \(x=m,\ y\ge m+1\), use \(a=2m,b=m+1\). We have
  \(F>3(m+1)/4\).
* At \(y=m,\ x\ge m+1\), use \(a=2m+2,b=m\). The second inequality
  gives
  \[
                   F\ge\frac{3m}{4}+\frac{5m}{8m+12}
                     >\frac{3m}{4}+\frac12 .
  \]
  Again integrality gives \(F\ge3(m+1)/4\).

The reductions to smaller counts here are numerical only. Keep all
selected sites in the matching optimizer so the cluster conditions
remain available.

## 2. Replacing the matched lists by contiguous lists

Pad with four or five P's to even length as in [S83](SWING.md).
Read the first arm forward and the second backward. Split the
matching into maximal blocks with X on a fixed arm. This uses
the two-token idea of [S36](PIVOT.md) with a change at **both**
boundaries of a block.

In a block with \(b>0\) pairs we have at least
\(\lceil b/2\rceil\) distinct X sites. Use exactly this many
consecutive sites in the X list from the first matched X, in
the block's reading direction. They lie no farther than the last
matched X. For Y, move the start back to the **beginning of the
cluster containing the first matched Y**, in the reading direction.
Take \(b\) consecutive sites in the Y list from there. If \(b\)
is odd and the next Y is still in the last cluster taken, include
it as well.

Here are the order checks. Both copies of an X lie together and
cannot be matched on different arms. The closest matched tokens
across either cut have opposite colors. In particular a monochrome
run can supply matches to just one arm and a single block. No
selected site of the opposite color lies between consecutive
sites within a cluster, by nonconsecutiveness. Hence moving the
first Y back within its cluster cannot pass another matched site
outside the block. The \(b\)-th consecutive Y is at or before the
old last matched Y. Any extension beyond that old end is inside
the same cluster. Thus the replacements in all blocks are disjoint
and still nested, with freedom to relocate the cuts in their gaps.
This also holds when a parity list passes over the padding.

Give each X two successive Y's, except that the last X may get
one. The first group always has two, at distance two, even if
\(b=1\). A singleton partner can occur only at the very end of
a block and must **finish a whole cluster**. It need not itself
be a cluster of size one. A double can straddle two clusters,
so its internal advance can be any positive even number.

The X list in the block is a contiguous portion of the original
cyclic list. At its ends it can shorten clusters but cannot create
a new triple or put a new pair closer to an existing triple. More
precisely, in B any two consecutive advances of two come from a
whole triple. The preceding and following three advances, to the
extent present, are at least four. In A two short advances cannot
be consecutive. The Y list starts at a cluster boundary. It follows
the original sequence of clusters in either direction with only a
possible truncation at the final double. These statements explain
why the spacing conditions concern the parity lists including
intervening runs, rather than just the individual runs.

## 3. Drawing the compacted groups

We prove that the prescribed groups earn at least their total
number of Y sites, which is at least \(F\). Work with exactly the
[ordinary S83 moves](SWING.md#1-the-drawing-theorem) and the
[S84 openings](REPACK.md#verification-of-the-drawing-lemma).
No extra contact from an intervening unselected H is assumed.
The difficulty is that a two-step X advance can meet a Y pair
spanning a long gap. The choice of contacts can depend on up to
two pending sites on each arm.

### Allowed input to the induction

An X group contains one site, recorded by its incoming advance
\(d\). A Y group records the incoming advance \(e\) and optionally
the internal advance \(r\). Use 2 for exactly two and 4 for any
even length at least four. At opening or change use \(d=e=3\)
for the odd lower bound three and \(r=2\). At a change swap X
and Y arms. After a Y singleton the only continuation is a change.

The [forward check](check_dense_partners.py) uses the following
finite memory.

* For X in A remember whether the last advance was short. In B
  remember the last four ordinary advances, padding the beginning
  of each block with long ones. Forbid a new short advance if
  there is already an adjacent short pair in that memory. If the
  most recent advance is short, allow the new short one only after
  three long advances followed by that short one. These are exactly
  the two local restrictions around a triple just proved.
* For Y remember the current cluster size clipped at four.
  In A keep a counter initially zero. Closing a size-two cluster
  requires zero and sets it to two. Closing a triple decreases it
  by one toward zero, and closing a larger cluster clears it. In
  B only clusters of size at least three can close. An ordinary
  long advance closes a cluster before starting the next one.
  Test for legal closure also when ending with a singleton partner.
  A block with a final double may end without closing a cluster.

All necessary input strings have been included. It is harmless
to recognize additional prefixes. A change always resets both
memories.

### The invariant

A state carries a collection of drawing records. Each has the
S83 interface (horizontal with two free-ray bits or vertical
with one arm low), the two suffixes of pending advances and a
balance. The balance lower-bounds twice the number of contacts
earned minus twice the number of Y sites fed. The records are
alternative drawings of the same prefix.

At the opening the first two partners can both contact the first
X, giving two contacts either vertically with X low or horizontally
with the outer Y ray free. Alternatively open with one contact,
both rays free and the other Y pending. On each subsequent feed
debit the number of new Y sites in doubled units. A change discards
a record still waiting to start the previous block, visible as an
odd first pending advance. On either arm pass over the other
pending sites and use \(3+2k\) as the new odd lower bound when
passing over \(k\) sites there. Ordinary feeds append the given
advances directly.

Use all moves on nonempty prefixes of the two pending lists,
including the choice to stop at once. Each move uses the last
site of each prefix and optionally an earlier partner in one
of them, adding twice the number of contacts it makes. A move
can center on either arm. Actual advances are sums through the
chosen sites. All threshold tests of S83 are valid for the
conservative lower bounds, with every asserted two exact. A
record before a feed has at most two pending sites per arm, so
at most four levels of moves are needed after the feed. Keep
only records with at most two pending sites on each side again.

The forward calculation discards balances below \(-16\) and
replaces \(v\) by \(\min(v,2+(v\bmod 2))\). Both changes weaken
the assertion. For identical suffixes and interface retain the
best balance. With the same suffixes a horizontal record can
also stand in for any record having a subset of its free rays
and no better balance. In particular these comparisons can be
applied record by record to entire collections having the same
input memory. When a successor can simulate an already retained
collection use that weaker collection to continue the proof.
The comparison is preserved by each legal feed, since extra
free rays can be ignored. Otherwise enqueue the successor.

After every nonempty prefix check that at least one record has
nonnegative balance. It can finish by the ordinary S83 cap,
including any pending sites. The two endpoints across either cap
have opposite parity and are nonconsecutive on the padded circle.
All credited contacts survive deleting the padding, so the resulting
linear chain has two free ends.

### Independent closure

The [replay](replay_dense_partners.py) uses fixed physical arms,
the independent S83 move table and recursive enumerations from
the [S119 replay](replay_cluster_pairs.py). Instead of testing
past gaps, it chooses whole cluster lengths at cluster starts.
On X choose one or two, also three in B if the preceding two
cluster sizes were one and one. In B the next two after a triple
must each be one. Missing neighbors at a block boundary can be
taken to be singletons. On Y choose size two if permitted, three,
or any size at least four by a loop. The two forbidden patterns
for A are remembered as suffixes \(2\) and \(2,3\). The replay
can stop in the middle of a chosen cluster, except that a Y
singleton must finish its cluster.

Initialize the first X arm by reflection. The replay stores all
weaker ray masks, caps balances at one, discards values below
\(-12\) and uses the weaker odd bound five for either positive
number of skipped sites. It prunes dominated collections in both
directions during discovery. It then checks all legal successors
of the final retained set again.

| Case | Forward states | Forward edges | Replay states | Replay discovery edges | Replay closure edges |
|---|---:|---:|---:|---:|---:|
| A | 279 | 1,630 | 1,116 | 20,316 | 13,165 |
| B | 232 | 967 | 586 | 7,441 | 7,178 |

States include the root. Both inductions close with no bound on
word length, number of blocks, or actual lengths of long gaps.
The optimizer [swing.schedule](swing.py) uses the real spacings,
does no balance clipping, and reconstructs a plan by backtracking.
[bilateral.draw](bilateral.py) implements the interfaces, caps and
linear cut. This proves the drawing claim.

## 4. Searching for a selection

The solver maximizes the guaranteed count \(f(2x,y)\) separately
for each case and choice of X. Use the following pieces of selected
H's at exact step two within each piece.

| Case | X piece sizes | Y piece sizes |
|---|---|---|
| A | 1, 2 | 2 through 7 |
| B | 1, 2, 3 | 3 through 5 |

At an X piece starting at \(j\), use a preceding prefix ending
at most at \(j-3\). At a Y piece use the prefix through \(j-2\).
Thus there are no adjacent selections and each X piece is a
whole cluster. Two Y pieces may merge at distance two. Such a
merge cannot create a new size-two cluster or decrease the
number of Y sites between two surviving size-two clusters.
Every length at least four can be partitioned into lengths four
through seven by subtracting fours. Every length at least three
can likewise be partitioned into lengths three through five.
Hence the finite piece choices suffice.

For A use the same counter as in Section 3, updating at each
complete Y piece and leaving it unchanged at X. For B track
a signed number at complete X pieces, leaving it unchanged at Y.

* A triple requires zero and sets the state to \(+2\).
* A pair requires a nonpositive state and sets it to \(-2\).
* A singleton moves the state one toward zero or stays at zero.

Positive states require the indicated number of following
singletons. Negative states prevent another triple until two
singletons have followed the last pair. In each case try every
initial state and require the same state at the end. This
checks the cyclic condition, including a single constrained piece
on the entire circle. For a legal circular list the state can
be initialized by reading the pieces just before the cut. In A
begin with zero before a size-two piece if present. In B begin
with zero before a triple if present. With no triple the state
can be obtained by reading from a pair, or kept at zero if there
are only singletons.

For each prefix, state and X count store the largest attainable
Y count. Both the next transition and the state update depend
only on the piece and the indicated earlier prefix and state, so
monotonicity of \(f\) justifies dropping all lesser counts. The
recurrence skips the last position or takes a piece ending there.
A trace gives a maximizing selection. The selection and token
tables take quadratic time and space. In the drawing optimizer
each record has constantly many indices, so the complete procedure
is polynomial.

[solve.best](solve.py) uses this candidate when the degree test
is still unmet and the guaranteed count improves its incumbent.
The initial rail shortcut already suffices by S110. No step of
the algorithm uses the optimum.

## 5. Tests and a limitation

Run in SquareFold with assertions enabled.

~~~sh
python3 check_dense_partners.py
python3 replay_dense_partners.py
python3 audit_dense_partners.py
python3 check_swing.py
python3 replay_swing.py
~~~

The [audit](audit_dense_partners.py) checks 29,982 rounding cases
through \(m=10{,}000\). It checks 16,568 selection optima, including
every word through length eleven in both modes and both parity
assignments, longer planted lists with cyclic spacing constraints,
and structured full lists. Direct tests of sites, steps and
pairwise Manhattan contact counts passed for 620 folds. They involve
1,856 changes, 561 singleton partner groups and 1,152 doubles with
a long internal gap. The reassignment increases the number of
requested contacts in 229 cases. The audit also exercises six full
solver calls, random deletions from token matchings and reversal
of the remaining lists. Both S83 closure checks passed again.

**Why a spacing condition remains.** Try the zero-based H indices
\[
 0,2,6,8,12,14,18,20,\quad
 23,25,29,31,35,37,41,43,47,49,51,55,57,61,63,67,69
\]
in a word of length 70. Let the first eight H sites be X. Match
both copies of every X with the Y sites from the right, leaving
23 unused. This is a maximum matching of size 16. The Y cluster
sizes are \(2,2,2,2,3,2,2,2\). The S83 scheduler gives 15 and the
literal folds score 15 in both inward directions of this fixed
plan. The example rules out simply dropping the spacing condition
from the present scheduler guarantee for **every** maximum matching.
There is a repair. Keep the same eight centers, choose any one
Y to omit, and directly group the remaining sixteen in order
without moving the start or filling the skipped position. Exactly
four of the seventeen choices give 16 contacts by the same
scheduler, namely omitting 55, 57, 61 or 63. The audit verifies
every case. This shows a use for optimizing skips inside blocks.
The example gives no counterexample to the desired approximation.

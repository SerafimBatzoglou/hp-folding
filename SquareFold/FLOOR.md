# One rounding for any number of orientation changes

**Theorem.** Select nonconsecutive H sites in any finite linear HP
word on the ordinary square lattice. Call the two index parities X
and Y. Assume only that selected X sites are at least four indices
apart. Pair the Y sites greedily at distance two within each
two-step cluster. As in [PRICED.md](PRICED.md), an S is a pair
and an L a remaining singleton. Match X to S at value 2 and to
L at value \(3/2\). Every nested matching of value \(w\) has a
polynomial-time drawing scoring at least
\[
                              \lfloor w\rfloor .                    \tag{1}
\]
Use both directions of the **same** matching. The rounding applies
once to its total value. No term depending on the number of blocks
or their boundaries is needed. The two directions can differ, as
seen in the [length-74 example](PRICED.md#computation-and-adversarial-tests).

This is a computer-assisted proof by induction over finite sets of
states. Two independent programs implement the induction. Neither
enumerates HP strings up to a presumed length bound.

**Update.** [S58](ROUND_UP.md) allows skipping one site when
drawing a double and rounds up every matching with a switch.

## Consequences

For balanced selections with \(m>0\) sites of each parity and at
least one S, [the weighted circle theorem](PRICED.md#the-weighted-circle-theorem)
and (1) give, for the maximum matching \(W\),
\[
 V\ge\lfloor W\rfloor\ge
 \left\lfloor \tfrac12\left\lceil
        \tfrac{3m}{2}+\tfrac{3r_+r_-}{2m}
                      \right\rceil\right\rfloor.                   \tag{2}
\]
The inner rounding uses integral half-units. In particular
\(V\ge\lfloor(3m+2)/4\rfloor\), since \(2W>3m/2\).
When \(m\equiv2\bmod4\), this is \(\lceil3m/4\rceil\).
More generally the desired three eighths follow whenever
\(W\ge\lceil3U/8\rceil\) for a valid upper bound \(U\) on the
original optimum. This result leaves rounding cases in converting
the analytic estimate to the exact approximation ratio. It also
leaves the more general spacing problem.

## Blocks and charges

Use the [block convention](PRICED.md#the-physical-theorem).
A block has one orientation of the center arm. Its opposite arm
consists of a list of Y sites with maximal two-step clusters of
lengths \(k_1,\ldots,k_t\). Within any remaining cluster, the
partners still consist of whole S's and at most one L. Indeed two
different original clusters cannot become joined at distance two
by deleting sites. Thus a length \(k\) cluster uses \(\lceil k/2\rceil\)
centers and represents \(\lfloor k/2\rfloor\) S's and \(k\bmod2\)
L's. In either reading put the singleton of an odd cluster first.
The block can be encoded in each direction by its list of positive
cluster sizes, in reverse order for the other reading.

Write L for one X and one partner, S for one X and two partners,
and T for an S that continues a cluster. Their charges are 3, 4
and 4 in half-contact units. A size \(1+2j\) cluster reads
\(\mathrm{L}\mathrm{T}^j\), and a size \(2+2j\) cluster reads
\(\mathrm{S}\mathrm{T}^j\). This is a way to supply sites in order.
The optimizer can assign the individual Y sites to centers in
other groupings within their block.

The balance of a drawing is twice the number of claimed contacts
minus the charge read. It is enough to prove that **one** direction
has balance at least \(-1\). For integer \(w\) this requires
the full \(w\), by parity.

## Available moves

Keep the [horizontal and vertical positions](PIVOT.md#three-possible-positions-of-the-last-contact).
Use N for horizontal with no ray promise, Y for horizontal with the
Y-side outer ray free, C for both outer rays free, and V for vertical.
O starts the drawing. The first step of a block after the opening
is a switch. All such advances are odd and at least three. Other
X advances are even and at least four. The latter is the only
additional hypothesis about X. Denote the advance to the first used
partner by \(e\) and the gap between two used partners by \(r\).

Every move consumes an X and one or two successive Y sites of its
block. When consuming two one may use just the second for a single.
The arm continues from the last consumed partner. The following
rules are a subset of [priced.choices](priced.py), with their
positions justified by [the drawing rules](PRICED.md#drawing-rules)
and [PIVOT.md](PIVOT.md#transition-rules).

* At O open with one contact in C or two contacts in Y if \(r=2\),
  otherwise two in N.
* For a single from a horizontal state, take one contact. A switch
  or \(e\ge4\) ends in C. At \(e=2\) preserve C if available,
  otherwise end in Y. From C one can instead use the unit square
  at a switch for **three** contacts ending in N, or slide without
  a switch for **two**, ending in Y at \(e=2\) and N otherwise.
* From V take a single without a switch for one, ending in C for
  \(e=2\), N otherwise. At a switch the single is used only
  if the first partner was skipped, so \(e\ge5\). Take one in C.
* A double earns two. From horizontal, a switch or \(e\ge4\)
  allows V. Without a switch, if \(e=2\) or the Y-side ray is
  clear, the ordinary double can instead end in Y for \(r=2\),
  N otherwise. From V a switch ends in Y for \(r=2\), N otherwise.
  Without a switch from V we require \(e=2\) or \(r=2\) and keep V.

These moves use the actual backbone lengths in reconstruction.
They need only distinguish a two-step gap, a longer even gap, and
an odd switch. Skipping the first of two partners makes the new
advance long even or at least five on a switch. Unused residues
are drawn throughout. The opening, transitions and final cap
preserve injectivity and the counted edges are noncovalent.

## First finite induction, one block

A block summary is a \(4\times3\) matrix of lower bounds on balance.
Rows are the incoming positions N, C, V, O. Columns are N, C, V.
Any horizontal ending can serve for N. The extra Y ray is useful
within a block, but we may forget it at a switch. An unavailable
entry is \(-\infty\). The O row is used only for the initial block.

For each incoming row run the same stream computation. At a prefix
a record \((f,i,g,z)\) represents an available drawing.

* \(f\) is its position, initially the row state.
* \(i\) is the number of pending centers.
* \(g\) is the ordered list of gaps to pending partners, beginning
  at the last consumed partner. Its symbols 2 and 4 denote two and
  at least four. A 3 indicates the first advance of a block.
  O uses its actual opening length.
* \(z\) is a lower bound on the balance, **including** the charge
  for all pending letters. Initially the lists are empty and \(z=0\).

For each letter append one center and the appropriate partner gaps.
Append 4 for L, 4 then 2 for S, and 2 then 2 for T. Replace the
first gap of the block by 3. Subtract the letter's charge. Apply
zero or more available moves to the pending lists, each time adding
twice the earned contacts. There are at most two pending centers
before this closure. The first move is a switch exactly when the
first gap is 3 and the position is not O. On a switch any partner
left over from the preceding block was passed over, which can only
increase the actual odd advance.

Keep the best lower bound at equal \((f,i,g)\). Discard records
unless
\[
                       i\le1,\quad |g|\le2+i,\quad z\ge-3-4i.
\]
Replace \(z\) by \(\min(z,2+(z\bmod2))\). These operations only
discard drawings or lower guarantees. In particular \(i=1\)
with \(g\) empty is legal. One side can wait for another letter.
For an output use \(i=0,\ |g|\le1\), maximizing separately in
each allowed column. At most one Y is passed over at the end of
a block, precisely as permitted in [priced.optimize](priced.py).

At a fixed prefix the numbers consumed determine the indices of
both ends of the drawing. Every retained record is attainable by
induction, since all extensions use just those ends, the stated
free regions and the remaining ordered sites. Whenever different
prefixes have the same table, the abstract update and output
depend only on that table and the next letter. Closure from the
empty prefix simultaneously for the four starting rows gives
**6,298 states and 64 distinct summaries**.

## Keeping the two readings together

The Python proof [check_floor.py](check_floor.py) refines a
partition of those states by their summaries and successor
classes until stable. The initial state's two outgoing letters
distinguish it from every nonempty prefix. Checking that transitions
and outputs are constant on each class gives 354 classes.

For each cluster length, the corresponding word acts as a function
on these classes. Start with the functions for L and S. Until a
repeat, postcompose by T, adding two partners to a cluster.
Equal functions have identical continuations. This gives five
distinct functions, represented by lengths one through five.

For an arbitrary nonempty cluster word, begin a forward reader
at the initial class and a reverse reader at any possible final
class. Label the pair by the latter's summary. On each cluster
function, move the forward reader along the function and the
reverse reader to **every preimage** of its current class.
Keep the labels by union, also propagating newly discovered
labels on revisits. Whenever the reverse reader is at the initial
class, its label and the forward reader's output form a possible
pair of summaries. Conversely any word and its reversal trace
exactly such a pair of paths. This search visits 125,315 pairs
of classes and gives **221 possible pairs of summaries**.

## Second finite induction, a list of blocks

If a pair has both matrices entrywise at least those of another
pair, it suffices to test the weaker pair. The program checks
that all 221 pairs dominate at least one of the 12 retained pairs.
A weaker guarantee for a block still supplies a valid lower bound
to any surrounding blocks.

Keep a forward vector \(a\) in the order N,C,V,O and a reverse
vector \(b\) in that same order. Initially
\[
                  a=(-\infty,-\infty,-\infty,0),\qquad
                  b=(0,0,0,-\infty).
\]
The forward vector gives lower bounds reaching each state. The
reverse vector gives lower bounds **starting** at each state
and completing the already read blocks in reverse, with any
terminal state allowed. Appending a block with matrices \(M,R\)
updates them by
\[
       a'_j=\max_i(a_i+M_{ij}),\qquad
       b'_i=\max_j(R_{ij}+b_j),
\]
where columns \(j\) range over N,C,V. Set \(a'_{\rm O}=-\infty\).
The first update appends the forward block. The second prepends
the reverse block, so the order of multiplication is essential.
Use a lower bound of 4 for anything larger and discard entries
below \(-6\). Check at **every** transition
\[
                          \max(\max_j a'_j,\ b'_{\rm O})\ge-1 .
\]
All 10,920 transitions out of 910 reachable states pass. Closure
proves (1) by induction for every finite list. The empty matching
uses a straight walk.

## Independent replay and implementation

[audit_floor.cpp](audit_floor.cpp) is a separate implementation
of the move rules with a recursive search of the pending sites.
It reads no Python data. It keeps the 6,298 unmerged states and
gets nine distinct cluster functions before equivalence reduction.
It constructs a vector for the reversed word indexed by **all**
possible starting states. Initially this vector gives each
state's own output. When appending a cluster to the forward word,
precompose the vector with that cluster's function. This yields
188 reverse vectors and 12,942 joint states, including the root.
It obtains 221 summary pairs and uses all of them, without any
dominance reduction. All 302,328 transitions out of 1,368 states
pass with worst balance \(-1\). Reproduce both searches using
[STATUS.md](STATUS.md#reproduction).

The proof tables are not needed to fold a word. The solver's
quadratic optimization includes all the certified moves. Its
extra options and larger pending lists can only improve the
result. Reconstruction uses the maximizing direction and
checks the contact count physically. This is a mathematical
proof with finite computations and independent replay, pending
external review and formal verification.

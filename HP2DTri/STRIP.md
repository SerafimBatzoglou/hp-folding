# Every word within four contacts of three fifths

**T3.** The deterministic polynomial-time algorithm [strip.solve](strip.py)
returns a fold of every finite word with score \(S\) satisfying
\[
                      5S\ge3\,\mathrm{OPT}-20 .
\]
The additive term is still needed in this proof. The construction
generalizes [promotion](PROMOTE.md) to consecutive H letters.

## What to earn

Write h for the H count. The all-P case is immediate. Among the
\(N=h-1\) gaps between successive H letters, use flags 0, S, L
for zero, one, and at least two P letters respectively. Let
Z count zeros, R count runs of zeros and L also denote the count
of long gaps. Set \(g=N-Z\). A set of E edges on the H sites
yields score \(E-Z\).

For the [conflict bound](README.md#an-endpoint-aware-conflict-bound),
let e count H ends. The number of changes is \(b=2(g+1)-e\)
and the number c of centers of PHP and HPH is at most
\((g+1-R)+(g-L)\). Indeed R H runs have length at least two.
Consequently
\[
             2\,\mathrm{OPT}\le4h+3-R-L.
\]
It suffices to produce at least \(g+T\) contacts where
\[
             10T\ge C-19,\qquad C=2N+10Z-3R-3L .              \tag{1}
\]
Then \(10S\ge12N-3R-3L-19\ge6\,\mathrm{OPT}-40\).

## The path through a group of gaps

Use a horizontal line of H sites, called stations, starting at
\((0,0)\). At each step consume one to four original gaps between
the current station \((i,0)\) and the next \((i+1,0)\). For k+1
gaps put k further H sites in order at consecutive triangle tips
on one side. The downward tip of index j is \((j,-1)\), and the
upward one is \((j+1,1)\). Each tip is adjacent to stations j and
\(j+1\). Reserve the whole vertical ray from each tip used for
the interior, away from the station line, even when only one
point is needed. The two P tails follow the station line beyond
the first and last H.

Here are the layouts in [strip.layouts](strip.py). Indices are
relative to i. A positive exterior gap means a positive gap at
the start or end of the group. For the upward version reverse
the gap list and the order of the walk, and use the half turn
about the midpoint between the stations. This negates relative
ray indices.

* **One gap.** A direct step reserves nothing. S reserves
  index 0. L reserves either \([-1,0]\) or \([0,1]\).
* **Two gaps except LL.** Put one H at tip 0. Add ray
  \(-1\) for a positive first gap and ray 1 for a positive
  last gap. Use the two legs from [promotion](PROMOTE.md),
  replacing length zero by a direct step.
* **Three gaps with both exterior gaps zero.** Use tips
  \(-1,0\) or \(0,1\). Connect them on the exterior by the
  ordinary two-column rule, translated by one unit outward.
  Only the two indicated rays are used.
* **Three gaps with one positive exterior gap.** Allow
  00S, 00L, S00, L00, 0SS and SS0. For a positive last gap
  use tips \(-1,0\) and the last leg of the two-gap construction.
  A positive first gap uses tips \(0,1\) and the first leg.
  Reserve all three rays. The internal S if present sits at depth
  two on the left of the two downward tips. In this case the
  exterior gap is S and uses just its separate neighboring tip.
* **Four gaps.** Use \(0ab0\) with a and b each 0 or S.
  Take tips \(-1,0,1\), and use the respective distinct depth
  two common neighbors for any S.

Thus each interior is simple. In a nonempty reservation \([l,r]\)
set the two end flags according as the first and last reserved
rays have an H at their tips.

## Bookkeeping and rewards

On each side store a pair \((x,f)\) where x is the first free
ray relative to the current station, clipped from below at
\(-1\), and f certifies that the immediately preceding tip holds
an H. Ignore any holes behind the last reservation. Initially
both pairs are \((0,0)\), which avoids ever using a negative
index. A reservation on this side requires \(l\ge x\).
Update the pair to \((r,\text{last flag})\) after moving to
the next station. On an unused side decrease x by one. If it
would then be below \(-1\), reset the pair to \((-1,0)\).
These updates guarantee disjointness even of infinite rays.
They also justify every positive flag. The decay rule uses
no assertion of emptiness behind the left edge.

With k positive, each of the k promoted H's gets two links
to stations, and the tips give a further \(k-1\) horizontal
edges. Relative to one edge per original gap this earns
\(2k-1\) additional edges. For k zero pay nothing extra.
Also take one link to the preceding tip when \(x=l\), f holds,
and the new first flag holds. This is a new edge between two
different groups. All these payments are disjoint. At the
last station only, a tip of that same index lacks a neighboring
station to its right. Deduct one exactly when a side has
pair \((1,1)\) at termination. Only the last move can cause
this, and on only one side. There is no corresponding left
loss by initialization. This accounts for T in (1).

The actual path algorithm uses the highest cumulative extra
payment at each pair of records and prefix length. It stores
a predecessor link and takes the terminal deduction at the end.
A different station index at the same prefix is immaterial
because every test is relative. The number of records, possible
groups and successor choices per prefix is bounded by a constant.
Constructing the chosen path takes linear time on a word RAM.
Even pairwise scoring among the constant number of candidate
folds gives polynomial bit complexity.

## Finite proof of (1)

Read a flag of cost 2, plus 10 for a zero, minus 3 for an L
and minus 3 for a zero immediately following a nonzero. Pretend
the input is preceded by a nonzero. These costs sum to C.

Here are details of the [finite certificate](strip_cover.py).
Extend the word by arbitrary flags for lookahead. At cut j store
the preceding zero/nonzero and the next three flags. A vector
has four rows, with integer entries indexed by the unordered
pair of side records. A missing entry means no promise.
Row i, \(0\le i\le3\), offers lower bounds on ten times the
extra payment before the terminal deduction, minus the cost of
all flags through prefix length \(j+i\). Each entry must have
its own actual witness. Swapping sides preserves all tests
and gains, so the unordered indexing is sufficient.

There are 27 seeds for the possible lookaheads. They promise
zero for the initial records in row zero only. Given the fourth
upcoming flag, update the vector as follows.

1. Keep every witness in old rows 1 through 3, shifting the
   row index down by one.
2. From each witness in row zero, try every matching group
   of length k from 1 to 4. In new row \(k-1\) offer the old
   value plus ten times the gain minus the cost of the k flags.
   Keep the maximum of all offers in each coordinate.

This preserves the interpretation. Every new witness uses only
the flags up to its own end. Thus at cut N the row zero answers
are for the original word, irrespective of the padding.

The generator clips entries above zero and drops those below
\(-35\). When one vector is at least another at every required
coordinate for the same preceding bit and lookahead, it suffices
to prove the conclusion for the weaker vector. The generator uses
this to keep the list small. Its pruning logic is unnecessary
for checking the proof. The separate verification loop starts
with all seeds and the final list and recomputes the two updates
without any clipping. It checks directly that for each of three
possible next flags the updated vector covers some listed vector
with the correct new key. It also checks that every listed vector
has a row zero entry worth at least \(-19\) after subtracting ten
times the terminal deduction. Induction on the cut gives (1).

## Replay

From this directory run `python3 -B strip_cover.py` and
`python3 -B strip_check.py` with assertions enabled.

* 7,842 vectors plus 27 seeds. All 23,607 successor inclusions
  hold. Minimum terminal value \(-19\).
* [Geometry checks](strip_check.py) verify 114 local interiors,
  876 transitions and 45,149 complete walks, using the actual
  coordinate sets and a separate score calculation.

During development a preliminary search retained the wrong side
of the dominance comparison. The independent terminal test exposed
the error. Only the corrected, directly checked bound is used here.
The two programs share the transition definitions. These are
reproducible computational checks with the geometric argument
above, not a proof-assistant verification.

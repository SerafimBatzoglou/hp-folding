# Three steps on both sides of a center pair

Consider a finite linear HP word on the square lattice, with both
ends free. Select nonconsecutive H sites at their original indices,
and call the two index parities X and Y. Append four P's if the
length is even and five if odd to form an even circle. A Y cluster
is a maximal sequence of selected Y's at successive distances two.

**Selection condition.** Between successive Y's, require either
all X gaps at least four or exactly two X's at distance two.
For each such X pair that has **distance three to Y on both
sides**, inspect the Y cluster on each side. Count one exception
for each side whose cluster has odd size. Allow at most **one**
exception in the entire circle. Count incidences, so an odd
cluster touching two such pairs uses two exceptions.

**Theorem.** A quadratic-time construction on these selections
guarantees at least
\[
                  \lceil 3(z+1)/4\rceil \qquad(z\ge3)
\]
nonconsecutive H–H contacts in an injective unit-step drawing
of the whole word, where \(z\) is the smaller selected H count
by parity. For unequal selected counts and \(z\ge4\) the score is
strictly greater than \(3(z+1)/4\).

The [solver](solve.py) therefore obtains **three eighths of optimum**
when the whole H list satisfies the selection condition for either
choice of X. This allows arbitrarily many pairs with two short
sides, extending [S65](FLANK.md). For example one can repeat the
gap pattern \(2,3,2,3\) on alternating pairs of X and Y, include
arbitrary longer even Y clusters, and also include ordinary X
runs and single Y's away from these pairs. The unrestricted
problem remains open.

The [S62](SELECTION.md) and [S63](SHARPEN.md) one-omission
guarantees also apply with the new condition, including the
opposite-H-endpoint case. That case needs a separate repair below.

## A switch into paired partners

Use the weighted nested matching of S65. In the inward reading
an S feeds an X and two partners at distance two, an L feeds
an X and a single partner. For a cluster of retained Y sites put
the single first if its size is odd, then feed pairs. T denotes a
pair continuing the cluster. The charges in half contacts are
four for each pair and three for a single.

The [S65 induction](FLANK.md#finite-induction) used a long
Y advance out of a block when the last X advances were an
incoming switch of length three followed by a two-step advance.
In that case there are exactly two centers in the block. The
new finite lemma only requires a long exit if the **first unit
of the next block is L**. If it is S, the Y advance on the
switch may be any odd length at least three.

To verify the lemma keep the full S65 rules, truncations, score
and endpoint tests. When the preceding X labels are 3, 2 and
the next X label is a switch, take the Y label to be five on
L and three on S. The two initial choices are exhaustive since
T continues an existing cluster. No geometric move changes.
The new label only weakens the available length for a switch.
Starting from the empty record, every transition from every
reachable state passes the boundary test, with counts below.

| Checker | States | Transitions | Upper rounding tests |
|---|---:|---:|---:|
| [Python](check_flank.py) with dominated masks removed | 89,853 | 973,144 | 669,473 |
| [C++](audit_hook_pairs.cpp) with all masks | 147,001 | 1,610,957 | 1,100,286 |

The finite closure proves for every length that one block gives
at least the floor of half the total charge, and two or more
blocks give at least the ceiling, provided this directed exit
condition holds. As in S65 the labels use the nominal last Y
before a switch. Actual skips can only increase that distance.

## Choosing the direction

A directed violation requires a matched two-step X pair with
nominal advance three from the Y just before it and three to
the Y just after it. Both Y sites are the actual adjacent
selected sites on that arm, since nonadjacency excludes inserting
another selected site in either three-step interval. The X pair
is the entire X run. In particular the pair counted here is
one of those inspected by the selection condition.

If the outgoing Y belongs to an even cluster, the greedy pairing
of [S59](HOOK_PAIRS.md) paired the entire cluster into S units.
The outgoing Y is the endpoint of the cluster on that side.
Any retained part of this cluster is a union of whole S units:
no block boundary splits a retained unit, and different original
clusters cannot merge at distance two after deletion. Thus the
first retained two-step cluster of the next block has even size
and starts with S in the induction. There is no violation.

Consequently a violation uses an exception on the **outgoing**
side. Reverse the order of blocks and reverse both arm lists in
each block, interchanging the roles of the two ends of the
matching. A two-center block that had switches on both sides
still does, but now its opposite side is outgoing. Any block
at the beginning or end has at most one switch, so cannot violate
the condition in either reading. Each matched X occurs just once.
Thus any one exception can spoil at most one of the two readings
of a given matching. With at most one exception, at least one
reading works. This holds for arbitrary nested matchings,
including ties in weight.

The optimizer [hook_pairs.fold](hook_pairs.py) tries both readings
of the initial optimum and now also of a replacement optimum found
by the [rounding search](round_up.py). The single-block inside
and spare-unit arguments use no switches. Their only short-pair
hypothesis is the intervening Y on neighboring even X advances,
which still holds since the short X pair is the entire run.
We therefore have the [S60 weighted test](INSIDE.md#a-stronger-weighted-drawing-test)
and all S63 numerical lower bounds. The fold includes every skipped
residue with its full prescribed length. In particular the total
score reaches the [selected count guarantee](SHARPEN.md#applying-the-bounds-to-the-square-lattice)
even when the selected counts agree. For the full H list, each
parity has contact capacity twice its count plus its number of H
ends, giving \(\mathrm{OPT}\le2z+2\). The unrestricted
[small-count theorem](UNIVERSAL.md) covers the remaining small cases.

## A strict bound at unequal selected counts

Write \(g(x,y)\) for the lower bound in [selection.py](selection.py).
At \(x<y\) the strict statement is [S62, equation (4)](SELECTION.md#useful-consequences).
At \(x>y=z\ge4\), the ceiling already suffices unless \(z=4k-1\),
where \(k\ge2\). Put \(d=x-z\) and let \(\ell\) be the odd number
of lone Y's in the choice of units being priced. We show that the
lower bound on the half-contact weight \(H\) is at least \(6k+1\).
Both caps \(z\) and \(\lfloor3(\lceil x/2\rceil+1)/2\rfloor\)
reach \(3k+1\), so the S60 rule then gives the result.

By [S63, equation (3)](SHARPEN.md#one-omitted-site), the excess
of the lower bound for \(2xH\) over \(3x(z+1)\) is at least
\[
       (d+2)z+(2d+1)\ell-3x
             =(d-1)(z-1)+(2d+1)(\ell-1).
\]
If positive this gives \(H>6k\). The only remaining possibility
is \(d=\ell=1\). Then \(x=4k\) and there are \(B=2k\) units.
By the strict S63 bound the cardinality satisfies
\(F>3k/2+1/4\). Thus \(F\ge(3k+1)/2\) by integrality, and
\(4F-1\ge6k+1\) since there is just one light unit. All
these bounds enter the optimization before minimizing over the
number of S units.

## The cyclic selection algorithm

As in [S62](SELECTION.md#finding-the-best-selection), the
unpadded variant is used only for an even word of length at
least four with both endpoints H. Require the seam gap between
selected sites to be at least three, so no two-step cluster
or X pair crosses it. Opening the closed drawing then adds one
distinct endpoint contact. In the padded case the seam already
has this separation.

Scan the residues using the capped age from S62 and the following
eleven tags from [selection.py](selection.py).

* O and E record an odd or even current Y cluster. Lowercase
  o and e additionally mean this cluster is the right neighbor
  of a pair with two short sides.
* A denotes a first X with a long entrance from Y. B and C
  denote a first X at distance three from an odd or even
  cluster, respectively.
* T, U, V denote completed X pairs that started at A, B, C
  respectively. X denotes an ordinary longer X run.

Extend Y at gap two by toggling parity and preserving case.
When a cluster ends, pay one exception if its tag is o.
On the first Y after U or V at distance three, start in o
and also pay one exception for the left neighbor precisely
when the tag was U. Other new clusters start in O. The X rules
are as in S65, forbidding a third X in a run with a short gap
and a short gap inside a longer run.

Start the exception count at zero, reject values above one,
and require the final tag and age to equal their initial values.
Costs are charged on transitions, so each completed cluster
and each relevant left neighbor is tested once, including when
the corresponding tags span the seam. In a cycle containing
both parities the true Y-cluster start and first X refresh
their tags, fixing the stated interpretation. At each state,
age, exception count and X count, retaining the most Y's is
safe by the same monotonicity and first-take argument as S62.
The scan and subsequent matching and drawing use quadratic
time and space.

## Repairing the seam after one omission

Let \(m\) be the smaller original count. Apply S16 if \(m\le16\).
The S62 and S63 cases proved by counts alone hold directly.
For opposite H endpoints, reverse the description as needed so
index zero is X and the last position is Y. Assume exactly
one H has been omitted from a padded selection.

* If X at zero is selected, take it out of the selection.
* If it was omitted and index one is a selected Y, inspect the
  two-step cluster starting at one. For odd length remove Y at
  one. For even length remove **both** Y sites at one and three.
* If zero was omitted and the first two selected sites are X
  at two and four, remove X at two. Otherwise keep the selection.

The resulting unpadded seam has gap at least three. As in S62,
no short pair is created across it. When the final Y remains,
a new flank of length three would require X at two. If originally
paired with zero, that X is now single. If originally paired
with four after zero was omitted, it has itself been removed.
When the final Y was omitted a new opposite-parity gap at the
seam is at least five.

Removing an initial Y needs more care. Its preceding Y is the
last endpoint with no X between them. Any nonempty remainder
of the initial cluster now has even size, so its rightmost Y
cannot add an exception. Its gap from the last endpoint is at
least four. If the whole cluster disappears, the next X has
index at least four and therefore a long entrance across the
seam. No two X runs merge through a removed Y. This proves
legality in every case.

If both counts still reach \(m-1\), the score before opening
is strictly greater than \(3(m-1)/4\). If either count drops
to \(m-2\), the other is at least \(m-1\). Indeed removing two
additional Y's only happens after the original omission was X.
The strict unequal-count result gives the same strict bound.
Opening adds one, for at least
\[
          2+\lfloor3(m-1)/4\rfloor\ge\lceil3(2m+1)/8\rceil.
\]
This proves the opposite-endpoint assertion, including all
balanced one-omission cases.

## Verification

[audit_clusters.py](audit_clusters.py) checks 320 targeted subset
tables including 105 traces outside S65, 600 maximum matchings
and 2,398 actual drawings. Physical recounting confirmed 51,993
claims. Of the tested plans 57 required choosing the direction
for the stated proof. [audit_cluster_seam.py](audit_cluster_seam.py)
checks 13,824 unequal-count comparisons, 53,656 short seam repairs
and 240 longer balanced examples with reconstructed walks.
In 163 of the short cases removing just the Y at one would
break the selection condition. The longer examples deliberately
force this issue. See [STATUS](STATUS.md) for the reproducible
induction and selector commands. Pending external review and
formal verification.

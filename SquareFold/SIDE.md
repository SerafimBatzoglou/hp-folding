# A switch without restrictions on either flank

**Update.** [S70](HEAVY.md) closes every full-list exception below.
The two numerical gains use the same drawing algorithm.

Work with a finite linear word on the square lattice. Both ends are
free. Select H sites with no two consecutive and at least one on
each index parity, called X and Y. Append four P's if the length
is even and five if odd and read cyclically. All distances count
the original steps, including skipped sites.

**Condition.** In the selected list between successive Y's allow

* any run of X sites with all successive distances at least four,
  including an empty run, or
* two X sites at distance two.

In addition **one** run of three or more X sites can have a single
gap of two at either end, all other gaps at least four. There are
no further restrictions on Y sites or on the distances from the
short pair to its neighbors.

**Theorem.** Form the [S59 units](HOOK_PAIRS.md), one X per
center, greedily pairing Y sites at distance two into S units and
leaving L singletons. Let \(H\) be the maximum weight of a circular
nested matching of X to S or L, paying four for S and three for L.
The algorithm constructs a self-avoiding unit-step walk of the
whole word with at least \(\lfloor H/2\rfloor\) nonconsecutive
H–H contacts. For an even word of length at least four with two H
ends we may instead use the unpadded circle, requiring a selected
gap of at least three across the seam. This gives an extra contact.

Write \(x,y\) for the two selected counts and \(z=\min(x,y)\).
For \(z\ge3\) the floor alone guarantees \(\lceil3z/4\rceil\),
plus one when \(4\mid z\). On **full lists** meeting the condition,
the combined solver achieves three eighths of optimum, except
possibly when **all** the following hold.

1. The counts differ and the smaller count \(m\) is at least 18
   and congruent to two modulo four.
2. Both endpoints are H's on the minority parity.
3. Either \(x=y+1\) or \(x<y\).

Below we narrow the count possibilities further. Earlier results
including [S66](CLUSTERS.md) still apply in their own ranges.
For selections on arbitrary words use the original counts to upper
bound the original optimum. Selection, matching and drawing take
quadratic time and space.

## Orienting a matching

Read the matching from outside in, in blocks with X on the same
arm. In each cluster of matched Y sites two apart put the singleton
first if odd, then the pairs. This preserves charge as in
[S65](FLANK.md). Each S lies wholly within such a cluster, and
there is at most one retained L per cluster.

After any X advance of two within a block, require either the
end of that block or a following X advance with a hook. A hook
is an intervening H at odd distances at least three from both
centers. A matched pair occupying its entire X run guarantees
this, since a selected Y must intervene before the next X.
For the one longer exceptional run, if both sites of the short
pair are used, they occur on the same arm and in the same block.
Indeed no other used site intervenes and each boundary between
arms separates endpoints of an opposite pair. Reverse the entire
matching, if needed, so these two X's end the exceptional run
in the inward reading. Again the next X in this block, if any,
must be beyond a Y. This explains why only one exceptional run
is allowed. The proof below needs no hook **before** the short gap.

## The new switch

Use the [S59 interfaces](HOOK_PAIRS.md#interfaces-and-drawing-rules).
The old Y and X are at \((0,0),(1,0)\). Require the right outer
ray and all higher rows free. On the left advance an odd \(d\ge3\)
to the new X. On the right advance an odd \(e\ge3\) to a first Y
and an even \(r\ge2\) farther to a last Y. Put
\(t=(d-3)/2,\ a=(e-1)/2,\ b=r/2\). Interpolate with unit steps
between successive corners, ignoring duplicate consecutive corners.

~~~
(0,0) (0,1) (-t,1) (-t,2) (0,2) (0,3)
(1,0) (1+a,0) (1+a,1) (1,1) (1,2) (b,2) (b,3) (1,3)
~~~

The first path uses \(3+2t\) steps and stays at horizontal coordinate
at most zero. The second stays at coordinate at least one and uses
\(1+2a\) steps to the first Y, then \(2+2(b-1)\) to the last.
Each row interval is simple. The first Y touches the **old** X
and the last Y touches the new X. These are distinct contacts,
the former along an advance of at least three and the latter
across the arms. The new X ray is clear and so is the Y ray
when \(r=2\). Thus mask 1 suffices on entry and the output mask
is 3 for \(r=2\), 1 otherwise.

## Finite induction

Here are the full changes to [S65](FLANK.md). The input stream
charges each matched X against an L, S or T. S and T each have
two Y sites at distance two. T continues a two-step cluster
and the others begin a cluster. At a new block, including the
opening, use L or S only. The incoming Y distance is odd at
least three there. Elsewhere it is two for T and even at least
four for a new cluster. Use X label 3 at a switch, 2 for an
exact short advance, 6 for a promised hook, and 4 for other
even advances of at least four. After 2 allow only a switch
or 6. The opening distances are placeholders.

A record consists of an interface, pending X and Y suffixes
\(I,J\), and a lower bound \(v\) on twice the score minus charge.
Use the S65 moves and the new switch, with the following rules.

1. Start empty in the opening interface at zero. At a switch
   discard records with pending X. Skip any pending Y sites,
   increasing the lower bound on the switch advance to X from
   three to five if at least one was skipped. This adds at least
   two steps on the arm from the last used Y. Larger distances
   of the same parity are allowed for every nonexact label.
2. Append one X and the corresponding one or two Y sites,
   subtracting three for L or four for S or T. Apply zero or
   more moves in order, adding twice the score earned. A move
   uses the next X and consumes one to three Y sites, using
   the last and optionally one earlier site. The first used
   site is among the first two. Sum the gaps traversed on each
   part of the advance.
3. Also save the best pre-switch balance with no pending X,
   mask 3 and at least one pending Y when entering L. If the
   next letter has X gap two and is L or S, use the
   [S68 switch](ONE_TURN.md#a-switch-with-only-one-unused-site)
   from that saved record. The last pending Y supplies the
   intervening R, at even distance at least two from the old Y
   and odd distance at least three from the first new X. The
   new Y gap is at least four. Consume both X sites and the
   first two Y sites for three contacts, returning to mask 3.
   The resulting balance is the saved balance for L or one
   less for S, with the S mate pending in the latter case.
4. Maximize for each interface and suffix pair. Keep only
   \(|I|\le1,\ |J|\le2,\ v\ge-4-4|I|\), replacing \(v\) by
   \(\min(v,2+(v\bmod2))\). All discards and truncations only
   weaken the score proved. A larger free mask at equal or
   better balance may replace a smaller one. Test after every
   letter for a surviving record with empty X suffix and
   \(v\ge-1\).

The state is the resulting finite table, the restriction after
a short X advance and the optional saved value for step 3.
Two implementations exhaust the reachable states, starting with
the empty stream. Both pass the terminal test on every edge.

| Implementation | States | Transitions |
|---|---:|---:|
| [Python](check_side.py), explicit suffixes and mask pruning | 89,900 | 850,153 |
| [C++](audit_side.cpp), common buffer and recursive assignment | 166,268 | 1,570,099 |

C++ also lowers a delayed switch label back to three. Each proof
works independently by induction on the input length. The terminal
inequality \(2\,\mathrm{score}\ge H-1\) gives exactly the stated
floor. The [physical optimizer](hook_pairs.py) tries both readings,
uses actual distances and allows two leftover Y sites per block.
Its bounds on the number of remaining Y sites follow from one
to three sites per remaining center and at most two left over.
It may take the [S67](TURN_PAIR.md) improvement in step 3 with
the same exit. Closing the arms draws every skipped residue.
Delete the padding or open the seam. The seam edge is distinct
from the selected contacts by the required gap. An auxiliary
intervening H used on an arm is strictly inside its advance.
A claim on that arm spans at least three steps and a claim to
the opposite arm has a selected site intervening on each arc.

## Selection and arithmetic

The [selector](side.py) uses the [S62](SELECTION.md) circular
scan with distance capped at four. Its tags are Y, A for the
first X, D for a short pair, M for a longer ordinary run
(including two far X's), E for a trailing short pair in a
longer run and F for a leading short pair in a longer run.
Charge one exception for M to E or D to F and permit at most
one. Y resets the tag. Return to the initial tag and capped
distance to enforce the cyclic condition. For each X count
keep the largest feasible Y count and a witness. The minimum
of [S63's numerical weights](selection.py) over all possible
numbers of pairs is nondecreasing in Y at fixed X by the same
argument as in S63, so taking its floor after division by two
preserves this optimization. Draw only the best selection.

By S63, for each pair count the integer lower bound on \(H\)
satisfies \(2H\ge3(z+1)\) for \(z\ge3\). For \(z=4k+r\) the
floor gives at least \(3k+1,3k+1,3k+2,3k+3\) respectively.
For the full list use [S16](UNIVERSAL.md) at \(m=z\le16\).
Each parity contributes a degree cap of twice its H count plus
its number of H endpoints. Thus at residue one we might need
one more contact if the minority has an H endpoint, and at
residue two only with **two** such endpoints. For equal counts
at residue one the extra is needed only with opposite H ends.
Then delete the X endpoint from the selection and use the
unpadded circle. The gap is at least three since the neighbor
of the deleted endpoint is P. Deletion shortens a run at its
end and the remaining seam cannot be a short X gap. The new
minimum is \(4k\), giving \(3k+1\) plus the seam contact.

For unequal counts set \(s\) equal to the number of S units,
\(\ell=y-2s,\ B=y-s\). To gain the contact at residues one and
two respectively it suffices that \(2H>3m+3\) and \(2H>3m+4\).
If \(B\ge m\), the strict [S63 cardinality bound](SHARPEN.md)
gives \(F>(m+1)/2\), so \(H\ge3F\) suffices in either case.
Otherwise S63 equation (2) with \(C\ge B\) gives the following.

* For \(x=m,\ y=m+d,\ P=x-B>0\),
  \[
  2xH\ge 3m^2+3m+d^2+d+(4d-2)P .
  \]
  This settles residue one and also residue two if
  \(d^2+d+(4d-2)P>m\).
* For \(x=m+d,\ y=m\),
  \[
  2xH\ge3mx+(d+2)m+(2d+1)\ell .
  \]
  At residue one this suffices for \(d\ge2\) or \(\ell>1\).
  When \(d=\ell=1\), \(x=2B\), so \(4F>3B+1\) and
  \(H\ge4F-1>3B\) suffice. At residue two this works for
  \(d\ge3\) and for \(d=2,\ell\ge2\). For \(d=2,\ell=0\)
  use the second denominator from S63 as in its one-omission
  proof with \(x=2B+2,\ B\ge9\), giving \(8F>3m+4\).
  For \(d=1\) the only possible gap requires \(3\ell\le m+4\).

## Checks

The [audit](audit_side.py) tests 9,261 local paths, 889,856
literal subsets against 640 selection tables and 49,681
claimed contacts across 2,202 physical walks. These include
500 examples using the longer exceptional run. It checks
23,040 count pairs. A 64-site fixed plan of weight 31 in
the audit draws exactly 15 contacts in either reading, even
after recounting. Rounding that plan up would require an
additional argument or a different drawing. The full solver
passes every comparison through length 15. See [STATUS](STATUS.md)
for commands. External review and formal verification are pending.

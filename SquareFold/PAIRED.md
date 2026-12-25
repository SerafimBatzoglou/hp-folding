# Paired partners with unrestricted three-step joins

Consider any finite linear HP string on the four-neighbor square
grid. Select H sites, calling the sites of one index parity X and
those of the other Y. All distances below count **original backbone
steps**. Impose just these conditions.

1. No two selected sites are consecutive.
2. The selected Y list partitions into disjoint pairs of distance two.
3. Split the selected X list at every gap of at least six. Within
   a part, at most one gap is two. Any number of four-step gaps
   before and after it are permitted.

In particular **all** X–Y distances of three are allowed. This
removes the extra separation hypothesis of [S53](BRIDGE.md).
The word may have HPH on both parities, and arbitrary H sites may
remain unselected.

**Theorem.** Keep one token per X and one per pair of Y's in cyclic
order. Every nested matching of \(F\) opposite tokens can be drawn
as an injective unit-step walk of the whole word with at least
\(2F\) distinct nonconsecutive H–H contacts. Both ends are free.
For \(x\) centers and \(b\) pairs, [paired.py](paired.py) and
[bridge.select](bridge.py) optimize the count certificate
\(2f(x,b)\) over both parities and all legal selections in
quadratic time. Here \(f\) is the symmetric integer bound from
[S63](SHARPEN.md), using the smaller count for counts zero or one.

**Corollary.** The combined [solver](solve.py) achieves
\(3\,\mathrm{OPT}/8\) whenever these conditions hold for the whole
H list **or after ignoring a single X**, with arbitrary parity
counts and free ends. More generally, if any selection satisfies
\(16f(x,b)\ge3U\), the result follows at once, where
\(U=\min_i(2h_i+e_i)\) uses the original H counts \(h_i\) and
H endpoint counts \(e_i\) by parity. Each contact uses one site of
each parity, with capacity two per H plus one at a chain end.
Thus \(\mathrm{OPT}\le U\).

## Two drawings of every prefix

Add four P's if the length is even and five otherwise to form an
even circle. Any X gap across the seam is even and at least six.
A paired Y token occupies consecutive selected positions by
nonadjacency. Read the matched positions inward on opposite arms
of the circle. Each step uses one center X on one arm and one Y
pair on the other. Call its two sites first Y and mate in the
inward order of that arm. A switch exchanges the X and Y arms.

Within a block without switches let \(d\) be the advance to the
new X. If several steps have \(d\le4\) with no intervening longer
step, at most one of them can have \(d=2\). Indeed each such
advance stays in one original X part, even when some X sites are
skipped. Two distinct two-step advances would need two different
short gaps there. This remains true reading in reverse.

After each step construct **two alternatives**, each earning two
contacts per center so far.

* V is the vertical ending of [S59](HOOK_PAIRS.md#interfaces-and-drawing-rules),
  with the new X below its mate. Both new partners were used.
* H is a horizontal ending with all higher rows clear. Either
  both partners were used and the ray on the Y side is free,
  or the drawing stops at the first Y, leaving its mate pending.
  In the latter case no ray is required.

A pending mate in H is possible only after a two-step advance
in the current block followed by zero or more four-step advances.
Hence H is always ready with its free ray just before \(d=2\).
The alternatives are separate drawings. Their partial paths
never need to be superposed.

Use the [S59 moves](hook_pairs.py), translating and reflecting
to put the new X arm on the left. Within a move let \(e\) be the
actual distance on the opposite arm to the first partner used and
\(r\) the distance to the second, zero for a single. The following
rules give the complete induction.

**Opening.** Use the two double openings with \(r=2\).
One gives V, the other H with its Y ray free.

**Switch.** From H use the ordinary switch into V. From V use
the low pivot into H with the Y ray free. Both take the two
nominal partners, so \(r=2\). The two advances are odd and at
least three. A pending mate on the incoming H arm only adds
two to the advance through it. The ordinary switch requires
no incoming ray. This is where keeping both drawings avoids
the longer switch formerly needed in S53.

**Two-step X advance.** Obtain *both* alternatives from H,
which has no pending mate and has its Y ray free. Use the
height-two turn with \(r=2\) to obtain V. For the other drawing
use the right slide with \(r=0\) to reach the new first Y.
The new X touches both the **old** last Y and this first Y.
Leave the mate pending. In local coordinates the old X and Y
are \((0,0),(1,0)\). The new X passes through \((0,1)\) to
\((1,1)\). With \(a=e/2\ge1\), the other arm goes from
\((1,0)\) via \((1+a,0),(1+a,1)\) to \((2,1)\).
This explains both the extra contact and why the outgoing
Y ray need not be clear.

**Even X advance of at least four.** From V take the pivot
with the nominal pair. It works for all even \(e\ge2\) since
\(r=2\), restoring V. From H take the horizontal double of
[S11](CAPACITY.md). That move is permitted if \(e=2\), the
incoming Y ray is free, or \(d\ge6\). It leaves the Y ray
free whenever \(r=2\).

* With no pending mate take the nominal pair, using the free ray.
* With a pending mate and \(d=4\), take the pending site and
  the new first Y. Now \(e=2\) exactly, and the second gap
  \(r\) may be any positive even length. Leave the new mate
  pending. This works for arbitrarily many repetitions.
* With a pending mate and \(d\ge6\), pass over it to take the
  nominal pair. The advance \(e\) includes the skipped site.
  This restores H with no pending mate and with the Y ray free.

These moves establish the invariant, including the asserted history
of each pending mate. Each uses only the free region of its
incoming interface as verified in S59. End either drawing by the
usual U cap on the remaining odd interval, including a pending
mate if present. Each added edge has the new X as its center and
a distinct selected Y as partner. In particular the two contacts
of a slide are new even when the old Y has served an earlier X.
No selected X and Y are consecutive along the backbone. The caps
and advances include every skipped residue at its actual index.
Removing the padding gives the claimed walk. For \(F=0\) a straight
walk suffices.

## Selecting and drawing

Use the [S53 scan](BRIDGE.md#selecting-the-sites) with the
three-step restrictions removed. Take an X token at one H of
the center parity or an S token at two H's of the other parity
at positions \(i,i+2\). Reject a start less than two after the
previous end, including overlaps. After S the next X always
starts a fresh part, since an intervening Y forces an X gap
of at least six. Forget history at gaps of six or more. Otherwise
an X after X preserves the short-gap flag at four and sets it
at two, with the latter allowed only if the flag was clear.
There is no restriction on starting S beyond nonadjacency.

For each number of X's and each of these constantly many histories,
keep the most S's. This is safe by monotonicity of \(f\) in
[S63](SHARPEN.md). Trace back the best count and run the
[circular interval algorithm](priced.py) on those tokens.
For each step of the resulting plan [endings](paired.py) stores
two predecessor pointers and moves. The final traceback draws
either witness, and the code scores both. Time and space including
the matching and selection tables are \(O(n^2)\). The combined
solver may stop as soon as another candidate certifies three
eighths via \(U\), or on its exact three-arm family.

## One X can be omitted

Write \(m\) for the **original** smaller H count. Apply
[S16](UNIVERSAL.md) if \(m\le16\). Otherwise, by monotonicity
use counts reduced to the worst case after losing one X.
For \(A\ge B\ge2\), (1) of S63 gives
\[
                    2f(A,B)>2B-\frac{B(B-1)}{A}.
\]

* For equal original counts use \(A=m-1,B=m/2\), where \(m\)
  is even. The right side is \(3m/4+m/(4(m-1))\). Since
  \(U\le2m+1\), the next integer above \(3m/4\) suffices for
  either even residue.
* If X was the majority, use \(A=m,B=m/2\), again with even
  \(m\). The right side is \(3m/4+1/2\). The strict inequality
  gives at least \(3(2m+2)/8\) by integrality.
* If X was the minority, use \(A=m-1\) and \(B=\lceil(m+1)/2\rceil\).
  For odd \(m\) the right side is \(3(m+1)/4\).
  For even \(m\) it is \(3m/4+5/4-3/(4(m-1))\). Both suffice
  for \(U\le2m+2\).

The conclusion includes all three-step joins in both directions
and allows a discarded X anywhere, including an endpoint.

## Checks

Run [check_paired.py](check_paired.py) and the independent C++
[audit_hook_pairs.cpp](audit_hook_pairs.cpp) replay as in
[STATUS](STATUS.md). The Python search explores the larger
S59 move set with neither hook bonuses nor longer switch
requirements. Label 8 denotes every even advance of at least
six to disable the old special label for an intervening H.
The C++ replay uses label 6 and turns off the hook explicitly.
The searches cover 168 states and 1,048 transitions in Python
and 231 states and 1,439 transitions without mask dominance
in C++. The proof above is independent of these searches.

The remaining checks cover 180,901 count pairs and 65,536 literal
subset maxima for length 15 with both parity choices. On 1,200
plans, both readings and both endings give 4,800 physical folds.
All 110,192 claimed contacts were verified from index pairs
and coordinates. The traces include 8,014 slides, 2,803 carries,
5,955 clearances at long advances, 536 switches with an incoming
pending mate and opposite advance three, and 1,055 pending mates
at the cap. Of the selected lists, 886 fail both the S53 test
for the tested orientation and S59 in either orientation.
Another 240 walks test the new selector. These computational
checks supplement the proof, pending external review and formal
verification.

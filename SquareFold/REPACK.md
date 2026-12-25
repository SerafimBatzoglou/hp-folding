# Repacking short pairs against arbitrary spacings

**S84.** Consider a linear HP word with both ends free on the ordinary
four-neighbor square lattice. Count adjacent, nonconsecutive H pairs.
Let \(m\) be the smaller count of H sites by index parity. For any
fold, each contact uses one H from each parity, and an internal H
has at most two contact slots. Consequently \(\mathrm{OPT}\le 2m+2\).

**One-sided theorem.** Suppose the word has no HH. Choose either
index parity X. On that parity form maximal clusters of H sites
spaced two steps apart. Let
\[
             P_X=\sum_{\text{cluster lengths }t}
                         \left\lfloor(t+1)/3\right\rfloor,\qquad
             k=\max(0,m-2P_X).
\]
The polynomial algorithm [solve.best](solve.py) attains at least
\(3\,\mathrm{OPT}/8\) whenever
\[
                k(k+1)\le
               \begin{cases} m & m\text{ even},\\
                             2m & m\text{ odd}.
               \end{cases}                                      \tag{1}
\]
There is no restriction on the other parity. In particular, the
theorem holds if every X cluster has size two. It permits arbitrarily
many such pairs in the same parity run, arbitrary spacing between
them and a growing number of exceptions.

**Two-sided theorem.** Select H sites with no two consecutive on the
backbone. Pad by four P's at even length and five at odd length to
make an even circle. In cyclic order partition the selection into
pairs of the same index parity. The internal gap of any pair can be
**any positive even number**. Require a gap at least four between
consecutive pairs of the same parity. If each parity supplies at
least \(B\ge2\) pairs and \(m\le 2B+3\), the algorithm attains
\(3\,\mathrm{OPT}/8\). Here and below selection keeps the whole
word for the drawing. In particular HH is allowed in the input.

The first theorem also has a selection version with HH, given
below. Both proofs are computer-assisted. The unrestricted case
remains open.

## The local matching rule

Use the padded circle. Take any nonconsecutive selection in matched
order \(i_1,\ldots,i_s,j_s,\ldots,j_1\) where each symbol stands for
a unit of one or two sites of a single index parity. Units \(i_l,j_l\)
are of opposite parity. Read each arm inward, reversing the sites
of each \(j_l\). A gap always counts original backbone steps.

We use the following two choices for each matched pair of units.

* **Two against one.** The two sites of the double are two steps
  apart. Count one point.
* **Two against two.** Count two points. The internal gaps can
  independently be short (two) or long (at least four), subject
  to the following rule. If the incoming gap on exactly one arm
  is two, the double on the **other** arm has to be short.

An opening has no short incoming gaps. At a change of parity on
the first arm both advances are odd and at least three. Such a
change always satisfies the incoming-gap rule.

**Drawing lemma.** With total \(K\) points the walk constructed in
[repack.py](repack.py) scores at least \(\lceil 3K/2\rceil\).
In particular a two-against-one match earns three half contacts
even if it enters on a short gap on either or both arms. There
is no limit on how often this can happen.

### Verification of the drawing lemma

Use the geometry of the [S83 induction](SWING.md#1-the-drawing-theorem),
including the [even moves of S82](BILATERAL.md#drawing-lemma-for-two-grouped-arms).
For each arm encode the advance to a first site followed, for
a double, by its internal gap. During an unchanged orientation use
\[
 L=(4),\quad Z=(2),\quad S=(4,2),\quad T=(2,2),\quad
 D=(4,4),\quad R=(2,4).
\]
The symbol 4 denotes any even length at least four. At an
opening or a switch use L, S, D and replace the initial advance
by the opening convention or the odd lower bound three.
The 20 ordinary letter pairs are the eight ways to meet a
singleton with S or T, and the sixteen double pairs excluding
DT, TD, DR, RD. At a switch or opening there are six choices.

The interface is horizontal with the indicated outer rays free
or vertical with either arm low, as in S83. A record stores the
interface, two pending lists of advances and a lower bound on
twice the number of contacts already made minus three times the
number of points fed. A state is a collection of such records
attainable on the same input. One record suffices at termination.

Open horizontally with one site from each unit and both rays
free, scoring one. Alternatively use the first site of one arm
and both sites of the other, scoring two. To see the latter
openings for **all** internal gaps \(2b\), let the outside length
be \(2a+1\), with \(a,b\ge1\). With the singleton contact site
at \((0,0)\) use either sequence of waypoints, filling in all
unit steps and reflecting if needed.
\[
\begin{aligned}
 &(0,0),\, (0,-a),\, (1,-a),\, (1,0),\, (b,0),\, (b,1),\, (0,1),\\
 &(0,0),\, (-a,0),\, (-a,-1),\, (b,-1),\, (b,0),\, (1,0).
\end{aligned}
\]
In the first line the new top is vertical with low site \((0,0)\).
In the second line the first partner is \((0,-1)\) and the last
is \((1,0)\). The partner's right ray is free only for \(b=1\).
The two paths are simple, with both partners adjacent to the
site at the origin. The unused sites of the opening units stay
pending. The code passes the actual internal distance to the
opening routine.

For each later match append its advances to the pending lists.
At a change retain only records which have already consumed a site
on each arm in the preceding orientation. Pass over the remaining
pending sites, subsuming them in the new odd advances. With \(p\)
passed sites an advance is at least \(3+2p\). All traversed
advances on one arm add. The S83 moves apply to these lower
bounds because a literal two stays two, longer even advances
can only increase by even amounts, and odd advances can likewise
increase. The variable internal gaps of a new double need no new
move. The S83 moves already allow taking a second partner at any
positive even advance, including across skipped sites.

Charge each match three times its points on entry. At each feed,
including the opening, close under the S83 moves, adding twice the
gain per move. Each move consumes a nonempty prefix on both arms.
After closure retain at most two pending advances per arm, so
closure itself handles at most four per arm. A nonnegative balance
permits stopping. Close the remaining arcs, including the pending
sites, by the S83 cap. Across the arms both cap lengths are at
least three. All credited same-arm contacts in the moves span
at least three steps. Deleting the padding therefore leaves the
claimed contacts, a self-avoiding walk and two free ends.

[Forward checker](check_repack.py) processes the moves in decreasing
order of the smaller pending length. Keep the best balance per key,
discard balances below \(-16\), and clip from above at \(2+(v\bmod2)\)
for balance \(v\). A horizontal ray promise may always be weakened.
For each successor check that some record has nonnegative balance.
If this successor supplies all records in any previously retained
state at equal or better balances, that state's continuations
suffice. All other successors are added to the queue. This is an
induction on arbitrarily long inputs, since moving to a covered
state only weakens witnesses for the prefix just read.

[Independent replay](replay_repack.py) uses the separate S83 move
table without solver imports. It recursively enumerates prefixes,
retains all weaker ray promises, drops balances below \(-12\)
and clips above one. It checks the final set afresh for all six
openings and all 26 successors per noninitial state.

| Calculation | States including root | Transitions verified |
|---|---:|---:|
| Forward | 826 | 21,456 |
| Replay, final closure | 374 | 9,704 |

Both checks establish the nonnegative balance test. The actual
scheduler maximizes over the same moves with actual distances and
keeps the best untruncated score per interface and pending suffix
after each feed. Thus \(2V\ge3K\), proving the lemma.

## From individual matches to the one-sided theorem

Allow an arbitrary input. On the padded circle select H sites with
no two consecutive. On X require that the selected sites consist of
short pairs with at least four steps between pairs. The selected
Y's have no further restriction. Write \(A\ge B\ge2\) for the two
selected **site** counts, in either order. By [S63](SHARPEN.md)
the maximum number \(F\) of nested individual matches satisfies
\[
                       F>B-\frac{B(B-1)}{2A}.                       \tag{2}
\]

Consider such a matching, still on individual sites. In the cyclic
list of matched sites each X run comes from one or more original
X runs in the selected list. For precision, treat each original X
run separately. Its matched sites occupy a consecutive segment on
one arm of the matching. Indeed each of the two cuts separating
the arms is between opposite matched colors. An original run
cannot contribute matched X's on both sides of such a cut.
Within that run all X's belong to whole short pairs, since no
selected Y can lie inside a gap of two.

If \(f>0\) sites of that run were matched, replace them by
\(\lceil f/2\rceil\) whole short pairs from the run. There are
enough by evenness of its size. The new positions preserve the
cyclic order relative to every other used run. The two cuts can
be placed again between the extreme matched units. Read inward
on that arm, taking the corresponding \(f\) opposite Y sites
in their matching order, two at a time and one last single if
needed. Consecutive Y partners grouped together have the same
parity, so their internal gaps are even but otherwise arbitrary.

This gives exactly \(f\) points. The incoming gap into an X pair
is never two. If the Y arm enters by two, the opposite X pair is
short, as required. At a change both advances are odd. Thus all
runs together yield \(K=F\), even when the unused X site of a
last pair was needed for an odd run count. By (2), it suffices that
\[
                  2AB-B(B-1)\ \ge\ 2A\lfloor m/2\rfloor.           \tag{3}
\]
Indeed \(F\ge\lfloor m/2\rfloor+1\ge(m+1)/2\), so the drawing
gives at least \(3(m+1)/4\ge3\,\mathrm{OPT}/8\). This is the
promised selection version, with \(m\) from the **original** word.

Without HH, in each X cluster take the first two sites out of
each successive three, keeping a final two if available. There
are \(P_X\) pairs, and the separation between pairs is at least
four. Take every Y site. We may assume \(m\ge17\) by
[S16](UNIVERSAL.md). Then \(A\ge m\) and \(B\ge m-k\ge2\)
under (1). The expression in (2) is nondecreasing in each count
on \(A\ge B\). Substituting \(A=m,B=m-k\) gives
\[
        \frac{m+1}{2}-\frac{k(k+1)}{2m}.
\]
This is at least \(\lfloor m/2\rfloor\) by (1), proving the
one-sided theorem. Strictness of (2) handles equality.

## Matching pairs directly

In the two-sided theorem match whole pairs as tokens, first
keeping exactly \(B\) tokens per parity. The same bound (2)
gives \(F>(B+1)/2\), hence \(2F\ge B+2\). The matched pairs are
still nested on expansion. No incoming advance is two, so every
match earns two points. Therefore
\[
             V\ge3F\ge 3(B+2)/2\ge3(m+1)/4 .
\]
There is also a direct drawing here. Start with a rung and both
rays clear. Within each matched pair of doubles slide once,
obtaining two more contacts. Between matches use a link with
both advances at least four or a switch with both at least three,
earning one and restoring both rays. The two U caps finish the walk.

### Limits of these local moves

The incoming-gap restriction matters for this scheduler. On a
circle of length 36 use the two right units (31,27) and (23,19)
in that inward order. On the left try (0,2) followed by either
(4,6) or (4,8). The letters after opening are respectively TD and
RD. The scheduler certifies five contacts in each case, one below
the proposed six. If one also tries two singletons against one
another for three half contacts, LL SD LL has the same deficit.
The audit records all three examples. They concern the listed
move gains only. Different geometries and different groupings
remain available.

## Algorithm and audit

[repack.search](repack.py) finds the maximum \(K\) without knowing
the selection. Use the S71 compression of P runs, which preserves
parity and distances up through two. Consider every cyclic interval
of width up to \(n-2\) on this even circle of length \(n\). At
maximum width the outside gap is three. Two bits indicate whether
the current left and right candidates are two steps from the
preceding unit on the corresponding arm. Skipping an end clears
its bit. Matching both ends requires H sites at odd separation.

Choose the type of each unit and apply the local rule. A singleton
ends at its current site, a short pair two positions inward and a
long pair any even number at least four inward. Require both final
sites to be H and at least three apart. Continue two steps inward
on both sides with both bits set. An auxiliary interval table
forces the final two H sites, maximizing over shifts by two on
either side designated as long. Its recurrence tries the current
two sites and one more shift on each permitted side. This covers
all choices for the long gaps. Empty plans score zero. Tracing
the maximizing choices and restoring original indices gives the
units. The search takes quadratic time and space, with linear
additional time for input and output. The geometric scheduler
has a bounded number of records per unit, as in S83. The solver
can also use the unpadded even circle with two H ends. With the
same cap restrictions their edge then gives one extra contact
when the circle is opened. The theorems need only the padded case.

[Audit](audit_repack.py) exhaustively searches original indices on
2,582 inputs and closure choices, with agreement on every optimum
of the local rule. It tests 160 selections for each theorem and
450 further generated mixed plans. The index-pair checker verifies
29,782 distinct contact claims within 2,523 drawings, including
2,498 orientation changes. Run from this directory with

```sh
python3 check_repack.py
python3 replay_repack.py
python3 audit_repack.py
```

# A strict three-quarter bound on the smaller H count

**Update.** [S61](SURPLUS.md) settles every full-list case under these
spacing conditions, for arbitrary endpoints and parity counts.

Use the [S59 selection](HOOK_PAIRS.md) on a linear square HP word.
On a circle padded with four or five P's to even length, select
nonconsecutive H sites. Name the two index parities X and Y. Between
successive selected Y's, the selected X's must either be spaced at
least four apart or form a single two-step pair at distances at least
five from the flanking Y's. Write \(x,y\) for the selected counts,
\(m=\min(x,y)\).

**Theorem.** For \(m>0\) a polynomial-time construction gives a
free-ended injective unit-step walk of the original word with score
\[
                        V>3m/4.                                \tag{1}
\]
The strict inequality gains a whole contact at every positive
multiple of four. The selection may omit arbitrarily many sites.
Every residue is drawn at its original index.

**Full-list corollary.** When all H sites meet these conditions,
the [combined algorithm](solve.py) attains \(3\,\mathrm{OPT}/8\)
whenever any one of the following holds.

* The parity counts are equal, or both endpoints are H of
  opposite parity.
* \(m\equiv0,3\bmod4\).
* \(x>y\), except possibly for a **single** extra X with
  \(m\equiv2\bmod4\), two Y endpoints and at least two distinct
  two-step X gaps. In particular, for [S41](CLOSING.md) where
  X never has a two-step gap, **every** \(x\ge y\) is settled.
* \(x<y\) and \((y-x)^2\ge r m\), where \(r=m\bmod4\).

There are further tests below. The unrestricted approximation
theorem remains open.

## A stronger weighted drawing test

Use one unit S for two Y sites two steps apart and L for a lone Y,
pairing greedily from the beginning of each two-step cluster.
Let \(s,\ell\) be the numbers of S and L units, \(B=s+\ell=y-s\),
and \(A=x\). Let \(H\) be the maximum weight of a nested matching,
in half-contact units, paying four per X–S pair and three per X–L
pair. All these are the [S39 conventions](PRICED.md).

**Weighted test.** The algorithm gives at least \(K\) contacts if
\[
 K\le y,\qquad 2K-1<3(\lceil x/2\rceil+1),\qquad H\ge 2K-1.       \tag{2}
\]
In particular it attains
\[
        \min\{y,\ \lceil3(2m+2)/8\rceil,\ \lceil H/2\rceil\}.     \tag{3}
\]
Indeed at \(m=4k+r,\ r=0,1,2,3\), the middle entry of (3) is
\(3k+1,3k+2,3k+3,3k+3\) respectively. Substitution verifies
the middle inequality in (2). The cap by \(y\) matters for the
weighted claim. For example four X tokens and a single L give
\(H=3\) and a one-rung plan only needs to realize one contact.
For the full-list approximation, counts \(m\le18\) are already
settled by [S14](CHAIN.md).

The proof needs a new drawing lemma. It also yields a shorter path
to the strict inequality, bypassing the [S58 count of shifts](ROUND_UP.md).

## One block with an intervening H

In a single block of a nested matching, one arm supplies all X
centers, the other all Y partners. Read the two arms inwards in
opposite directions. Let its half-weight be \(h\). The following
condition suffices for an actual score at least \(\lceil h/2\rceil\).

**Inside lemma.** There is an X site on the partner arm strictly
between the first and last Y sites used, at odd distances at least
three from the two consecutive used Y sites that bracket it.

The X in the condition can be any H of that index parity. In
particular it can be a selected X that the matching does not use.
Regroup the partners into the cluster notation of S59, placing
the singleton first within each odd cluster. This leaves their
order and total charge unchanged. A gap containing the indicated
X has length at least six, so it starts a new cluster even after
regrouping.

Here are the extra moves in [hook_pairs.py](hook_pairs.py). As
in S59, \(d,e\) are actual advances to the new center and the first
used partner, \(r\) the distance to the second used partner or zero.
Use a horizontal start with \(d,e\) both even and at least four.
On either arm of length \(D\) let an intervening H split the advance
into odd parts \(u,D-u\), each at least three.

1. If the ray on that side is available, put the [S14 hook](CHAIN.md#rung-paths)
   on that arm and the standard height-four link on the other.
   The intermediate H touches the old endpoint. Both rays at the
   new level are free. A single gives two contacts and the clear
   horizontal state. For a double, turn the partner above X as in
   [S59](HOOK_PAIRS.md#interfaces-and-drawing-rules). This gives
   **three** contacts and state V, with free rays on the X side.
2. With no incoming ray on the hook side, use a single. Draw the
   hook for the reversed split \(D-u,u\), reverse its path and
   reflect heights by \(j\mapsto4-j\). The only point on level zero
   is the start, the intermediate H now touches the **new** endpoint
   and the ray on that side of the outgoing row may be spent.
   The opposite ray is clear. The score is two.

On the Y arm reflect the X-arm formulas horizontally. The hook
lies strictly inside its advance except for its endpoints. Its
contact has separation at least three both ways around the circle,
and all other contacts are those of S59. This also works across an
unpadded seam having the S59 conditions. In the optimizer, for each
position and direction precompute the first H at odd distance at
least three. Testing the remaining distance then suffices. The
recurrence uses distance three if possible, and otherwise two plus
the distance from the position two steps ahead. Two backwards
passes around the even circle suffice for all distances less than
its length. This leaves the quadratic time and space bounds unchanged.

### Finite proof

Use the single-block part of [S59's induction](HOOK_PAIRS.md#finite-induction-without-a-length-cutoff).
The complete changes are as follows.

* When reading a new cluster after the first, allow two additional
  letters, a marked L or a marked S. Their first Y gap carries a
  flag for an available hook. In [check_inside.py](check_inside.py)
  and [the C++ replay](audit_hook_pairs.cpp) this flag is encoded
  by 16. **It asserts only a split as above**, allowing lengths as
  small as six. The only magnitude test it must pass for ordinary
  Y moves is being greater than two. An advance \(e\) contains at
  most two successive Y gaps, so two unflagged gaps cannot reach
  16. If an advance includes a flagged gap, the same hook is still
  available since all intervening Y distances are even. A flag
  within \(r\) need not be used.
* On X, retain the S59 labels 2, 4, 6 and the opening label 5.
  Six promises a hook. Immediately before and after a two-step
  gap the corresponding nonopening advances must have hooks. This
  is the intervening-Y observation of S59.
* Add the two drawing rules above. The new Boolean is set once
  a marked letter occurs, or a label 6 on X coincides with the
  start of a new Y cluster. This second alternative gives an
  additional sufficient condition beyond the inside lemma.
* For every possible termination check for balance at least zero
  once the Boolean is set, and at least minus one before that.
  Keep the same balance cap, suffix truncations and boundary rule
  as S59. Every test passed.

| Induction | Reachable states | Transitions |
|---|---:|---:|
| Python, dominated ray masks removed | 57,150 | 660,402 |
| C++, all ray masks retained | 157,419 | 1,786,387 |

Of the Python transitions, 642,513 required the upper rounding.
The proof allows the marked gap to face a two-step X advance.
A direct hook on a height-four link there would be illegal.
The induction instead optimizes the assignments of up to three
successive Y's per center and uses the neighboring X advances.
The complete reachable-state check is finite and has no length
cutoff. This proves the lemma for either reading.

## From the inside lemma to the weighted test

Choose a maximum matching. The floor guarantee of S59 handles
\(H\ge2K\). Suppose \(H=2K-1\). A switch gives upper rounding
by S59, so assume a single block of \(q\) centers. We have
\[
   3q\le H<3(\lceil x/2\rceil+1),\qquad q\le\lceil x/2\rceil .
\]
The selected partners include an odd number of L's. They cannot
be all the partner units, since that would give
\(H=4s+3\ell\ge2y\ge2K\).

Trim the partner arc to the first and last used units. If it
contains an X, the inside lemma applies by nonadjacency. If it
contains an unused unit, an S would improve the maximum by replacing
an L and re-pairing in order. An L gives the spare-unit lemma of
[S59](HOOK_PAIRS.md#matching-and-the-source-of-the-extra-contact),
since adding it gives cost \(H+3\) with a positive even L count.
The resulting score is at least \((H+1)/2\).

Otherwise the partner arc consists of just the \(q\) used units.
Look in both directions beyond it to the nearest additional partner.
The two intervening stretches of X's are disjoint, with total length
at most \(x\), even when the additional partner is the same one on
both sides. Extend on the side with at most \(\lfloor x/2\rfloor\)
X's. This leaves at least \(\lceil x/2\rceil\ge q\) centers on the
complementary arc. Re-pair in order. An extra S again contradicts
maximality and an extra L again gives the spare-unit lemma. The
search in [round_up.py](round_up.py) finds such a spare plan
whenever it is needed. This proves (2).

## Arithmetic and free ends

For \(m>0\) we have \(H>3m/2\) by the numerical proof in
[S41](CLOSING.md#numerical-bound). For clarity, if \(B\ge m\),
take \(m\) centers and \(m\) units, getting strictly more than
\(m/2\) pairs by [S52](STRICT.md) or the one-pair case. Otherwise
\(A>B\) and, with \(P=A-B\), [S50](RANKS.md) gives
\[
 \begin{aligned}
       2xH&\ge 3mx+D+3E+M,\\
       D&=\begin{cases}
           d^2+4dP & y=x+d,\quad d\ge0,\\
           d(m+2\ell)& x=y+d,\quad d>0 .
           \end{cases}
 \end{aligned}                                                   \tag{4}
\]
Here \(E>0\) is the [recovery count](RECOVER.md), and \(M\ge0\)
counts strict mixed comparisons. This proves the strict claim on
\(H\). Both \(y\) and the middle entry of (3) are greater than
\(3m/4\). Thus (3) gives (1).

For the full-list corollary put \(G=\lceil3(2m+2)/8\rceil\).
There is no cost for zero optimum. Assume \(m\ge19\) by S14.
The degree bound is at most \(2m+2\), so (1) handles residues zero
and three. At equal counts the degree bound is at most \(2m\)
except with opposite H endpoints. For opposite H endpoints omit
just the X endpoint on the unpadded circle as in
[S59](HOOK_PAIRS.md#counting-and-endpoints). The seam adds one
contact and the new smaller count is at least \(m-1\). Thus
\[
   V_{\rm linear}\ge 2+\lfloor3(m-1)/4\rfloor
      \ \ge\ \lceil 3(2m+1)/8\rceil.
\]
This covers all such endpoints regardless of the balance. The
only possible remaining residues are one and two. In residue two
even one fewer contact in the degree upper bound suffices.

With \(B\ge m\) and unequal counts use [S49](JUNCTION_WEIGHT.md#enough-units)
when \(s>0\). At \(s=0\), [S52](STRICT.md) gives strictly more
than \((m+1)/2\) pairs at unequal counts, sufficient already
with downward rounding. For \(B<m\), (3) and (4) give the
following sufficient test since \(4G-4=3m+r\) in residues
\(r=1,2\):
\[
                         D+3E+M>rx.                              \tag{5}
\]
This proves the \(x<y\) claim at once. A second useful condition
in residue one at \(x<y\) is
\[
                         P^2-E<m .
\]
Indeed [S47](RECOVER.md) gives \(2mF\ge m^2-P^2+E\) for the
maximum number \(F\) of pairs, hence \(F\ge(m+1)/2\) and
\(H\ge3(m+1)/2=2G-1\). In particular \(P\le\sqrt m\) suffices.

Suppose \(x=y+d\). In residue one,
\(d m+3>m+d\) at every \(d\ge1\). In residue two,
\(dm+3>2(m+d)\) for \(d\ge3\). For \(d=2\) it suffices that
\(4\ell+3E>4\). This holds if \(\ell>0\), and if \(\ell=0\)
then \(P=m/2+2,\ B=m/2\) and \(E>PB/x>1\). This proves (5)
except possibly at \(d=1\) in residue two. That last case
requires saturation at \(2m+2\) and two Y endpoints. The
[two-corner argument of S55](CARRY.md) forces at least two
distinct two-step X gaps. Specifically, at each Y endpoint
three X's touch it. The middle of those three X's shares two
further common neighbors with its flanking X's. Saturation
occupies both sites, at least one of which must be P to avoid
three contacts at the internal middle X. That P is bonded to
both X's. The two X's have only two common neighbors, this P
and the given endpoint, so a different endpoint needs a different
two-step X pair. This completes the corollary.

In particular for the **S41** class a remaining instance needs
\(x=m<y=m+d\), a minority endpoint, and either residue one or
residue two with two X endpoints. It must have \(B<m-4\) by
[S49](JUNCTION_WEIGHT.md), \(d^2+4dP+3E+M\le rm\) and in
residue one \(P^2-E\ge m\). These necessary conditions describe
the limitations of the guarantees proved here.

## Reproduction

~~~sh
python3 check_inside.py
python3 check_hook_pairs.py
clang++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined audit_hook_pairs.cpp -o .scratch/hook_audit
.scratch/hook_audit
python3 audit_inside.py
python3 audit_hook_pairs.py
python3 check_small.py 15
~~~

The [one-block audit](audit_inside.py) checks 54,734 claims on
3,200 literal drawings. Half have a marked Y gap opposite a
two-step X advance. It also compares the weighted optimizer to a
separate recurrence and checks the resulting folds on 7,432
odd-weight token strings through length nine. The arithmetic check
covers 615,035 combinations of counts. The [broader audit](audit_hook_pairs.py)
checks 20,289 local moves and 266,477 claimed contacts on 8,278
walks, including 31,033 hook contacts and 2,488 uses of the
preceding partner. These physical checks supplement the inductive
proof and both earlier S59 induction runs. All 65,520 exact comparisons
at lengths four through fifteen passed again, with worst observed
positive-optimum ratio one half. External review and
formal verification remain outstanding.

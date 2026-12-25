# A contact bound from the HH edges, and allowing one unit cap

For a finite square HP word write \(u\) for the number of consecutive
HH edges. Overlapping edges count separately. None of them scores.
Let the two H counts by index parity be \(a\ge m\), and let
\(U=\min_i(2h_i+e_i)\) be the [free-end degree bound](SPARSE.md#parity-and-ends).
Put \(G=\lceil3U/8\rceil\).

**Theorem 1.** On **every** word there is a linear-time construction
with score \(V\) satisfying
\[
                               2V\ge u-2.                           \tag{1}
\]
In particular \(u\ge 2G+1\) suffices for the exact three-eighths
guarantee. The time bound counts operations on word-size coordinates.
The construction is [adjacent.py](adjacent.py).

**Theorem 2.** Take \(m\ge 3\), \(q=\lceil 2G/3\rceil\), and
\(s=\lfloor3q/2\rfloor-G\), which is zero or one. Assume the
[gap test](EXCESS.md) at length \(q-1\), meaning that on each
padded circular parity list, every interval of at most \(q-1\)
gaps has at most two more long gaps than short gaps. Either of
these numerical conditions suffices for the exact three-eighths
guarantee of [solve.best](solve.py).
\[
             (q-1)(m+a)+\frac{u}{1+s}<ma,\qquad
             \text{or}\qquad a\ge m+4.                             \tag{2}
\]
The latter reduces the earlier sufficient surplus of seven to
**four**, with no restriction on adjacent H's. For smaller counts
[the small-count result](UNIVERSAL.md) already proves the ratio.

## Choosing the arms for (1)

Name the parity of the first H site X, the other Y. If either
is absent, \(u=0\) and a straight walk suffices. Let \(y\) be
the total Y count. Cut the linear H list after its first \(y\)
entries. Use **all X sites before the cut** as the left arm in
order, and **all Y sites after the cut** as the right arm in
reverse order. Their counts agree, since \(y\) minus the number
of Y sites before the cut gives both counts. Denote this common
positive size by \(p\). The first X in the entire word is used.

Append two P's at even length and three at odd length and draw
the paired list on this circle. Use the [usual U's](SUBLIST.md#drawings-optimized)
at the two caps. Only the inner cap can have length one. Let \(c\)
be one if it does, zero otherwise. We obtain \(p-c\) noncovalent
rungs, including when \(p=1\). The two drawings below use the
same pairs in the two possible orders. To reverse, reverse the
rungs and exchange left and right, so that the left arm still
reads clockwise.

For the \(p-1\) pairs of advances, let \(M\) count all HH edges
along these arms between the selected sites. Then
\[
                             u-M+2c\le4.                            \tag{3}
\]
Indeed the prefix before the first selected X contains no H.
The suffix after the last selected Y in linear order contains
only X sites among its H's, so at most one HH edge is lost at
that end. Between the last X before the cut and the first Y
after the cut, the H colors in order are \(X\,Y^*\,X^*\,Y\).
There are at most three changes, and hence at most three HH
edges. If \(c=1\) there is just one edge here, so including
\(2c\) still costs at most three.

## The two drawings

Use a height-two rise with the lower loop on each arm for every
advance. Both outer rays are clear initially. For a left gap
of length \(2+2b\), go from the origin through
\[
                  (-b,0),\quad(-b,1),\quad(0,1),\quad(0,2).
\]
Omit zero steps and reflect in the line \(x=1/2\) for the right
arm. The old level uses only the available rays. The two paths
remain on opposite sides of the separating line, and both new
rays are free. This proves injectivity with the two U paths and
permits arbitrary gap sizes.

In one gap on one arm there is no interior H of the arm's own
parity. Thus every HH edge in that gap must be incident to one
of its two endpoints. For a gap of length at least four, the site
at height one on the arm's own column is the penultimate residue
of the advance. If it is H it touches the starting H, earning
one noncovalent contact. In the opposite reading the first
interior residue is used instead. Across the two drawings
this accounts for every HH edge in a long gap by a distinct
scoring edge in its respective drawing.

A two-step gap has either zero HH edges or two. Call it T in
the latter case, when its three residues are HHH. Opposing T's
give one additional contact **in each drawing** between their
middle sites. These are separated by at least three steps on
each circular arc. Thus for a pair of gaps containing zero, one
or two T's, the total bonus across the two readings is at least
the number of HH edges in those gaps minus respectively zero,
two or two. All these contacts are separate from the rungs.

Let \(N\) count pairs of advances with no T on either side.
The sum of the two scores is at least
\[
            2(p-c)+M-2(p-1-N)
                =M+2-2c+2N\ \ge\ u-2+2N.
\]
Use the better score. Removing the padding preserves the counted
contacts. This proves (1) and the stronger estimate with \(2N\).
All lists, moves and the two physical contact counts take linear
time on the usual word RAM. Direct addressing by row is also
possible here since heights increase by two and the paths in
each row are intervals of total linear size.

## Paying for one cap

Use the \(a\) majority arcs of [the previous averaging proof](EXCESS.md#applying-the-estimate).
Each runs from a majority site through \(q\) consecutive majority
sites inclusive. For such an arc count \(I\) minority sites inside
it, and let \(b\in\{0,1,2\}\) count the possible unit edges
immediately before its start and after its end at which the
outside neighbor is a minority H. Then
\[
                   \sum I=(q-1)m,\qquad \sum b=u.
\]
A minority site belongs to one majority gap and each such
gap lies in \(q-1\) arcs. An HH edge is counted at one boundary
depending on its orientation.

If \(s=0\), discard both possible bad ends as needed. If \(s=1\),
it is enough to discard just one site when \(b=2\) and none
otherwise. Thus the required number of discards is at most
\(b/(1+s)\). Under the strict inequality of (2) some arc has
\[
                      I+b/(1+s)<m-q+1.
\]
There are at least \(q\) remaining minority sites in the
complement. Use a consecutive list of \(q\) of them in reverse.
Discarding a bad end precludes a unit cap there. Passing over
other sites can only increase the distance to the cap.

Both arms use \(q-1\) consecutive same-parity gaps, with one arm
reversed. The [excess lemma](EXCESS.md#an-estimate-on-arbitrary-opposing-lists)
gives at least \(\lfloor3q/2\rfloor\) contacts before deducting
any unit caps. The [sublist optimizer](SUBLIST.md#drawings-optimized)
allows the entire link and slide construction with these caps.
Each unit cap is one covalent rung and costs one. Thus the score
is at least \(\lfloor3q/2\rfloor-s=G\).

## Four extra sites

It remains to show that for \(a\ge m+4\) failure of the strict
inequality in (2) brings (1) into play. Assume \(m\ge17\)
by the small-count theorem. Because \(U\le2m+2\),
\(q-1\le(m+1)/2\). On failure we have
\[
                  u\ge (1+s)\big[am-(q-1)(a+m)\big].
\]
If \(q-1\le m/2\), the right side is at least
\(m(a-m)/2\ge2m\), giving \(V\ge m-1\ge G\).

Otherwise \(m\) is odd and \(q-1=(m+1)/2\). Directly from
\(G\le\lceil3(2m+2)/8\rceil\) this requires \(m=4k+1\),
\(G=3k+2\), \(q=2k+2\), and \(s=1\). The right side is then
at least its value at \(a=m+4\), namely \(2m-4\).
Therefore \(V\ge m-3=4k-2\ge3k+2\), since \(k\ge4\).
This proves Theorem 2.

## Checks

[check_adjacent.py](check_adjacent.py) checks each score directly
from coordinates and enumerates HH edges independently of the
gap calculation. It tests all words through length 14 with H's of
both parities and additional random inputs through length 250.
The audit counted 197,835 contacts across 32,690 pairs of walks.
The scores differed in 7,774 pairs. For 951 pairs with \(u\ge4\)
the larger score attained equality in (1).

It also tested the arithmetic at each \(17\le m\le 10,000\) and
all three endpoint counts. A separate check of 421 words admitted
by the improved inequality but outside the previous strict test
verified the [sublist](sublist.py) walks. In 24 examples every
eligible choice of \(q\) opposing sites in that arc construction
required at least one unit cap. The counting proofs apply at
arbitrary lengths.

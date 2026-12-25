# Averaging seven arm estimates over arbitrary numbers of runs

A run is a maximal interval of one index parity in the **circular
list of H's**. Its size counts H's. Write \(m\) for the smaller
number of H's of either parity and \(r\) for the number of runs
per color when both colors occur. We work on the ordinary square
lattice with two free ends.

**Theorem.** Assume there is no adjacent HH and the run sizes are
in \([L,U]\), where \(L\ge2\) and
\[
                            4(U-1)\le17(L-1).
\]
Then [solve.best](solve.py) achieves the three-eighths guarantee
without additive loss, for any number of runs. There is no restriction
on the sequence of short and long gaps, including whether HPH
occurrences overlap. Examples are sizes 4 through 13, 5 through 18,
and 21 through 86.

**Allowing HH.** With arbitrary backbone HH edges, any of the
following conditions also suffices, where \(L\ge3\) and \(U\)
bound the original run sizes below and above.

| Upper bound on \((U-1)/(L-2)\) | Lower bound on \(m/r\) |
|---:|---:|
| 4 | 48 |
| 15/4 | 25 |
| 7/2 | 16 |
| 3 | 10 |

For example sizes 10 through 25 work with arbitrary spacings,
including HH. More generally the proof gives a bound on **every**
word in terms of the observed run lengths and gap counts. In
particular it also tolerates exceptional runs.

## The seven estimates

Select H's with no two consecutive in the original word. Close the
word by adding two P's for even length and three for odd. On each
run of the selected list use the profile \((x,a)\), where \(x\)
is its number of internal gaps (size minus one) and \(a\) the number
of these gaps of at least four physical steps. The other \(x-a\)
gaps are short, of length two. These counts are unchanged on reversal.

On two opposite runs with profiles \((x,a),(y,b)\), start with a
horizontal pair and both rays clear. We can choose the sites for this
pair and all subsequent steps. With \(q=\min(x,y)\) the score is at
least \(1+F\), where \(F=F(x,a;y,b)\) is the maximum of
\[
\begin{aligned}
 &\min(x+a/2,y+b/2),\\
 &\tfrac23\min(2x+a-b,2y+b-a),\\
 &2q-a-b,\\
 &q-a+\min(q/2,y-b),\qquad q-b+\min(q/2,x-a),\\
 &\min(x+a,y-b),\qquad \min(y+b,x-a).
\end{aligned}                                                     \tag{1}
\]
The initial pair contributes the one. The first two estimates are
the [weight](WEIGHTED.md) and [time](SYNC.md) lemmas. For the third
take the first \(q+1\) sites on each side. At any transition with
two short gaps use a slide toward the right. Use a link otherwise.
The right ray stays clear, so all these slides work. At most \(a+b\)
transitions lack a slide.

**Retaining short edges.** Still take the first \(q+1\) on the
left. On the right keep the endpoints of
\(\min(\lceil q/2\rceil,y-b)\) short gaps. They occupy at most
\(q+1\) sites. Fill with arbitrary sites to that count. Each kept
edge is still short in the new list. There are at most \(a\)
opposing long gaps, giving the fourth estimate by the same slides.
Exchange the sides for the fifth.

**Choosing partners.** Start with the first sites on both arms.
Maintain a clear right ray. For a short left gap take one next right
site and use a link for one contact. For a long left gap seek the
first short right gap whose endpoints are **both strictly after**
the current site. Go to these two sites with the
[height-three double](CAPACITY.md#drawing-a-list) for two contacts.
The distance to the first of them can be any positive even number
since the right ray is clear. The double ends with the same ray
clear since its second advance is short.

Each link consumes at most one short right gap. Each double consumes
at most two, since the only earlier short gap it can pass starts at
the current site. If no suitable double exists, there is at most
one short gap remaining. Take a final link if a site is available
and stop. Thus either all planned left steps succeed for \(x+a\)
contacts, or the score covers all \(y-b\) short right gaps. The
symmetric construction completes (1). All moves advance through
the skipped residues along actual unit steps.

## Reflection giving a bound on every word

For the implemented selection delete from planning every H immediately
preceded by an H. This gives all H's when there is no HH. Use the
remaining runs in alternating order. In this section let \(r\) count
runs per color **after** selection. If either color is absent, the
trivial bound zero applies. Otherwise write the profiles as
\(P_1,\ldots,P_r\) and \(Q_1,\ldots,Q_r\). The algorithm guarantees
\[
                V\ \ge\ r+\frac1r\sum_{i,j}F(P_i;Q_j).           \tag{2}
\]
Indeed cut just before run \(s\), for \(0\le s<r\), numbering the
\(2r\) runs from zero. Pair runs \(s+k,s-1-k\) for \(0\le k<r\),
with indices modulo \(2r\), reading forward and backward respectively.
Each unordered pair of opposite runs occurs exactly once. Their index
sum \(2s-1\) modulo \(2r\) determines the cut and the two halves then
determine the pairing. Use (1) independently on the two lists of
each block. The parity changes on both arms between blocks. All
joining advances are odd and at least three, even if a block ends
early. The height-three switch restores both rays. Both caps are
also noncovalent. The construction of [SYNC.md](SYNC.md) therefore
gives an injective unit-step walk after removing the padding.
Averaging over cuts proves (2).

[run_groups.py](run_groups.py) chooses the cut by this lower bound.
Within a block it tries five pairs of lists, the originals, the two
retained-edge selections and the two partner selections. On each it
uses [weighted.optimize](weighted.py), which includes the indicated
moves. Its best score can only be higher. The \(r\) cuts take
\(O(r^2)\) operations using precomputed profiles. On the winning
cut the arm optimizations and site selection take \(O(h^2)\)
operations in total for \(h\) original H's, since the blocks are
disjoint. Including the drawing, \(O(n+h^2)\) time and space suffice.

## A product inequality

View (1) now as a function on real profiles with \(0\le a\le x\).
Take independent profiles of the two colors from any two finite
distributions. Suppose \(x,y\) lie in a common positive interval
\([D,KD]\). For the following pairs of constants,
\[
           \mathbb E F(x,a;y,b)\ge c\min(\mathbb E x,\mathbb E y).
                                                                  \tag{3}
\]

| \(K\) | \(c\) | Proof boxes | Replay boxes |
|---:|---:|---:|---:|
| 17/4 | 750/1000 | 48,853,189 | 43,938,409 |
| 4 | 765/1000 | 29,282,949 | 37,347,205 |
| 15/4 | 780/1000 | 24,766,461 | 21,201,565 |
| 7/2 | 800/1000 | 39,194,491 | 18,115,415 |
| 3 | 840/1000 | 47,591,113 | 23,029,483 |

**Reduction to four profiles.** Fix the two means. For a fixed
second distribution the expectation is linear in the probabilities
on the first. With three or more positive probabilities, there is
a nonzero direction preserving their sum and mean length. Take its
sign so the expectation does not increase. Move until a probability
vanishes, then repeat. Reduce the second distribution in the same
way with the first held fixed. This reduces the problem to at most
two profiles of each color. A one-point support can be repeated.

Order the lengths within the two supports and swap colors if needed
so the first length is smallest. If the ranges of the two supports
are disjoint, \(F\ge\min(x,y)\) already proves (3) because the
same side is shorter in every comparison. Otherwise normalize the
smallest length to 4000, possible by homogeneity. The four lengths
are now \(x_0,x_1,y_0,y_1\) with \(x_0=4000\), \(x_0\le y_0\)
and \(y_0\le\min(x_1,y_1)\). All are at most \(4000K\).

**Checking a real box.** In [check_run_groups.cpp](check_run_groups.cpp)
take intervals for those four lengths and their four long counts.
Tighten using the ordering and the bounds on long counts.
Independently lower bound each of the four values of \(6000 F\)
by an integer \(f_{ij}\). In (1) use lower endpoints for positive
terms and upper endpoints for subtracted terms. Lower bounds on
short counts can be increased to zero. Use upper endpoints \(x,X\)
for the two lengths on one side and \(y,Y\) on the other.
They obey \(x\le X,\ y\le Y\).

Let \(p,q'\) be the probabilities of the larger lengths. It suffices
to show the bilinear interpolation of \(f_{ij}\) is at least
\[
                 6000 c\min(x+(X-x)p,\ y+(Y-y)q').                \tag{4}
\]
The square of probabilities splits at the line of equal upper
means. The difference on either side is bilinear, so its minimum
is attained on the boundary. For example along a horizontal line
it is affine on each part. Along each outside edge the endpoints
and any intersection with the dividing line suffice. Thus test
the four corners and the common-mean segment. If either width
vanishes the segment is parallel to an axis. The checker tests its
two endpoints explicitly when it crosses the interior.

For positive widths \(u=X-x,\ v=Y-y\) write
\[
 B(m,n)=(X-m)((Y-n)f_{00}+(n-y)f_{01})
        +(m-x)((Y-n)f_{10}+(n-y)f_{11})-6000 c\,muv.
\]
The common mean lies between \(l=\max(x,y)\) and \(h=\min(X,Y)\).
When \(l\le h\), the required inequality on the segment is
\(B(m,m)\ge0\). For \(m=(1-t)l+th\) this is
\(a(1-t)^2+d(1-t)t+et^2\) with \(a=B(l,l),\ e=B(h,h)\)
and \(d=B(l,h)+B(h,l)\). It suffices to check \(a,e\ge0\)
and either \(d\ge0\) or \(4ae\ge d^2\), by completing the square.

Split any unresolved box at an integer midpoint, including it in
both children to cover all real values. Choose the largest interval
wider than one, weighting length widths by four. An unresolved
unit box is a failure. No such box occurred.

**Independent check.** [replay_run_groups.cpp](replay_run_groups.cpp)
normalizes to 4096 and changes the subdivision order. It fixes a
common lower bound \(t\) on both upper means, varying from zero
to \(\min(X,Y)\). Each probability of a high endpoint varies
independently between one and its smallest admissible value, for
example \(\max(0,(t-x)/(X-x))\) if \(X>x\) and zero otherwise.
The four corners of this rectangle suffice for a fixed \(t\).
Between the breakpoints \(x,y\) each resulting expression minus
\(6000ct\) is quadratic in \(t\). The replay computes its coefficients
by interpolation and tests both ends and any interior minimum.
This proves (4) by taking \(t\) equal to the smaller of the two
means. All calculations use integer arithmetic with widened products
for the quadratic tests. Both programs were run with undefined
behavior checks as in [STATUS.md](STATUS.md#reproduction).

## Deducing the stated guarantees

Take the uniform distributions on the two lists of runs. If \(m'\)
is the smaller selected count then (2) and (3) give
\[
                          V\ge r+c(m'-r).                        \tag{5}
\]
For no HH, \(m'=m\) and \(c=3/4\) suffices for \(r\ge3\), since
\(\mathrm{OPT}\le2m+2\). Use the [two-pair theorem](TWO_PAIRS.md)
at smaller \(r\).

In the table allowing HH, each original run loses at most one site
from the selection. An H immediately following an H must be the first
site of its parity run. No run disappears. Thus the gap lengths
are in \([L-2,U-1]\), \(m'\ge m-r\), and (5) gives
\[
                        V\ge cm-(2c-1)r .
\]
For \(r\ge4\) the four listed thresholds give
\((c-3/4)m-(2c-1)r\ge3/4\). Indeed the factors per run at
the four thresholds are respectively 0.19, 0.19, 0.20 and 0.22.
At most three runs of each color are covered by
[THREE_RUNS.md](THREE_RUNS.md). The existing early solver return
for the exact three-arm family already attains the target.

**Exceptional runs.** In (2) one can also clip all gap counts to
any \([D,KD]\) from (3). Replace \(x\) by
\(x'=\min(KD,\max(D,x))\) and \(a\) by \(\min(a,x')\) on each run.
Let \(T\) be the smaller of the two sums of clipped gap counts,
and \(J=\sum(D-x)_+\) over both original lists. Then
\[
                             V\ge r+cT-2J .
\]
Raising a length by one at fixed long count raises each expression
of (1) by at most two. For upper clipping at fixed long count, all
expressions are nondecreasing in the lengths. If a long count is
also clipped, say \(a'=x'=KD\), every clipped expression in (1)
is at most \(y'+b'/2\) by \(y'\le x'\). The original weighted
term after lower clipping is at least that much, since the first
arm has length and long count both at least \(KD\). This proves
the comparison including when both long counts are clipped. Sum
the errors over the product and use (3).

## Physical audit

[check_run_groups.py](check_run_groups.py) checked all pairs of lists
through six gaps per arm with short and long representatives, and
additional random spacings, for 16,379 block drawings. It evaluated
the seven expressions independently and counted actual cross edges.
The clipping comparison also passed 44,100 tests.
The full-word checks covered 1,385 inputs and 1,664 drawings, including
words at the ratio thresholds. All exact comparisons through word
length 15 passed with the new solver.

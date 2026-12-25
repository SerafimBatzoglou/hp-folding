# Multiple rungs at a reflected change of parity

**Theorem.** Consider a linear HP word without consecutive H's
on the ordinary four-neighbor square lattice. The ends are free.
Write \(a\ge m>0\) for the H counts on the two index parities.
In the cyclic list of H's write \(r\) for the number of runs
**of each parity**, and \(z\) for the total number of singleton
runs **of both parities together**. The polynomial algorithm in
[solve.py](solve.py) gives at least three eighths of optimum if
\[
              r\ \ge\ \mu m+\frac98+\frac z4,\qquad
              \mu=\frac{\sqrt{30}-4}{7}=0.21103222\ldots .          \tag{1}
\]
There is no upper limit on run sizes or P spacings. At \(m=1000\)
without singletons the sufficient count is 213 runs per parity.
The [S76 threshold](REFLECTED_SITES.md) gives 232 and remains
available for any number of singletons. For \(m=0\) no contact
is possible. The general approximation problem is still open.

## A quantitative bound, including selections from words with HH

Select any H sites, no two consecutive in the original chain.
For the estimate count the selected sites only, keeping the
original index parities X and Y and the actual backbone distances.
Use \(a,m,r,z\) as above with both colors present and \(h=a+m\).
Let \(A,B\) count the internal gaps of length two within runs
of the two colors respectively, X having count \(a\). Put
\[
                        N=AB+(a-r-A)(m-r-B).
\]
Take all \(r^2\) pairs of a forward XY boundary and a forward YX
boundary in the cyclic list. Define the **width** of a pair as the
minimum of its four incident run lengths, with this convention.
If the two boundaries touch the same run, use the ceiling of half
its length for that run. This can happen on both colors when
\(r=1\). Let \(W_k\) count pairs of width at least \(k\), so
\(W_1=r^2\).

For each boundary pair of width exactly \(k\), count one possible
charge for X if the following two conditions hold.

* One incident X run has length exactly \(k\), the other strictly
  greater than \(k\).
* Counting into the longer X run from its boundary in this pair,
  the gap between its \(k\)-th and \((k+1)\)-st sites is short,
  of actual length two.

Use the same test independently for Y. Denote the totals by
\(T_X,T_Y\). Each boundary pair incurs at most one per color.
There is a nested-rung drawing of the original word of score
\(V\) with
\[
 \boxed{2hV\ge 2am+2h(r-1)+N+2\sum_{k\ge1}W_k-T_X-T_Y.}            \tag{2}
\]
The [extended search](chain.py) covers this bound simultaneously
for every such selection. For the approximation test use the
degree bound of the original word. The early exact return of
the full solver suffices separately on its stated family.

### Drawing a reflection

Use the columns of [S76](REFLECTED_SITES.md#one-reflection).
For each \(s=0,\ldots,h-1\) reflect rank \(i\) to \(s-i\bmod h\).
Read the columns from one end of the reflection to the other,
the first row forward and the second backward. A fixed site
appears twice in one column at an end. Pair each opposite
column as a base rung. Split the remaining stretches of equal
columns into constant pieces, each consisting of XX or of YY.
A change is the boundary between consecutive pieces in a stretch.

At each change with piece sizes \(b,c\), put \(k=\min(b,c)\).
Take the last \(k\) first-row sites in the earlier piece
against the first \(k\) second-row sites of the later one,
in order. Alternatively exchange first and second rows **at all
changes of that stretch**. Consecutive changes use opposite
rows in their shared piece, even when both take it in full.
A fixed site at an end belongs to at most one participating
piece on one chosen row. These lists are strictly ordered on
both arms, use distinct sites, and concatenate with the base
rungs to give nested pairs.

For clarity, pad to even length with two or three P's and use
the [two drawings of S76](REFLECTED_SITES.md#geometry-for-two-drawings).
Each rung contributes two to their combined score. A change
of rung orientation contributes two more. Equal orientations
with both advances long and one skipping an opposite selected
site also give two, by the near and far hook paths. Two short
or two long advances can always give one. Any even advances can
take an ordinary link for zero. The U caps and deletion of
padding preserve injectivity and all claimed nonconsecutive
contacts. These moves allow arbitrary original backbone gaps
meeting the selection constraint.

Suppose a stretch contains \(t\ge1\) changes with widths
\(k_1,\ldots,k_t\). The inserted groups of rungs give at least
\(2\sum k_i+2(t-1)\), counting the switches between groups and
ignoring any bonus within a group. At a join to a base rung,
one choice of rows switches. With the other choice the arm
advancing to the later piece skips an opposite selected site.
For example with orientation XY into XX followed by YY, the
second row goes from Y to Y over X. Thus the only obstacle to
the two bonus units is a short advance on the other arm. The
same reasoning applies at exit, reading backward.

Choose the better order in each stretch. At most two units can
be missing, and only if the stretch has base rungs on both sides
and opposite choices are blocked at its two joins. Call this a
failure. At a single join take the switch.

If a stretch has no change, use the S76 base rule. For a nonempty
constant stretch keep both bonus units, by a switch or a hook.
For consecutive base columns of the same orientation deduct two,
restoring one for equal short or long types. Let \(b\) be the
base count, \(l\) the number of such same-orientation consecutive
columns, \(n\) the number of those with equal types, \(e\) the
failures. The resulting combined score is at least
\[
                    4b-2-2l+n+\sum_{\rm changes}(2k+2)-2e.          \tag{3}
\]
Indeed the initial allowance gives two per base rung and two
per gap between them. Inserting a stretch increases it by
\(2\sum k_i+2t\) before failures. This works at either end.
With no base rung the initial \(-2\) gives precisely the
internal group bound.

### Summing the widths and charging failures

The [S76 edge count](REFLECTED_SITES.md#count-across-all-axes)
gives \(\sum b=am,\ \sum l=(a-r)(m-r),\ \sum n=N\).
It also gives exactly one change per boundary pair. In fact
the directed edges from ranks \(i,j\) to their successors
are exchanged on reflection \(s=i+j+1\bmod h\).

On one side of this change the same-color columns continue
until the shorter of the two incident runs ends. If the two
runs are distinct their sites do not meet before then. If they
coincide, the rows read inward from opposite ends of that one
run until the reflection ends. A run of length \(2q\) supplies
\(q\) columns, and length \(2q+1\) supplies \(q+1\) including
the fixed site. Thus the actual \(k\) in (3) is exactly the
stated width. Their sum is \(\sum W_k\).

At a failed incoming join the arm with a short gap must use
the site immediately after the base column. The earlier piece
of the first change must therefore have exactly \(k\) columns.
Call its color X. On the short arm the preceding base site is
also X, so this run has length greater than \(k\), with the
\(k\)-th gap from the change short. On the other arm the
preceding site is Y and the site across the change is Y, so
its X run has length \(k\). Neither end of this piece is a
fixed site. This gives precisely a counted X charge. Repeat
backward at the outgoing join. These charges cannot repeat
because a boundary pair fixes a unique change and its color
fixes the side of that change. When a failed stretch has just
one change its two charges use different colors. Hence
\(2\sum e\le T_X+T_Y\). Summing (3) proves (2).

For \(k=1\) the charges are bounded by the singleton products
of S76. At \(k\ge2\) the extra \(2(k-1)\) units already cover
both possible charges. Thus (2) weakly improves S76 equation
(2) for every selection.

## Removing the length and spacing details

Assume \(3r\le m\). The argument of
[S76](REFLECTED_SITES.md#removing-the-detailed-counts) gives
\[
                   N\ge2r\min(A,B,(m-r)/2).
\]
Each short gap can be counted from either end, and each of
these choices can face at most \(r\) runs of the required size.
Therefore \(T_X\le2rA,\ T_Y\le2rB\). Each is also at most
\(r^2\), so \(N\) pays at least one entire color. Call the
remaining color X for the next paragraph, irrespective of size.

Let \(x\) count its singleton runs and \(d\) its runs of size
two. For width one at most \(2x(r-x)\) charges remain, and
for width two at most \(2d(r-x-d)\). Indeed the end in the
longer run determines one directed boundary and the shorter
run supplies just one boundary of the opposite direction.
The sum is at most
\[
              2x(r-x)+(r-x)^2/2\le r^2/2+rz .
\]
For width at least three at most one charge remains per change,
paid by the terms \(2\sum_{k\ge3}W_k\).
For \(z\le r\), in each boundary direction at least \(r-z\)
boundaries have both incident sizes at least two. Among their
pairs only those sharing a run of size two can fail to have
width at least two. There are at most \(2r\) shared runs. Thus
\(W_2\ge(r-z)^2-2r\). Substituting gives
\[
           2hV\ge2am+2h(r-1)+\tfrac72r^2-5rz+2z^2-4r.             \tag{4}
\]

## Both free ends and exact rounding

Use the whole H list without HH. For \(m\le16\) use
[S16](UNIVERSAL.md). If S76 already applies there is nothing
left to prove. Otherwise with \(\lambda=(\sqrt{22}-4)/3\),
\[
             r<\lambda m+11/10<m/3,\qquad
             r<4r_0/3,\quad r_0=\mu m+9/8 .
\]
By (1), \(r\ge r_0+z/4\). These bounds imply \(z<r\) and
\(z<r_0+z/4\), so (4) applies.

At \(a=m\) the bound after dividing by \(2h\) is
\[
       m/2+r-1+(7r^2-10rz+4z^2-8r)/(8m).
\]
This increases in \(r\) for \(r\ge z\). At \(r=r_0+z/4\) its
excess over the same expression at \(r=r_0,z=0\) is
\[
          \frac z4\left(1-\frac{13r_0}{4m}-\frac1m
                            +\frac{31z}{32m}\right)\ge0 ,
\]
using \(m\ge17,\ \mu<0.212\). Since
\(1/2+\mu+7\mu^2/8=3/4\), the bound at \(r_0,0\) exceeds
\(3m/4\) by
\[
       \frac18+\frac{31}{32}\mu-\frac9{512m}>0.32 .
\]
At fixed \(r,z\), increasing \(a\) from \(m\) to \(m+1\)
raises the bound in (4) after division by \(2h\) by at least
\[
           \frac{m^2-7r^2/4}{2m(2m+1)}
                \ge\frac{29m}{72(2m+1)}>0.19,
\]
and it continues to increase thereafter.

The degree upper bound is \(2m+1\) at balance and \(2m+2\)
otherwise. For \(G\) the ceiling of three eighths of this
bound, the four residues of \(m\) give \(G-1\le3m/4+1/4\)
at balance and \(G-1\le3m/4+1/2\) otherwise. We have strict
inequalities above both cutoffs, proving (1) by integrality.

## A second threshold allowing consecutive H's

Let \(m_0\) be the original smaller parity count. The selected
counts and run statistics are \(a,m,r,z\) as in (2).

**Theorem.** On arbitrary words the same algorithm attains
three eighths of the original optimum if some nonconsecutive
selection satisfies
\[
             4r+2m-z\ge(2+4\mu)m_0+6 .                              \tag{5}
\]
Use [S16](UNIVERSAL.md) for \(m_0\le16\). If
[S76 equation (7)](REFLECTED_SITES.md#a-second-theorem-allowing-hh)
already applies, we are done. Otherwise
\[
  \mu m_0+3/2+(m_0-m)/2+z/4\le r
       <\lambda m_0+3/2+(m_0-m)/2 .
\]
Consequently \(z<4(\lambda-\mu)m_0<0.08m_0<0.4r\).
Each parity has at least \(2r-z\) selected sites.

We use two versions of the count leading to (4). For
\(3r\le m\) pay one entire color from \(N\) as before and use
\(P=7r^2/2-5rz+2z^2\). For \(3r>m\) simply ignore \(N\).
Now charges of widths one and two total at most
\(r^2+rz\) by adding the two separate bounds with their own
singleton counts. Charges at greater widths total at most
\(2W_3\), still covered. This gives \(P=3r^2-5rz+2z^2\).
In both cases subtract only \(2r-z\) shared size-two runs
in bounding \(W_2\). We obtain
\[
 V\ge \frac{am+P/2}{a+m}+r-1-\frac{2r-z}{a+m}
    \ge m/2+r-3/2+\frac{P}{4m}.
\]
Indeed the last deduction is at most one half. The first
fraction increases with \(a\), since
\(0<P/2\le7r^2/4<m^2\) by \(m\ge2r-z>1.6r\).

By (5) it remains to show
\[
            z/4+P/(4m)>(1/4-\mu)m_0+1/2 .                          \tag{6}
\]
For \(3r\le m\), replace the denominator by \(4m_0\) and
reduce \(r\) to \(s+z/4\), with \(s=\mu m_0+3/2\). Both
operations weaken the left side. Compared with its value at
\(s,0\) the resulting expression gains
\[
  (z/4)\left(1-13s/(4m_0)+31z/(32m_0)\right)\ge0,
\]
since \(s/m_0<0.301\). Its value at \(s,0\) exceeds
\((7/8)\mu^2m_0=(1/4-\mu)m_0\) by at least
\(21\mu/8>1/2\).

For \(3r>m\), combine this inequality with (5) to get
\(5r/2>(1/2+\mu)m_0+3/2\), hence \(r>0.284m_0+0.9\).
Using \(4m<12r\), the left side of (6) is greater than
\[
          r/4-z/6+z^2/(6r)>0.057m_0+0.225 .
\]
This exceeds \(0.039m_0+1/2\) at \(m_0\ge17\), proving (6).
It follows that \(V>3m_0/4+1/2\), enough by the same integer
rounding even with two minority H endpoints.

### Finding a selection

The [selector](long_changes.py) maximizes the left side of (5)
in quadratic time. Scan the original H sites. Keep the signed
imbalance, first and last selected parities, whether the first
two and the last two selected colors differ, and whether the
preceding H was taken. Use null markers until the corresponding
data exist. Skip each H or select it unless the preceding H
was selected one index earlier. Retain a traceback of the best
value per state.

Give one per selected site, two per parity change, minus one
when two consecutive changes occur. On closing the circle,
add two for a final change and then deduct one for each
neighboring change incident to it. For two selected sites both
neighbors can be the same edge and count separately. Empty or
one-color lists have no changes. Subtract the absolute imbalance.
The size term now gives \(2m\), the changes give \(4r\), and
the deductions count singleton runs exactly for two colors.
Set the objective to zero for one color. There are only linearly
many states per position. The test uses the equivalent comparison
\(7(4r+2m-z-6)+2m_0>\lfloor\sqrt{480m_0^2}\rfloor\)
for \(m_0>0\).

## Implementation and adversarial checks

[long_changes.py](long_changes.py) computes (2) in linear time.
For \(W_k\) multiply the two counts of boundaries with each
incident run of size at least \(k\). Obtain these by suffix sums
of the histograms of the smaller incident size. For each shared
run subtract its boundary pair at the depths that exceed the
half-run limit but are within all three sizes. Handle \(r=1\)
directly so as to truncate both sides only once.

For charges keep a histogram by color, boundary direction and
exact length \(k\) of runs whose neighbor has at least \(k\)
sites. At each end of a longer run visit its short gaps of
depth \(k\) with at least \(k\) sites in the neighboring run.
Add the opposite-direction count from the histogram. Exclude
the one candidate across this very neighbor if that neighbor
is shared and has length below \(2k-1\). The longer and
shorter runs themselves cannot be shared. Total depth visited
is bounded by a constant times the sum of run sizes.

The explicit construction over all axes is quadratic. Both
drawings are already included in [chain.plan](chain.py) in
extended mode. No changes to the drawing rules are needed.

Run [audit_long_changes.py](audit_long_changes.py). It builds
the four incident runs independently at every boundary pair,
removes each change and each actual charge once, and verifies
the cyclic order and payment on every axis. It tests all
sequences of gaps 2, 3, 4 through ten selected sites and 500
longer examples, half permitting additional unselected H's.
On 29,001 selections and 286,999 axes the counts were 108,337
changes, 20,620 extra rungs, 537 failures and 262 charges of
depth greater than one. There were 2,738 increases in the
integer bound over S76, 22,936 walks recounted by coordinates,
1,126 optimizer comparisons and 1,775,646 rounding checks.

[audit_long_selection.py](audit_long_selection.py) compares the
selector with all 293,866 independent subsets of H's on words
through length twelve. It then tests 360 longer words. Of the
29 longer words passing (5), 22 have HH and 10 of those 22
miss the S76 selection threshold. All 29 original walks were
drawn and recounted. Another 1,403,555 integer comparisons
checked the estimate outside the older selection threshold
through original minority count 400. External review and
formal verification are pending.

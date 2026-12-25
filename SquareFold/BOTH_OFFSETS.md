# Shifting the matches in both directions

**Square HP theorem.** Take any finite linear HP word with two
free ends. Count nonconsecutive adjacent H pairs on the ordinary
four-neighbor square lattice. Write \(m_0\) for the smaller H
count by index parity. Select any H sites with no two consecutive
along the original chain. Label them by index parity X and Y and
read this list circularly. Let \(a\ge m\) be the selected counts,
\(r\) the number of runs of **each** color, and \(z\) the total
number of singleton runs of both colors. We assume both colors
occur. When \(m_0=0\) the optimum is zero.

The polynomial [solver](solve.py) achieves at least
\(3\,\mathrm{OPT}/8\) if
\[
           (2r-z)+m\ \ge\ (1+2\lambda_2)m_0+2,\qquad
           \lambda_2=\frac{1}{2+\sqrt{145/14}}
                        =0.19163507\ldots .                         \tag{1}
\]
Here \(2r-z\) is simply the total number of runs with at least
two sites. A quadratic algorithm finds the best selection for
this test. All original residues remain in the walk.

For every integer \(L\ge3\), if **each** selected run has
length at least \(L\), another sufficient condition is
\[
                        2r+m\ge(1+2\lambda_L)m_0+2.                 \tag{2}
\]
The constants are computed below. In particular, with no HH
and all runs of size at least \(L\ge2\), it suffices that
\(r\ge\lambda_L m_0+1\). No upper bound on run sizes is needed.

| Minimum size \(L\) | Leading coefficient \(\lambda_L\) | Sufficient \(r\) at \(m_0=1000\) |
|---:|---:|---:|
| 2 | 0.1916351 | 193 |
| 3 | 0.1607176 | 162 |
| 4 | 0.1348171 | 136 |
| 5 | 0.1154067 | 117 |
| 6 | 0.1007152 | 102 |
| 10 | 0.0662612 | 68 |

The decimals are rounded for display. The implementation uses
integer comparisons. At \(L=2\) the [previous test](LONG_CHANGES.md)
required 213 runs in the example. The earlier tests are still
useful with many singleton runs. The unrestricted theorem is open.

## Construction and a bound for every selection

The new step is to align the color changes of two rows even
when they are separated by a stretch of existing rungs. This
can work on both sides of an equal-color piece. We will count
the losses when the two requests compete for its sites.

Let \(h=a+m\) and write the run sizes in cyclic order as
\(x_0,y_0,\ldots,x_{r-1},y_{r-1}\). An internal gap is short for
actual backbone length two and long otherwise. Let \(A,B\)
count short gaps in runs of X and Y respectively, naming the
color of size \(a\) first. Define
\[
 \begin{aligned}
 N&=AB+(a-r-A)(m-r-B),\\
 G_L&=\sum_{i,j}\min(x_i,y_{j-1},L)\min(y_i,x_j,L).
 \end{aligned}
\]
The index \(j-1\) is cyclic. For lengths \(b\le d\), put
\(\delta=d-b,\ f(s)=\min(b,(L-s)_+)\), where \(u_+=\max(0,u)\).
Use the symmetric function
\[
     D_L(b,d)=\sum_{s=0}^{\delta-1}
           \left(f(s)+f(\delta-s)-b+1\right)_+.                     \tag{3}
\]
In particular equal lengths give zero. Sum over **ordered**
pairs of same-color runs, including a run with itself, to get
\(D_X=\sum_{i,j}D_L(x_i,x_j)\) and similarly \(D_Y\). Set
\[
   N_L=\left(N-\sum_{i,j}(u_{ij}-1)(u_{ij}-2)\right)_+,
                  \qquad u_{ij}=\min(x_i,y_j,L).
\]
In particular \(N_1=N_2=N\).

**Drawing bound.** For any positive integer \(L\), with no
minimum run size assumption, the extended nested search gives
a score \(V\) satisfying
\[
     2hV\ge 2am+2h(r-1)+2G_L-D_X-D_Y+N_L .                    \tag{4}
\]
For \(L=2\) we can use the refinements below. Compare with
the degree upper bound on the original word. As in S78 the
solver's early exact return suffices independently on its family.

### Groups of rungs

Use the [two copies of S33](JUNCTIONS.md). The first row reads
the \(h\) selected H's forward, the second reads them backward.
Align the rows on a circle of columns at every relative shift.
An opposite column is XY or YX. The equal columns are XX and YY.
Split the columns into maximal constant pieces of these four
types. The entire circle cannot be one constant type.

Each opposite piece is a group with one base rung per column.
Each direct change between equal pieces of different colors
is a further group with zero base rungs. Expand as follows.

* A group of \(s>0\) opposite columns can expand only if the
  immediately flanking pieces are equal columns of different
  colors, say \(p\) columns XX before and \(q\) columns YY
  after, or with colors exchanged. Request
  \(k=\min(p,q,(L-s)_+)\) extra rungs. For XX, XY, YY take
  the last \(k\) top X's of XX followed by the \(s\) top X's
  of XY, against the \(s\) bottom Y's of XY followed by the
  first \(k\) bottom Y's of YY. Match in order. For XX, YX,
  YY exchange rows. The analogous rule applies with colors
  exchanged. This keeps all the sites in the base columns.
* For \(s=0\) request \(k=\min(p,q,L)\). Always take the last
  \(k\) sites of the earlier piece in the **top** row against
  the first \(k\) sites of the later piece in the bottom row.
  This fixed convention matters in (3).

A group's orientation is its top color. Adjacent groups either
touch, in which case they are opposite pieces of different
orientation, or have exactly one equal piece between them.
At that piece any requested sites must come from the row
having its color in the requesting group. Thus different
orientations use different rows. For the **same** orientation
both requests use the same row.

In the latter case, with \(b\) columns available, trim the two
requests until their sum is at most \(b\). First trim requests
of positive-base groups. Always leave at least one rung in
a zero-base group. This is possible since two zero-base groups
meeting at this piece have different orientations. Reducing
a request reduces it on both sides of its group and cannot
create a conflict elsewhere. Successive groups now use strictly
ordered, disjoint sites of each row. This gives a matching on
the two copies in cyclic order.

### Score and cut

Pad the original word with two or three P's to even length.
Use the [two strip drawings of S76](REFLECTED_SITES.md#geometry-for-two-drawings)
for a nested list. Count two per rung and two for each switch
of orientation, in total across the drawings. For even advances
that are both long and one skipping an opposite selected H, count
two by the near and far hook paths. For two short or two long
advances we may count one, and for any even advances zero.
All distances refer to the original backbone with padding.

Use this accounting cyclically on the copies, provisionally
allowing two at every group join. Different orientations
switch. For a same-orientation join across \(b\) equal columns,
one arm skips all \(b\) sites of the opposite color. If at least
one site is unused in the shared row, both advances are long
and the hook gives the full two. When the requests exactly
fill the shared row the bonus is still available if the exposed
gap is long. At worst lose two. Combining with trimming, the
loss at this piece in units of **two** is at most
\[
                         (k_{\rm left}+k_{\rm right}-b+1)_+
\]
using the original requests. A lost rung costs two and the group
persists. The extra unit covers any lost join. The guaranteed
within-group bonuses for \(L\le2\) are unaffected since a base
piece of length at least two then never expands.

To turn this calculation into actual drawings interpolate the
matching as a decreasing homeomorphism of a circle, as in
[the S33 cut](JUNCTIONS.md#from-two-readings-to-one-circle).
Its two fixed points cannot be paired sites, since paired colors
differ. The open arcs are exchanged. Pairs whose first endpoint
belongs to one arc form a nested matching on a single copy.
The other pairs give a second such matching. Both may be read
top forward and bottom backward. Within either list, the skipped
sites between consecutive rungs lie on the respective arm arcs.
All previous hook and spacing claims for these transitions
therefore apply. Cutting loses at most two transitions, each
priced at most two. Use the two drawings on each list, with
a straight walk for an empty list. Each drawing uses the entire
word. U caps and deletion of padding give free ends. The extended
[chain search](chain.py) covers every such list and payment.

### Totals across shifts

Every ordered opposite pair of sites aligns once, giving \(2am\)
base rungs. Each opposite piece of length \(s\) has \(s-1\)
internal transitions. These sum to \(2(a-r)(m-r)\) by pairing
internal edges of opposite colors. Of these \(2N\) have equal
short or long types. There are \(2r^2\) direct changes of equal
pieces by pairing XY and YX edges in both row assignments.
Consequently the total number of groups is
\[
                   2am-2(a-r)(m-r)+2r^2=2rh .
\]

The sum of the original extra requests is \(2G_L\). Indeed
fix one top change from X to Y with incident sizes \(a',b'\)
and one bottom change from X to Y with sizes \(c',d'\) in its
own reversed reading. Put \(u=\min(a',d',L)\) and
\(v=\min(b',c',L)\). At offset zero the request is \(\min(u,v)\).
When the top changes \(s>0\) columns later, the request is
\(\min((u-s)_+,v)\). The intervening opposite columns must
all show XY and the equal pieces on either side must have
at least the requested sizes. With the bottom later exchange
\(u,v\). For each depth \(1\le j\le\min(u,v)\) there are
\(u+v-2j+1\) offsets reaching that depth. They are distinct
shifts since \(u+v\le a'+b'\le h\). The sum over depths is
\(uv\), the clipped version of the [S33 identity](JUNCTIONS.md#exact-sum-of-the-improvements).
The other change direction contributes the same total.

An untouched opposite piece keeps all its equal-type internal
bonuses. At offset \(s>0\) a requested expansion disturbs
at most \(s-1\) of them. In the notation above, the two
signs therefore disturb at most
\((u-1)(u-2)/2+(v-1)(v-2)/2\) over the shifts for one pair
of boundaries. When summed over the boundary indices, each
of \(u,v\) takes the list of values \(u_{ij}\) once. Doubling
for the two change directions leaves at least \(2N_L\)
bonuses in total.

### Counting competition for a row

Consider a same-orientation join across XX. The common X arm
reads X in both adjoining groups. The other arm reads Y in
both. Thus the XX piece is the **entire** intervening X run
of that other arm and is contained in an X run on the common
arm. To see this also at a zero-base group, the neighboring
column on the far side of the change is YY. In that case the
two X runs have a common boundary there.

Fix the two X runs, of lengths \(b\le d\), in their assigned
rows. The contained one can have left and right margins
\(s,t\ge0\) with \(s+t=d-b\). At positive margin \(s\) the
adjacent group can request sites from this piece only if its
opposite columns span that entire margin. Indeed expansion
requires the other end of that opposite piece to be YY, so
the common X run ends just there. Thus its request is at most
\(f(s)\), also valid at zero margin. Likewise the other side
requests at most \(f(t)\).

If both margins vanish, the adjacent zero-base groups have
different orientations. If exactly one vanishes, the convention
at a direct change permits a same-orientation join in **only
one** of the two endpoint placements. At a direct change into
XX the common X must be on the bottom, and at a direct change
out of XX it must be on top. For each interior placement there
is only one shift. This counts at most (3), including just
one endpoint. The same argument applies to YY.

The four drawings per shift thus have total payment over all
shifts at least
\[
       4am+4rh+4G_L-2D_X-2D_Y+2N_L-4h.
\]
Taking the best proves (4).

## A distribution bound for long runs

Suppose \(b,d\ge L\) and \(b\le d\). Put \(H=L+1\) and
\(q(b)=\max(1,2L+1-b)\). Then
\[
             D_L(b,d)\le q(d)(q(b)-q(d)).                           \tag{5}
\]
For \(d\le2L\) both margins are at most \(L\) and every term
in (3) is \(2L+1-d\), proving equality. For \(d>2L\) the sum
can only charge when \(b=L\) and one margin vanishes. That
costs one, covered by the right side.

Draw two independent lengths from any one empirical distribution
of lengths at least \(L\), and let \(Z,Z'\) be the corresponding
\(q\) values. The symmetric expression in (5) is
\(ZZ'-\min(Z,Z')^2\). With \(p_j=\Pr[Z\ge j]\) its mean is
\[
                  \left(\sum_{j=1}^H p_j\right)^2
                         -\sum_{j=1}^H(2j-1)p_j^2 .
\]
Let \(B_L\) be its maximum. Here is an exact rational evaluation.
Replace the square of the sum by the maximum over \(0\le t\le H\)
of \(2t\sum p_j-t^2\). At fixed \(t\), maximize each summand
over \([0,1]\) by \(p_j=\min(1,t/(2j-1))\). The resulting
function has derivative \(2(\sum p_j-t)\). For \(H>1\)
the ratio \(\sum p_j/t\) starts above one and decreases strictly
after \(t=1\), falling below one by \(H\). At its unique crossing
the probabilities are decreasing and \(p_1=1\), hence feasible.
With \(k\) saturated entries we have
\[
 t=\frac{k}{1-\sum_{j=k+1}^H(2j-1)^{-1}},\qquad
 2k-1\le t\le2k+1,\qquad B_L=k(t-k).
\]
For instance \(B_2=8/7\) and \(B_3=48/23\).

When all run sizes are at least \(L\), (4) has
\(G_L=L^2r^2\) and \(D_X+D_Y\le2B_Lr^2\). For \(L\ge3\) set
\[
              C_L=2L^2-2B_L,\qquad
              \lambda_L=\frac{1}{2+\sqrt{4+C_L}} .
\]
In particular \(C_L\lambda_L^2+4\lambda_L=1\).
Since \(q(d)(q(b)-q(d))\le H^2/4\), we have
\(10\le C_L\le2L^2\).

### Proof of (2)

The bound after division by \(2h\) is at least
\[
             \frac{am+C_Lr^2/2}{a+m}+r-1
        \ \ge\ m/2+r-1+\frac{C_Lr^2}{4m}.
\]
The fraction on the left is nondecreasing with \(a\) because
\(C_Lr^2/2\le L^2r^2\le m^2\). Write \(n=m_0\) and \(d=n-m\).
By (2), \(r\ge\lambda_L n+1+d/2\). In the quadratic term
replace the denominator by \(4n\) and reduce \(r\) to
\(\lambda_L n+1\). The resulting score exceeds
\(3n/4+C_L\lambda_L/2>3n/4+1/2\).
The original degree bound is \(2n+2\) including both free ends.
In the four residues of \(n\) we have
\(\lceil(6n+6)/8\rceil-1\le3n/4+1/2\), proving (2).

## Two-site runs and arbitrary singletons

We improve (5) at \(L=2\) by retaining the actual lengths of
gaps at joins. Name the singleton counts \(x,y\), with \(z=x+y\).
For either color, write \(u\) for its singleton count and \(A'\)
for its number of internal short gaps.

**Refinement.** In (4) we may keep the sum of (3) involving
singletons in this color and replace the remaining sum over
lengths at least two by its minimum with
\[
                      2n_2 n_3 + 4r A',                            \tag{6}
\]
where \(n_i\) counts runs of this color of length \(i\).

For lengths \(2\le b<d\) trimming alone is necessary only at
\((b,d)=(2,3)\), and costs at most one per ordered pair.
Indeed the zero-margin group requests at most two and at
margin one the request is at most one. The possible margin
pairs for trimming are therefore just a zero and a one at
\(b=2\). Charge the actual trims to these conflicts, using
the pre-trim requests. Subsequent reductions of either request
do not raise this cost.

The only other loss is when the two final requests exactly
fill \(b\) and the exposed gap is short in the longer run.
For fixed assigned rows and fixed \(b,d\), this can happen
in at most two placements. For \(b=2\) the possibilities
are one endpoint placement and the interior placement with
both margins one. For \(b=3\) only an endpoint can work,
and for larger \(b\) none can. A given short gap therefore
pays at most twice per opposing run in each row assignment.
This gives \(4r A'\). To take the minimum, apply both estimates
to the same loss consisting of actual trims at these pieces
and actual lost joins there. Each unit of trimming is charged
only at the piece causing the reduction.

### Simplifying (4)

Assume \(2z\le r\). Put
\[
 C=89/14,\quad
 P(r,m,z)=Cr^2-13rz+5z^2-\frac9{56}r(5r-m)_+.
\]
We prove
\[
                 2hV\ge2am+2h(r-1)+P(r,m,z).                      \tag{7}
\]

First, \(2G_2\ge8r^2-8rz+4xy+2z^2\). Expand each product
using \(\min(b,d,2)=1+[b,d\ge2]\). The two single-indicator
sums are each \((r-x)(r-y)\). The double-indicator sum is the
product of the numbers of boundaries with both sizes at least
two in the two directions. Each factor is at least \(r-z\).

For (3) a singleton facing a longer run costs at most three.
The charge for the color with \(u\) singletons is therefore
at most
\[
      6u(r-u)+\min\{\alpha(r-u)^2,\ \beta(r-u)^2+4rA'\},
       \qquad \alpha=8/7,\quad\beta=1/2 .
\]
Here we used (5) on the nonsingletons and \(2n_2n_3\le(r-u)^2/2\).

Let \(T=m-r\ge r-z\ge r/2\) and
\(\theta=\min(1,T/(4r))\). The spacing count satisfies
\(N\ge T\min(A,B,T/2)\) by the
[S76 calculation](REFLECTED_SITES.md#removing-the-detailed-counts).
If the smaller short count is at most \(T/2\), use proportion
\(\theta\) of the second estimate in the minimum for that color.
Then \(N\) pays the entire term \(4r\theta A'\). If both short
counts exceed \(T/2\), simply use the first estimates on both
sides and \(N\ge T^2/2\ge\theta(\alpha-\beta)r^2\).
Thus after subtracting \(N\) the two quadratic coefficients can
be taken as \(\alpha\) and \(\alpha-\theta(\alpha-\beta)\).

Each coefficient \(c\) lies in \([1/2,8/7]\), so
\[
    6u(r-u)+c(r-u)^2\le cr^2+5ru-(6-\alpha)u^2 .
\]
Subtract these bounds from the estimate on \(2G_2\).
The coefficient of \(r^2\) is at least
\(8-2\alpha+\theta(\alpha-\beta)=C-(9/56)(5-m/r)_+\).
The remaining quadratic terms
\(4xy+2z^2+(6-\alpha)(x^2+y^2)\) are at least \(5z^2\),
using \(x^2+y^2\ge z^2/2\). This proves (7).

### Proof of (1), with the original endpoint allowance

Write \(n=m_0,\ d=n-m,\ \lambda=\lambda_2\). Use
[S16](UNIVERSAL.md) at \(n\le16\). If the
[S76 selection test](REFLECTED_SITES.md#a-second-theorem-allowing-hh)
already applies we are done. Otherwise (1) gives
\[
    s+(z+d)/2=:r_* \le r
       <((\sqrt{22}-4)/3)n+3/2+d/2,\qquad s=\lambda n+1 .
\]
In particular \(z<0.078n+1<0.14n\), \(s/n<0.251\), and
\(2z<r_*\) since \(1.5z<s\). Both colors have at least
\(2r-z\) sites, so \(m\ge2s+d\), which implies
\(r_*/n\le(s+n/2+z)/(2n)<0.45\).

We can now use (7). The expression
\((am+P/2)/(a+m)\) is bounded below by the smaller of its
value at \(a=m\) and its limit \(m\) at infinity. The latter
gives \(V\ge m+r-1\), enough since \(m\ge2s+d\) gives
\(m\ge n/2+s\), and \(r\ge s\).
For the former we need
\[
                  m/2+r-1+P(r,m,z)/(4m)>3n/4+1/2 .                \tag{8}
\]
For \(2z\le r\), \(P\) is positive and increasing with \(r\).
Indeed \(P/r^2\ge C-13/2+5/4-45/56>0\), and on either linear
piece of the positive part the derivative divided by \(r\) is
at least \(2C-13/2-90/56>0\). Reduce \(r\) to \(r_*\) and use
\(4n\) as the denominator in (8).

For transparency the remaining arithmetic is given explicitly.
The left side after these reductions, less \(3n/4\), is
\[
\begin{aligned}
 & C\lambda/2+C/(4n)\\
 &+z\left(\tfrac12+(C-13)s/(4n)\right)
     +(C/4-13/2+5)z^2/(4n)\\
 &+d\left(Cs/(4n)+(C/2-13/2)z/(4n)\right)+Cd^2/(16n)\\
 &-\frac{9r_*}{224n}(5r_*-m)_+ .
\end{aligned}
\]
Here \(C\lambda^2+4\lambda=1\). The constant is greater than
\(0.608\). The coefficients of \(z,d\) in parentheses exceed
\(0.08,0.18\) respectively using
\(0.1916<\lambda<0.192,\ s/n<0.251,\ z/n<0.14\).
Both pure quadratic terms are nonnegative. Since \(5\lambda<1\),
the final deduction is at most
\[
       \frac{9\cdot0.45}{224}(5+2.5z+3.5d)
                        <0.091+0.046z+0.064d.
\]
This proves (8). The same free-end rounding as in (2) gives
the desired ratio.

## Implementation and validation

[offsets.py](offsets.py) gives the direct two-copy construction
and the bound for arbitrary run sizes. On each shift it forms
the groups, trims overlaps, and pairs the surviving sites.
The function `split` tries cuts between successive original sites
until the second coordinates decrease in increasing order of
the first coordinates. A fixed point of the interpolating map
lies in such a gap. The pairs with first coordinate smaller than
the second occupy one arc, and the others occupy the other.
The [extended optimizer](chain.py) already covers the two
schedules on each part, so it needs no change.

The selector scans H's in their original order. Keep the signed
imbalance, first and current colors, the sizes of the completed
first run and current run capped at \(L\), and whether the
preceding H was taken. Record a zero completed size until the
first change. Skip the current H or take it unless that would
take adjacent original sites. For each state keep the highest
score and a traceback.

Give one per chosen site and two per color change. At \(L=2\)
deduct two per singleton run. At \(L\ge3\) instead reject
any run shorter than \(L\). Apply the run rule when leaving
each internal run. Test the first and last runs at closure,
merging them if their colors agree, otherwise adding a change.
Subtract absolute imbalance and divide by two. This gives the
left side of (1) or (2). Ignore monochromatic choices, whose
value we take to be zero. For fixed \(L\) there are linearly
many states per H, giving quadratic time. With \(v\) the
result and \(t=v-m_0-2\), the exact comparison for positive
\(m_0\) is \(t\ge0,\ C_L t^2+8m_0t\ge4m_0^2\), using
\(C_2=89/14\).

### Reproduction

* [audit_offsets.py](audit_offsets.py) enumerates gaps 2, 3
  and 4 through nine selected sites for four choices of \(L\).
  It adds 480 longer examples, half allowing unselected H's.
  It verifies the requests separately at each boundary pair,
  the charges at each pair of same-color runs, the cyclic
  ordering, both nested cuts and the drawing payments. The
  totals are 37,800 cases, 335,331 alignments and 296,220
  requested extra rungs at nonzero offsets. There were 25,226
  competing pieces and 30,781 trimmed rungs across all offsets.
  It reconstructed 2,119 short-gap charges of (6) directly
  from the final rungs and checked the two-placement limit.
  It checked 39,080 physical walks by index pairs and compared
  1,294 cases with the actual optimizer.
* [audit_offset_counts.py](audit_offset_counts.py) compares
  24,573 selection optima with 293,866 independent subsets on
  all words through length twelve. It tests (5) on 46,774
  length pairs, the rounded threshold on 78,000 count pairs
  and (8) on 3,178,935 integer cases through \(m_0=400\).
  On 40 deliberately constructed longer examples, 20 with
  HH, both previous selection criteria missed the target.
  The new criterion worked on all 40 and each optimizer walk
  passed an independent coordinate recount. This compares
  sufficient conditions on the same search. The sample was
  chosen specifically to test the new thresholds.

These tests supplement the proofs. External review and formal
verification are pending.

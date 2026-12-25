# Two Y doubles at any separation

**S116 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, let \(m\) be the smaller count of H's by
index parity. Read the H sites circularly, keeping their original
parities. A run is a maximal block of one parity in that list. It is
eligible when it contains an H with no immediate H neighbor in the
linear word. Write \(R\) for the smaller number of eligible runs of
the two parities. If
\[
 \boxed{\quad R\ \ge\ \tau m+c,\qquad
 \tau=\frac{\sqrt{257}-1}{64}=0.2348628053\ldots,\qquad
 c=\begin{cases}2&\text{without HH},\\4&\text{with HH},\end{cases}\quad} \tag{1}
\]
the deterministic polynomial algorithm [solve.best](solve.py) obtains
at least **three eighths of optimum with no subtraction**. The walk
is injective with unit steps and free ends. Only adjacent H pairs
at nonconsecutive indices score. For \(m=0\), the optimum is zero.

There is no condition on the spacings, imbalance or order of the
runs. This reduces the general coefficient of [S105](INSERTS.md)
from \(1/4\). Use either test when rounding. At \(m=1000\) with HH,
239 eligible runs per parity now suffice, down from 252.
[S112](THREE_GAP.md), [S114](SPACED_GAP.md) and [S115](JOINT_GAP.md)
retain their stronger tests for particular families. The all-word
three-eighths question remains open.

## 1. The drawing across the gap

Use the [S105](INSERTS.md) construction. On the circle padded to
even length with four or five P's, read X forward and Y backward.
These are the two index parities. Group each cluster of sites at
spacing two into doubles with a singleton first in an odd cluster.
The resulting units are matched in nested order. A base match of
units \(g,t\) costs \(2+|g||t|\) half contacts. Between base matches
there can be reversed insertions as in S105. They cost four half
contacts on entry and two per repetition, with the same exception for
an entire list of one reversal. A mark adds one half contact.

Keep all S115 marks. Add this possibility at consecutive base matches
\[
       x_1:(y_1,y_2),\qquad x_2:(y_3,y_4).
\]
Here \(x_1,x_2\) are singletons and both Y units are doubles. The
gap \(g\) from \(y_2\) to \(y_3\) is even and at least four.
A base match immediately precedes these two. Let \(d,l\) be the X
advances, each even and at least four. The advance to \(y_1\) contains
an H, called \(h\), at odd distance \(z\ge5\) with odd remainder
\(w\ge3\). If a match follows the two matches it must be a base match
with X advance at least four. Contract the two matches at a total
price of nine. The rule for placing these marks together with S115
is given in Section 2.

### Paths

Use the [S83 interfaces](SWING.md#1-the-drawing-theorem). In a
horizontal input the old endpoints \(x_0,y_0\) are \((0,0),(1,0)\).
In the vertical input they are \((0,0),(0,1)\), with both negative
rays clear. All rows strictly above the endpoints are available.
Take unit steps on every segment, omitting any segment of length
zero. The following formulas are implemented in
[wide_gap.routes](wide_gap.py). Write \(T=l/2\).

First draw Y from a vertical start. In both cases the contacts
\(hy_1,hy_2\) are present. The construction chooses its height
according to which of \(z,g\) is larger. They have opposite parity.

* **\(z>g\).** Set \(k=g\) if \(z\ge g+3\) and \(k=g-2\)
  if \(z=g+1\). Put \(A=(z+k-3)/2,\ B=k+(w-1)/2\). Draw
  \[
  \begin{aligned}
    &y_0,(0,2),(A,2),(A,3),(k,3),(k,4)=h,\\
    &(B,4),(B,5),(k,5)=y_1,(k-1,5),(k-1,4)=y_2 .
  \end{aligned}
  \]
  Go left to \(y_3=(-1,4)\) when \(k=g\). Otherwise use
  \((k-1,3),(0,3),(0,4),(-1,4)=y_3\). End with
  \((-1,5),(-2,5)=y_4\). We have \(A\ge k\ge2,\ B>k\).
  The two extra steps in the second version use only columns
  strictly below \(k\) in coordinate value on row three. The
  advances are \(3+2A-k=z,\ 2(B-k)+1=w,\ 2,\ g,\ 2\).
* **\(z<g\).** Set \(A=z-2,\ B=A+(w-1)/2,\ C=A+(g-z-1)/2\).
  Draw
  \[
   \begin{aligned}
   &y_0,(0,2),(A-1,2),(A-1,3),(A,3)=h,\\
   &(A,2),(B,2),(B,3),(A+1,3)=y_1,(A+1,4),(A,4)=y_2,\\
   &(A,5),(C,5),(C,6),(1,6),(1,5),(0,5)=y_3,(0,6),(-1,6)=y_4 .
   \end{aligned}
  \]
  Here \(A\ge3,\ B>A,\ C\ge A\). The returning path on row
  five uses columns zero and one, disjoint from the outgoing
  segment starting in column \(A\). The advances are
  \(A+2=z,\ 2(B-A)+1=w,\ 2,\ 2C-A+3=g,\ 2\).

**Vertical to vertical.** Combine that Y path with
\[
 \begin{aligned}
 X:\ &x_0,(-d/2,0),(-d/2,1),(-1,1)=x_1,(-1,2),\\
 &\begin{cases}
    (-T,2),(-T,3),(-2,3),(-2,4)=x_2 & z>g,\\
    (1-T,2),(1-T,3),(-1,3),(-1,5)=x_2 & z<g .
 \end{cases}
 \end{aligned}
\]
The X lengths are \(d,l\). The remaining contacts are
\(x_1y_0,x_2y_3,x_2y_4\). X stays to the left of Y on the common
rows. The two final negative rays are clear and no higher row is used.

**Horizontal to horizontal.** Translate the displayed vertical-start
Y path by \((1,-1)\). In the case \(z>g\), set \(a=d/2-1\) and use
\[
 X:\ x_0,(0,1),(-a,1),(-a,2),(-1,2),(-1,3)=x_1,
       (-1-T,3),(-1-T,4),(-2,4)=x_2.
\]
For \(z<g\), set \(a=d/2-2\) and use
\[
 X:\ x_0,(0,1),(-a,1),(-a,2),(0,2),(0,4)=x_1,
        (-T,4),(-T,5),(-1,5)=x_2 .
\]
Again the lengths are \(d,l\), and the remaining contacts are
\(x_1y_3,x_1y_4,x_2y_4\). In each case Y stays strictly right of
X on common rows. End with no horizontal ray promises.

**Horizontal to vertical.** Use the first part of the horizontal
to vertical route of [S115](JOINT_GAP.md#three-routes-paying-five-contacts)
unchanged. It ends at \(x_1=(0,4),y_2=(0,5)\), with
\(hy_1,x_1y_1,x_1y_2\) and both negative rays free. Put \(a=g/2-1\).
Complete the two arms along
\[
 \begin{aligned}
 X:\ &x_1,(1-T,4),(1-T,5),(-1,5),(-1,7)=x_2,\\
 Y:\ &y_2,(0,6),(a,6),(a,7),(0,7)=y_3,(0,8),(-1,8)=y_4 .
 \end{aligned}
\]
The advances are \(l,g,2\), and \(x_2y_3,x_2y_4\) complete the five
contacts. These are the usual pivot paths with both final negative
rays free.

All three routes use only the stated free region. Contacts with
\(h\) span at least three steps. Each counted edge has a new endpoint.
The only possible consecutive cross-arm contacts are covered by the
two unit-cap charges as in S105.

### Scheduling proof

The letter for this pair of matches can follow any base feed. It
satisfies an incoming obligation to advance at least four on X.
Use the same two operations as for S115, with the following changes.

1. One alternative processes the matches separately, using ordinary
   closures on gap tuples \((4),(4,2)\) twice. Charge four then five
   half contacts. Four denotes any even gap at least four.
2. From a horizontal or X-low vertical record with even pending
   advances, the direct drawing consumes both feeds and the entire
   pending suffix. This only increases \(d,z\) by even amounts,
   which may change the case of the drawing. The balance rises by
   \(2\cdot5-9=1\). Offer the vertical output and also the horizontal
   output from a horizontal start.
3. After the letter, require the next match if present to be base
   with X advance at least four. Clear the permission to mark an
   S114 singleton immediately afterward. This is exactly the state
   used after the S112 mark.

The S115 short-gap letter remains unchanged and permits the weaker
next-entry restriction. The [forward induction](check_spaced_gap.py)
and [independent replay](replay_spaced_gap.py) both check the combined
alphabet. They use the same two-site pending limit, coverage order
and respective balance reductions as in S114. For each letter the
union of the alternatives is taken before coverage. The replay checks
every transition of the final family again.

| Calculation | States with root | Transitions | New two-match transitions |
|---|---:|---:|---:|
| Forward | 2,058 | 35,441 | 1,909 |
| Replay, final family | 977 | 16,440 | 866 |

Every nonempty stopping state has a record with balance at least
minus one, with the same lone reversed opening adjustment as S105.
This realizes at least the floor of half the total price, less the
unit-cap costs. [The scheduler](swing.py) offers the new direct
routes from two matches back. It computes the first H at odd distance
at least five from the actual Y entry, which leaves at least as
much room as any feasible choice. The existing drawings remain
available. The added candidate considers both readings and both
parities. Its cut generation and marking take quadratic time with
the precomputed H offsets and the scheduling tables have bounded
size per feed.

## 2. Counting opportunities even when they overlap

In a list of matches, call index \(i\) an opportunity when all these
conditions hold.

* Matches \(i-1,i,i+1\) are base matches. At \(i,i+1\) each X unit
  is single and each Y unit is double. They have **any** even gap
  between the two Y doubles.
* The entry to the first Y double contains an H at an odd offset at
  least three, with at least three steps left. The two X entries
  are at least four by the singleton-first rule.
* Match \(i+2\), if present, is base with X advance at least four.

Keep all earlier marks. Scan opportunities in increasing order.
Place a wide-gap mark at \(i\) unless one of these holds.

1. A mark is already present at \(i\) or \(i+1\).
2. A wide-gap mark was placed at \(i-1\).
3. An S114 singleton mark is present at \(i+2\).

If the X entry is at least six, S114 has already marked \(i\).
The same holds by S112 if the odd offset can be three. If the gap
between doubles is two, S115 then covers every remaining possibility.
Consequently every added mark has the data required in Section 1.
Rule 2 prevents overlap with a previous new pair. An earlier S115
pair cannot have started at \(i-1\), since that would give Y entry
two at \(i\). Rule 3 protects the extra predecessor requirement of
the singleton mark. All other requirements hold by the opportunity
definition.

**At least half as many marks as opportunities survive.** Assign
each opportunity to the mark placed there or to a mark that excluded
it. Each old mark at a Y double can receive only its own index and
the preceding one. Each old singleton mark can receive only the
index two earlier. A new wide-gap mark at \(i\) can receive its own
index and \(i+1\), since \(i-1\) was considered before this mark
existed. This proves the count even for arbitrary overlaps.

### The product

Write \(N,L\) for the site counts on X,Y and \(a,b\) for the unit
counts, naming X so \(a\ge b\). Put \(x=N-a,\ k=2b-L\), the counts
of X doubles and Y singletons. Let \(p,q\) be the eligible run counts
of X,Y and \(Z\) the sum over pairs of eligible runs of the minimum
of their two isolated-site counts. Let \(u\) count consecutive HH
edges and set \(j=2+[u>0]\). With \(v_+=\max(v,0)\), define
\[
 H(p,q)=\tfrac12(p-2k)_+(N-4x-3q)_+ .
\]
Let \(V_*\) be the larger of two and the best certified integer
score of a cut. Then
\[
 (2V_*+1)(a+b)\ \ge\
 NL+2ab-2u+2pq+2Z+H(p,q)-\tfrac j2(a+b).                         \tag{2}
\]

Use [the S105 product](INSERTS.md#2-an-extra-product-of-runs).
Each pair of base units occurs once before removing overlaps.
Each X unit has an outgoing list of isolated Y sites, and each
Y unit has an outgoing list of isolated X sites. Exactly \(q\)
of the former and \(p\) of the latter are nonempty. Consider a
Y unit \(t\) with nonempty list. After excluding at most \(2k\)
choices, its next two units \(t',t''\) are both doubles in the
cyclic Y order. Isolation supplies the required H inside the gap
to \(t'\), even when \(t\) is itself a double.

For a base pair \((s,t)\), use \(s',s'',s'''\) for the next three
X units. Require \(s',s''\) single and the entry to \(s'''\) at
least four. This removes at most \(3x\) choices of \(s\), since
entries of two always go to doubles. Require the lists at \(s,s',s''\)
empty, removing at most \(3q\) more. This gives at least
\((a-3x-3q)_+=(N-4x-3q)_+\) choices. In a cut with both successors
present they occur at \((s',t'),(s'',t'')\). The empty lists prevent
insertions before, between and immediately after them. The entry
condition at \(s'''\) is used only if that match follows them.

Lose at most the last two sources per cut and one more when an
overlap deletes the final base match. A deletion requires HH.
An insertion transferred to the opening as in S105 does not
interrupt the three required matches. Distinct retained sources
give distinct opportunities. Applying the half-count just proved
gives \(H(p,q)-j(a+b)/2\) marks over the cuts. The base prices,
insertions, lone reversal convention, overlap deletions and unit
caps are accounted for in S105. This proves (2).

## 3. Removing all spacing and cluster hypotheses

Assume (1). If \(R\ge m/4+2[u>0]\), use S105. This includes
\(m\le132\), since \(132(1/4-\tau)<2\). Otherwise take \(m>132\)
and put
\[
 r=\tau m+c,\qquad \rho=r/m,\qquad \tau\le\rho<1/4+2/m<0.266 .
\]
Assume the guarantee fails. Earlier exits already meet three eighths,
so the solver has tried this candidate. The checkerboard degree bound
is \(2m+2\), including both free ends. The four residues of \(m\)
give \(2V_*+1\le 2\lceil3(2m+2)/8\rceil-1\le1.5m+2\).
Define \(D=NL+2ab-1.5m(a+b)\). Equation (2) yields
\[
 D+2pq+2Z+H(p,q)\le(2+j/2)(a+b)+2u.                              \tag{3}
\]
We have \(Z\ge pq\). Without HH, \(p=q=R\) and
\(Z\ge pq+m-R\) by subtracting one from every run size and
summing the residual minima as in S105. Furthermore
\[
 4pq+H(p,q)\ge4r^2+H(r,r).
\]
Indeed increasing \(p\) cannot decrease either term. Increasing
\(q\) by one costs at most \(1.5p\) in \(H\) and gains \(4p\) in
the first term. These bounds also hold proportionally for real
increments.

### Balancing the counts

Use \(A=N-m,\ E=L-m,\ \lambda=(a-m)_+,\ a_0=a-\lambda=m-X\).
Then \(m/2\le b\le a_0\le m,\ 0\le\lambda\le A\) and
\(x=X+A-\lambda\). A subscript zero denotes the substitution
\((N,L,a,b,x,k)=(m,m,a_0,b,X,2b-m)\). Directly
\[
 D-D_0\ge m(A+E)-m\lambda/2,\qquad
 H(r,r)-H_0(r,r)\ge-1.5r(A-\lambda).
\]
The first uses \(2b-1.5m\ge-m/2\). For the second, increasing
\(k\) to \(2b-m\) decreases or preserves the product, and
\(N-4x\ge m-4X-3(A-\lambda)\). The combined surplus is at least
\(2E+4(A-\lambda)+3.5\lambda\) by \(m>132,\rho<0.266\).

With HH, we have \(u\le L-q+2x\). Indeed the alternate X sites
starting at the first of each spacing-two cluster are mutually at
least four apart. They account for at most one neighbor of each
nonisolated Y, with at least \(q\) isolated Y's excluded. The
remaining \(x\) X sites have at most two neighbors each. Thus the
surplus pays for the increase of the right side in (3) above
\(3.5(a_0+b)+2(m-R)+4X\). Without HH the surplus pays \(3\lambda\)
and we can subtract \(2(m-R)\) for the extra term in \(Z\).

Now put \(z=X/m,\ \ell=(2b-m)/m\). Here \(z\) is a normalized
count, independent of the path parameter in Section 1. We have
\(0\le z\le1/2,\ 0\le\ell\le1-2z\). Expanding (3) implies
\[
\begin{aligned}
 f(z,\ell)={}&4\rho^2-1/4+z/2+\ell(1/4-z)
             +\tfrac12(\rho-2\ell)_+(1-4z-3\rho)_+,\\
 m f(z,\ell)&\le
 \begin{cases}
   2.5-3z+1.5\ell+2R/m & (u=0),\\
   7.25+0.5z+1.75\ell-2R/m & (u>0).
 \end{cases}                                                     \tag{4}
\end{aligned}
\]

### Bounding the minimum

We have \(4\tau^2+\tau/8=1/4\) and \(0.234<\tau<0.235\).
For \(z\ge1/4\) the affine contribution
\(z/2+\ell(1/4-z)\) is at least \(1/4-z+2z^2\ge1/8\).
For \(z\le1/4,\ell\ge1/4\) it is at least \(1/16\). In either
case \(m f\ge m/32+8\tau c\), exceeding the right side of (4),
which is at most \(4.5\) without HH and \(9.25\) otherwise.

On \(0\le z,\ell\le1/4\), put \(z_0=(1-3\rho)/4,\ \ell_0=\rho/2\).
The contribution beyond \(4\rho^2-1/4\) is at least
\[
       \min\{(1-3\rho)/8,\ \rho/8,\ \rho(1-3\rho)/2\}
       =\frac{\min(\rho,1-3\rho)}8 .
\]
Indeed on \(z\ge z_0\) the term \(z/2\) suffices. On
\(\ell\ge\ell_0\) use \(\ell/4+z(1/2-\ell)\).
On the remaining rectangle the contribution is affine in either
variable with the other fixed. Its minimum is at a corner. Only
the origin needs the third bound, and the stated equality follows
by splitting at \(\rho=1/4\). Hence
\[
 m f\ge (8\tau+1/8)c+4c^2/m-\tfrac12(c-(1/4-\tau)m)_+.           \tag{5}
\]

Without HH, \(\rho<1/4\), so the last term vanishes. Since
\(8\tau+1/8>2\), (5) exceeds four, while the right side of (4)
is below \(3+1.5/4\). With HH that right side is below
\(7.25+0.5/4+1.75/4-2(0.234)<7.35\). If the last term of (5)
vanishes, the left side exceeds eight. Otherwise it exceeds
\[
             6+64/m+0.0075m\ \ge\ 6+2\sqrt{0.48}>7.35 .
\]
This contradiction proves (1). All radical comparisons here can
be checked by squaring positive rationals.

## 4. Validation

Run in SquareFold with assertions enabled.

~~~sh
python3 -c 'import check_spaced_gap as c; c.check(True,True)'
python3 -c 'import replay_spaced_gap as r; r.replay(True,True)'
python3 check_wide_counts.py
python3 audit_wide_gap.py
python3 -c 'import check_spaced_gap as c; c.check(True)'
python3 -c 'import replay_spaced_gap as r; r.replay(True)'
python3 audit_joint_gap.py
~~~

The [coordinate and product audit](audit_wide_gap.py) checks 67,500
local paths, including \(z=g\pm1\), long spacings and minimum
advances. It examines 3,985 words with both parities represented,
including all such words through length 11. On 37,261 lists there
are 12,561 new marks and 1,046 pairs of overlapping opportunities.
The best certified score for a fixed word and parity choice improves
22 times. The product is checked using independently counted sizes,
eligible runs and isolated H counts. Sampled drawings are checked
by tracing every claimed edge and counting physical contacts from
scratch. They use the new vertical, horizontal and rising drawings
320, 168 and 230 times.

Eight additional examples with \(m=300,360\), tied or one-site
surplus counts and both HH cases are exactly at the rounded
threshold. Together the audit checks 331 full walks and 12,938
contacts. [The integer stress test](check_wide_counts.py) compares
301,537 profiles with the unreduced inequality, including 164,152
balanced profiles near the factor boundaries. The S115 regression
retains both closure counts and all 335 drawings. These tests
supplement the algebra. The proof is computer-assisted. External
review and formal verification remain pending.

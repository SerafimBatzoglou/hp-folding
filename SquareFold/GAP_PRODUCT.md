# A two-step gap count and a lower threshold for parity runs

**S124 theorem.** Fold a finite linear HP word on the ordinary
four-neighbor square grid. Count nonconsecutive adjacent H pairs in an
injective unit-step walk with both ends free. Let \(n\ge m\) count H
sites by index parity. Write \(A,B\) for the respective numbers of H
sites followed by another H **two indices later**, counting overlaps
and allowing the intervening site to be H or P. Use linear distances.
For \(m=0\) the optimum is zero.

Read the H sites cyclically in their original parities. A run is a
maximal group of one parity in this list. A run is eligible if at
least one of its H sites has no immediate H neighbor in the linear
word. Let \(R\) be the smaller eligible run count by parity. Let \(b\)
count maximal linear blocks of consecutive H's of length at least two.

[solve.best](solve.py) obtains **three eighths of optimum with no
additive loss** in polynomial time under **any** of these conditions.

1. **High density.** Suppose \(A,B>0\) and
   \[
                    \frac nA+\frac mB\le3.                         \tag{1}
   \]
   It suffices to have **at most one HH edge**, or \(R\ge16\), or
   \(b\ge11\). It also suffices that \(R\ge5\) and the total number
   of HH edges is at most \(R(3R-8)/4\).
   In particular (1) holds when both fractions of short gaps are
   at least two thirds. A fraction of \(3/5\) on one side and
   \(3/4\) on the other also suffices.
2. **High density with unrestricted HH.** It suffices that
   \(A\ge2n/3+4,\ B\ge2m/3+4\).
3. **Many eligible runs.** Put
   \[
   \delta=\frac{|\min(A,m)-B|}{m},\qquad
   \rho(t)=\frac{\sqrt{3+9t^2/2}-1}{4}.
   \]
   It suffices that
   \[
          R\ge \rho(\delta)m+
          \begin{cases}3&\text{without HH},\\5&\text{with HH}.\end{cases}       \tag{2}
   \]
   This requires no minimum number of two-step gaps.

For equal H counts and equal short counts the coefficient in (2)
is \(0.18301270\ldots\). At \(m=1000\) without HH this means
187 runs per parity, compared with 236 from [S117](RESET_GAP.md).
Keep S117 for large differences in the short counts. The test in
(1) allows arbitrary arrangements of the gaps and **linearly many
singleton clusters** on both parities. For example on each side
repeat cluster sizes 1 and 5, using gaps four between clusters
of the same run and three to switch runs. Each repetition has
four short gaps in six sites. The [S123](PAIRED_NEIGHBORS.md)
one-exception theorem does not cover the whole list.

The unrestricted theorem remains open. The new argument attaches
a correction to two successive advances. This makes the local
drawing possible. When summed over all cuts the correction cancels
exactly, leaving a product of counts. The proof uses five small
rows of inequalities given below.

## 1. Bounds before imposing any hypotheses

Write \(h=n+m,\ d=n-m,\ w=h-A-B\), and let \(u\) be the number
of HH backbone edges. Reading the two parities on their own
circles, \(w\) counts the long gaps, including the gaps over the
padded seam. Set
\[
 S=3AB-mA-nB,\qquad
 K=3nm+S+Rw+3R^2-8R-2u.
\]
Let \(V\) be the better score of [the marked-arm algorithm](marked.py)
with hooks enabled and the [opposite orientation](gap_product.py).
For every input with \(m>0\),
\[
 \boxed{\quad 2hV\ \ge\
 K+\max\{-2h,\ -3h+2b\min(A,B),\ -3w-2(u-b)\}.\quad}             \tag{3}
\]
[gap_product.costs](gap_product.py) gives a sharper test by
subtracting the actual missing terms in each orientation. It uses
linear time. The two drawing searches are polynomial and return
the walk itself. An early exit in the combined solver when three
eighths is already proved is sufficient for the headline theorem.

## 2. A new local price

Append two P's at even length and three at odd length to close the
word into an even circle. For one drawing use \(q\ge1\) horizontal
rungs, taking consecutive H's of one parity on a forward arc
and consecutive H's of the other parity on a disjoint backward
arc. All advances between rungs are positive even integers. Close
the outside and inside arcs by U's with vertical legs of length
\((l-1)/2\) and one horizontal step when the arc has length \(l\).
Length one is permitted and costs that rung. Let \(c\) count the
distinct covalent rungs. They can occur only at the ends.

Call an advance **short** at length two and **long** otherwise.
Let \(s,t\in\{0,1\}\) be the short indicators of a transition.
Let \(p,q'\) be the corresponding previous indicators. For the first
transition they may be chosen arbitrarily.

* A long gap has a **hook** if there is an H inside it at odd
  distances at least three from both ends. Let \(f,g\) be the
  two hook indicators.
* A long gap has an **end mark** if its last interior site is H.
  Let \(i,j\) be the indicators. Short gaps have neither flag.

Use the price
\[
 P=3st-s-t-(s-p)(t-q')
   + f(1-t)+g(1-s)+3fg+2(it+js).                                \tag{4}
\]
One may always ignore end marks. The new term
\(-(s-p)(t-q')\) charges a simultaneous change from both long
to both short, or vice versa. It credits changes in opposite
directions.

**Arm lemma.** A drawing has score at least
\[
                  2V_{\rm arm}\ge3q-1-2c+\sum P                  \tag{5}
\]
in doubled units. Here and below the sum is over actual transitions.
The two exterior rays of the current rung are tracked by bits
1 on the left and 2 on the right. Rows above it are free.
The opening scores one before the cap correction and starts with
both rays clear.

### Moves used

Each move earns the new rung. The following bonuses are in whole
contacts beyond that rung. Write \(a=s+2t\), let \(F\) be the
incoming ray mask, and use bitwise union for \(\lor\).

* **Link.** Earn zero and exit with \(F\lor a\) for \(a\ne0\),
  or both rays free for \(a=0\).
* **Slide toward side \(k\in\{1,2\}\).** Require bit \(k\) in
  \(F\) and \(F\lor a=3\). Earn one and keep just \(k\) if
  that side is short, otherwise no bits.
* **End mark facing a short advance.** When \(F\lor a=3\), a link
  earns one bonus and exits fully clear. A slide toward the short
  side, when legal, earns two bonuses in total.
* **Two long advances.** With one hook use a far hook for one
  bonus and retain only the opposite bit. If the hooked ray is
  clear, a near hook earns one and retains both bits. With both
  hooks use two far hooks for three bonuses with no outgoing
  promise. From both clear, two near hooks earn three with both
  bits clear.

The link and slide coordinates are in
[S123 Section 3](PAIRED_NEIGHBORS.md#3-four-moves-between-horizontal-contacts).
The mixed link uses the lower excursion on the long side since its
ray is free. For a long left side its end mark lands at \((0,1)\)
next to the old left H at \((0,0)\). In the right slide it again
lands at \((0,1)\), before the new left H at \((1,1)\).
The reflection covers a long right side. The new same-arm edge
spans at least three steps. See [S74](RUN_DENSITY.md#local-paths)
for the two hook paths with arbitrary odd offsets. In the double
case the two interior H's also contact each other. These paths
stay on separate sides. They occupy the old row only along free
rays and leave the claimed outgoing rays clear.

Every interior cross-arm bonus spans more than one step along
either circular arc, even for a unit cap. In particular a slide
crosses at least one positive even advance as well as an end arc.
The contacts are distinct and deleting the padding preserves them.

### Five-row induction

For each requested mask \(F=0,1,2,3\), keep a lower bound on
twice the total bonuses minus the sum of \(1+P\) so far, among
drawings leaving at least \(F\) clear. Different columns can use
different drawings. The rows below suffice. The first column of
every row is zero.

| Row | Last short mask | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|---:|
| O | 0 | 0 | −1 | −1 | −1 |
| L | 1 | 0 | 0 | −1 | −1 |
| R | 2 | 0 | −1 | 0 | −1 |
| U | 3 | 0 | 0 | −1 | −2 |
| V | 3 | 0 | −1 | 0 | −2 |

The opening with four zeros dominates any starting row. With rows
and columns ordered by short masks \(0,1,2,3\), the part of (4)
before the flags has the following matrix, previous mask first.
\[
 \begin{pmatrix}
   0&-1&-1&0\\
   0&-1&0&1\\
   0&0&-1&1\\
   -1&-1&-1&1
 \end{pmatrix}.
\]
Add 0, 1 or 5 for zero, one or two hooks at mask 0. Add 2 for
the end mark at a mixed mask when present. Thus there are nine
possible inputs, counting the two sides separately.

For incoming row \(D\) and a move from mask \(F\) to \(G\) with
bonus \(v\), offer \(D_F+2v-1-P\) to every submask of \(G\).
The componentwise maxima dominate O, L, R respectively for next
mask 0, 1, 2. For next mask 3 they dominate U from O, L or U,
and V from R or V. For example from L to mask 3 the price is
one. Starting at bit 1, sliding left keeps bit 1 with balance
zero. At bit 2 the reflected move keeps bit 2 with balance −1.
Linking from zero leaves both bits with balance −2. These are
the four claims of U. [check_gap_product.py](check_gap_product.py)
displays the entire maximum calculation in executable form and
checks all 180 inequalities from the stated moves.

The first column now gives twice the bonuses at least
\(q-1+\sum P\), proving (5). The optimizer in
[marked.plan](marked.py) includes these exact moves via
[ledger.transitions](ledger.py) and [hook_credit.options](hook_credit.py).
Its interval recursion may stop at any rung, deducting its inner
cap cost, and considers every opening with its outer cap cost.

## 3. Summing the cuts

Call the more numerous parity X and the other Y. First read X
forward and Y backward. At every cut of the circular H list take
the next \(m\) sites and match their X sites against the Y sites
of the complementary arc in reverse. The two counts agree. By
the [S44 product bijection](MARKED.md#every-ordered-pair-appears-once)
each of the \(nm\) possible pairs occurs exactly once. Indeed if
the X rank in the H list is \(i\), let \(a_i\) be the number of
earlier X's. With zero-based periodic ranks, the cuts starting at
\(k=i-m+1,\ldots,i\) pair this X with forward Y rank
\(k-1-a_i\bmod m\). These cover all Y sites.

Give each pair the price of its **outgoing** gaps on the separate
parity lists, taking previous bits cyclically even at an opening.
This is permitted by the arm lemma. Include a formal price also on
the terminal pair of each nonempty cut, to be subtracted later.
On each circular list the sum of the current short bit minus the
previous short bit is zero. Consequently the sum of the correction
in (4) over the product is exactly
\[
            -\left(\sum_X(s-p)\right)\left(\sum_Y(t-q')\right)=0.
\]
The first three terms sum to \(S\).

Let \(P_X,P_Y\) count gaps with hooks on the respective lists.
An X gap has a hook precisely when the Y run inside it contains
a site with neither neighbor H. All H's inside are Y, so only
the gap endpoints could be immediate H neighbors. Thus the two
hook counts are the eligible run counts in exchanged order.
The hook contribution sums to
\[
 P_X(m-B)+P_Y(n-A)+3P_XP_Y\ \ge\ Rw+3R^2 .
\]

Let \(E_X,E_Y\) count end marks on the two gap lists in this
reading. End marks add \(2(E_XB+E_YA)\) to the sum. Reverse both
readings for a second search, equivalently exchanging the forward
and backward arms. Over the two orientations the sum of \(E_X+E_Y\)
is \(2b\). In increasing order, the marked endpoint must be the
second H in a linear H block, since its immediate predecessor
is H and the site two before it is absent or P. In decreasing
order use the penultimate H instead. Each block of length at least
two contributes once in each direction. In particular the average
contribution is at least \(2b\min(A,B)\).

Over all cuts there are exactly \(u\) covalent rungs, by the same
bijection. The opening loss in (5) is at most \(h\), including a
possible empty cut. It remains to bound the omitted terminal prices.

### Three bounds for terminal prices

Place the boundary just after the first arc of the cut. The terminal
pair is the nearest X before this boundary and the nearest Y after it.
Both outgoing gaps therefore span the boundary. A terminal double
hook requires a boundary between distinct runs. Inside a run one
of the two gaps is internal to the run. Each hooked X gap can
contribute a double hook only at the two ends of the eligible Y
run it encloses. The corresponding Y gap estimate gives at most
\(2R\) terminal double hooks, even when single-site runs occur.

* Ignoring end marks, every price is at most one except a double
  hook, when it is at most five. The sum omitted is at most \(h+8R\).
* With end marks, a mixed price can reach two. The upper bound
  \(2h+8R\) suffices, including the double hooks.
* Ignoring end marks again, there are \(u-b\) occurrences of HHH,
  by summing length minus two on nonsingleton H blocks. Thus
  \(h-w-(u-b)\) short gaps have middle site P. Each corresponds
  to a distinct boundary between two consecutive H's of the same
  parity in the H list. These cuts are nonempty, since an empty
  cut would use exactly all the Y's on its first arc and would
  end at a change of parity. The terminal price at each of the
  indicated boundaries is mixed. Indeed the other advance spans
  at least those two H sites, so is long. The price is −1 unless
  the preceding advance on the short side was long, in which case
  it is at most zero. There are at most \(w\) exceptions since
  every particular short gap here occurs once. This reduces the
  first upper bound to
  \[
              h+8R-2(h-w-u+b)+w=3w-h+2(u-b)+8R .
  \]

Substitute these three upper bounds into the sum of (5), averaging
orientations when using end marks. This proves (3). All active
end marks and hooks have nonnegative contributions, so omitting
a class of them for a weaker estimate causes no problem.

## 4. Consequences for three eighths

By [S110](PREFIX_SHARDS.md) assume \(m\ge26\). Every contact uses
one H of each parity. Internal H sites have at most two slots and
each H end adds one. With equal counts one parity has at most
one H end. Thus an upper bound on optimum is \(2m+1+[d>0]\).
Let \(G\) be the ceiling of three eighths of that upper bound.
By the four residues of \(m\),
\[
 2h(G-1)\le \tfrac32 mh+
 \begin{cases}m&d=0,\\2m+d&d>0.\end{cases}                       \tag{6}
\]
We prove strict inequalities above this threshold. Write the
rightmost allowance as \(J\). The basic term \(3nm\) is
\(3mh/2+3md/2\).

### High short-gap density

Condition (1) says \(S\ge0\) with positive \(A,B\), which implies
\(A>n/2,\ B>m/2\) since the padded gap is long on each parity.
For \(0\le k\le2n\) use
\[
 S+kw\ge km/2.                                                     \tag{7}
\]
Indeed if \(w<m/2\), writing \(x=n-A,\ y=m-B\) gives
\(S=nm-2mx-2ny+3xy\ge n(m-2w)\). Otherwise use \(S\ge0\).

For \(R\ge5\) and \(4u\le R(3R-8)\), use the third option
in (3) and (7) with \(k=2\). The excess above \(3mh/2\) is at least
\(3md/2+m+3R^2-8R-4u+2b>J\). Strictness holds since either
\(u=0\) or \(b\ge1\).

Suppose now \(u\le1\). With no HH, all runs are eligible, so
[S118](RUN_COVERS.md) handles the remaining case \(R<5\).
With one HH edge, only its two endpoints can fail to be isolated.
At least all but one run of each parity are therefore eligible.
For \(R<5\) there are at most five runs per parity. By the
[S118 table](RUN_COVERS.md#4-handling-hh-at-the-smaller-sizes)
only the balanced case with five runs, \(R=4\) and
\(26\le m\le29\) remains. The third bound in (3) gives excess
at least \(S+w+14\). This exceeds \(m\) if \(w>m-14\).
Otherwise \(x,y\ge R=4\) gives
\(S\ge m(m-2w)+48\ge m(28-m)+48\ge19\), which also suffices.

For arbitrary HH, \(u\le2(m-R)\) by counting HH edges at the
minority H's, at least \(R\) of which are isolated. Also \(w\ge2R\)
since a hook requires a long gap. Hence
\[
                   Rw+3R^2-8R-2u\ge-4m .
\]
If \(b\ge11\), the second option of (3) gives excess strictly above
\(3md/2-4m-3h+11m=3md/2+m-3d\), which is at least \(J\).

Now suppose \(b\le10\). Since every HHH contributes a short gap,
\(u\le h-w+10\). The first option in (3) gives excess at least
\[
 \tfrac32 md+S+(R+2)w+3R^2-8R-4h-20.                               \tag{8}
\]
At \(R\ge16\), (7) with \(k=18\) supplies \(9m\) for the two
terms involving \(S,w\). Substitution gives a value above \(J\).

For condition 2 we have \(S\ge4h+48\) by expanding at the two
lower endpoints for \(A,B\). The case \(b\ge11\) is already proved.
In (8) use \(Rw+3R^2-8R\ge-3\) by \(w\ge2R\). The inequality
\(S\ge n(m-2w)\) gives
\[
 S+2w\ge(1-1/n)S+m\ge(1-1/n)(4h+48)+m>4h+38+m
\]
since \(h\le2n\) and \(n\ge26\). This suffices in (8).

### Similar numbers of short gaps

For \(t\ge0\) let \(Q(t)=S+tw+3t^2\) and put
\(a=\min(A,m)\). On replacing \(n,A\) by \(m,a\), the original
\(Q(t)\) is at least the replacement minus \(md\). In fact the
difference is \((A-a)(3B-m)-dB+t(d-A+a)\). The last term is
nonnegative and the first two together are at least \(-md\),
by checking \(A-a=0,d\). Completing the square in \(a+B\) gives
\[
 Q(t)\ge -md+\frac{8t^2+4mt-m^2}{3}
                 -\frac{3(a-B)^2}{4}.                              \tag{9}
\]
The omitted square is \([3(a+B)-2(m+t)]^2/12\).
The last two terms of (9) sum to zero at \(t_0=m\rho(\delta)\).

Without HH the third option of (3) is \(3nm+Q(R-3)+10R-27\).
At \(R\ge t_0+3\) its excess above \(3mh/2\) is at least
\(md/2+10t_0+3>J\) since \(\rho(0)>0.18\).

With HH the first option in (3) and \(u\le2(m-R)\) give
\(3nm+Q(R)-8m-2d-4R\). The right side of (9) minus \(4t\)
increases for \(t\ge t_0\). At \(R\ge t_0+5\) we obtain excess
at least
\[
 \tfrac12 md-2d+\frac{68t_0-4m+140}{3}.
\]
Here the last term is greater than \(2m\), so the result again
exceeds \(J\). This proves (2) and completes the theorem.

## 5. Reproduction and scope

Use Python with assertions enabled in SquareFold.

~~~sh
python3 check_gap_product.py
python3 audit_gap_product.py
python3 audit_hook_credit.py
python3 audit_marked.py
python3 check_marked.py
~~~

The first check has no solver imports. It checks the 180 local
inequalities and 53,640 arithmetic substitutions including (9).
The second enumerates the cuts directly and recomputes prices by a
separate table. It checks the terminal correction, the count bounds
and the optimizer, then verifies all walk coordinates and scores
by nonconsecutive index pairs. It uses all words through length
12 with both colors and 288 longer seeded inputs. Across 8,049
words it checked 140,662 nonempty cuts and 16,098 physical walks,
with 73,835 contacts. Among larger inputs the new cut calculation
was tested on 47 run cases, 136 density cases and 76 cases with
the additive four in the hypothesis. Categories can overlap.

The last three commands replay earlier audits of the hook paths
and the original marked optimizer. All passed. No computer search
over unknown words or count ranges is needed for (3). The finite
table and the algebra give the general argument. The uses of S110
and S118 for the headline result inherit their computational proofs.
External review and formal verification are pending.

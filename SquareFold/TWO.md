# Three eighths for arbitrary mixtures of singleton and double parity runs

**Theorem.** Given a finite linear HP string, color its H's by index
parity and read their colors circularly. If every run has size at
most two, [solve.best](solve.py) constructs in polynomial time a
square-lattice fold scoring at least three eighths of the optimum,
with no additive loss. HH, HHH and longer consecutive H stretches
are permitted, and either end can be H or P.

This closes the remaining cases of the two-size corollary in
[SEGMENTS.md](SEGMENTS.md). The proof is computer-assisted.
The main new estimate uses four possible types of paired runs,
four possible patterns of unit advances, and a correction at
each end. Its verification uses only exact comparisons.

## Geometry and algorithm

Let \(m\) be the smaller H count by parity, and let \(e=0\) if the
counts are equal and 1 otherwise. By [the degree bound](SPARSE.md#parity-and-ends)
the required integer score is at most
\[
                  g=\lceil (6m+3+3e)/8\rceil .
\]
The cases \(m\le16\) follow from [UNIVERSAL.md](UNIVERSAL.md).
Let \(r\) denote the number of runs of each parity. We can assume
\(9\le r\le129\) by [SEGMENTS.md](SEGMENTS.md) and \(m\le2r\).
Trim the majority list to \(m+e\) H's, leaving every run nonempty.
Write \(a=m-r,\ b=a+e\), the respective counts of double runs.
We trim only the planning list. Every residue is drawn.

Use the even circular padding of [CHAIN.md](CHAIN.md) and number
the runs modulo \(2r\). For **all** \(2r\) choices of the cut \(s\),
form blocks of two runs \(i=s+k,\ j=s-k-1\) for \(0\le k<r\).
Go forward in the left run \(i\) and backward in the right run
\(j\). Each block has one slot for a rung, except that two double
runs give two slots. Two double runs are paired in order. For one
double and one singleton, either H of the double may be chosen
to pair with the singleton. Call the total number of slots \(S\).

Keep the outermost and innermost slots. At every other step one
may pass over zero, one or two slots, arriving at a rung chosen
from the next retained slot. Use the even link, Z, P and B from
[the preceding proof](SEGMENTS.md#reflections-and-switches).
A unit cap earns nothing and the added contacts are noncovalent
even in this case. [two_runs.py](two_runs.py) optimizes this
list by dynamic programming on the slot, choice of rung and the
bit indicating whether both rays are clear. It uses the actual
advances and counts only noncovalent rungs. This takes \(O(n+r^2)\)
time and \(O(n)\) working space for word length \(n\), including
reconstruction at the best cut.

## A local inequality

Mark each boundary between runs if its H's are consecutive
backbone sites in the original linear input. A type \(t=0,1,2,3\)
records which runs are doubles, with left bit 2 and right bit 1.
The incoming mask \(u=0,1,2,3\) records which of the two incoming
boundaries are marked, in the same bit order. This uses the marks
at the extremes of the runs, before choosing representatives.
In particular the first mask has both bits equal to the starting
cap mark \(p\). Write \(q\) for the ending cap mark.

**Lemma.** At a fixed cut with \(r\ge2\), the algorithm can earn
\(V\) satisfying
\[
 4(V-S)\ \ge\ \sum_{k=0}^{r-1} A(t_k,u_k)+I(t_0,p)+J(t_{r-1},q).
                                                               \tag{1}
\]
All three tables are in quarter contacts. Each two-column end
table has the unmarked case first.

| Runs left, right | A 00 | A 01 | A 10 | A 11 | I 0 | I 1 | J 0 | J 1 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| 1,1 | 2 | −1 | −1 | 0 | −2 | −4 | 0 | −4 |
| 1,2 | 2 | 2 | −1 | 1 | −2 | −1 | 0 | −3 |
| 2,1 | 2 | −1 | 2 | 1 | −2 | −1 | 0 | −3 |
| 2,2 | 3 | −2 | −2 | 1 | −2 | −4 | 2 | −2 |

### A recurrence for the proof

Here scores are in whole contacts relative to one per slot, with
each bypassed slot charged one. A pair \(z=(v,c)\) gives values
with arbitrary output and with clear output. Use componentwise
maxima, and \(-\infty\) for unavailable entries. The following
operations are feasible.
\[
 \begin{aligned}
 E(z)&=(\max(v,c+1),c),\\
 O(z)&=(\max(v,c+2),v),\\
 D_u(z)&=\begin{cases}
 O(z)&u=0,\\
 (c+1,-\infty)&u=1,2,\\
 (v,v)&u=3 .
 \end{cases}
 \end{aligned}
\]
Here \(E\) is an even step using a link or Z. \(O\) is an odd
step of at least three on both sides using B or P. \(D\) is an
ordinary odd step with the stated unit mask. We use lower bounds
only, so ignoring a possible reset on a long even link is safe.

At the entrance of the next block keep seven value pairs. The first
four \(F_u\) give the result of reaching its first rung from previous
blocks, depending on its unit mask. Three auxiliary entries are
\(O(z),E(z)\) from the last retained final slot of the previous
block, and a delayed \(O\) from one block earlier if the previous
block had only one slot. Call the entries \(T,L,R\), respectively.
They do not yet include costs of slots to be bypassed. For the first
block use \(F_0,F_1,F_2=(0,0)\), \(F_3=(-1,-1)\), with auxiliary
entries unavailable. Using the later site of a double at the first
cap removes a possible unit cost.

Set \(x=F_u\). The following specifies the new values \(z\) ending
in the current block and the values for the next entrance.
The variable \(w\) below ranges over the four masks at that entrance.

* **Two doubles.** Use \(z=\max(E(x),T-1)\). Either use both
  slots, or bypass the first. Bypassing the first gives an odd
  step with an additional even advance on each side, so \(T\)
  applies. To enter the next block use
  \(F'_w=\max(D_w(z),O(x)-1)\), where the latter bypasses the
  current second slot.
* **One slot.** If there is a double put \(y=F_{u\setminus t}\),
  removing the bit of the double. Choosing its later H lengthens
  the incoming advance by at least two. Put \(z=\max(x,y)\).
  For two singletons use \(y=x\). For the next entrance take
  \[
           F'_w=\max(D_{w\setminus t}(x),D_w(y),L-1,R-2).
  \]
  The earlier H of a double instead lengthens the outgoing advance.
  Bypassing one whole single-slot block combines two odd switches
  into an even step. Bypassing two such blocks combines three into
  a long odd step. These are exactly the last two options.

Set \(T'=O(z),\ L'=E(z)\). Set \(R'=T\) for a one-slot block,
unavailable otherwise. On the final block take \(z_v\), its arbitrary
output value, minus one if the ending cap is marked. For an unequal
block with a marked cap we may also take \(x_v\), since the earlier
H of the double prevents that unit cap. Thus the final adjustment
\(\delta_q\) is zero if \(q=0\), and otherwise \(-1\) improved to
\(\max(-1,x_v-z_v)\) on an unequal block.

This proves feasibility of every option without assuming a skipped
position can be used twice. An extended odd step clears both unit
bits on a bypass, or the specified arm's bit when choosing the far
end of a double. The other mask bits are then still exact. Each
choice uses at most two consecutive bypassed slots. The geometric
algorithm therefore dominates this recurrence.

### Checking the table

Subtract \(z_v\) from all seven output pairs, and call this transition's
gain \(w=z_v\) in the normalized computation. Translation invariance
makes the sum of gains, plus the final adjustment, the recurrence's
total gain. Starting after one block with each type and cap mark,
[check_two.py](check_two.py) closes the set of normalized states under
all 16 type-mask choices. It obtains 116 states and 1,856 arcs.
Unavailable entries always remain unavailable under addition. Finite
entries and the potential values below are integers.

A potential \(P\) on these states verifies (1). For the first step
ending at \(j\), require \(P_j\le4w-A-I\). For each later step
from \(i\) to \(j\) require
\[
 P_j\le P_i+4w-A,\qquad
 P_i+4w-A+4\delta_q\ge J(t,q)\quad(q=0,1).
\]
The verifier initializes with the first-step upper bounds, relaxes
the arc upper bounds by minima, and then checks **every** inequality,
including all 3,712 terminal tests. Summing the initial inequality,
the intermediate arc inequalities and the last terminal inequality
proves (1). This computation needs no numerical optimization.

## Averaging the table

Across the \(2r\) cuts every ordered pair of opposite runs occurs
once. Indeed \(i-j=2k+1\bmod 2r\) determines \(k\) uniquely, then
\(s=i-k\). For each left color separately, the incoming ends of the
left and right runs range over the **same set of \(r\) boundaries**,
one preceding the left color and one following the opposite color.
The sum of \(S\) in this orientation is \(r^2+ab\).

Fix one such boundary class. Use \(a,b\) for the numbers of double
runs after and before these boundaries, swapping their names if
necessary by symmetry. Let \(p\) count marked boundaries, \(c,d\)
the marked ones with doubles after and before, respectively. The
numbers of runs in the order unmarked single, marked single,
unmarked double, marked double are
\[
 (x,u,f,c)=(r-a-p+c,p-c,a-c,c),\quad
 (y,v,h,d)=(r-b-p+d,p-d,b-d,d).
\]
Multiplying these histograms according to table A gives total
\[
 K=2xy-xv-yu+2(xb+ay)-uh-vf+ud+vc+3fh-2(fd+ch)+cd.
\]
For the end corrections each boundary occurs once at each end when
we sum all cuts. The terminal type uses its two adjacent runs in
the reverse order, which does not change J. For the class above
the sum of I and J is at least
\[
 B=-2(r-p)+2\max(0,f+h-r+p)-8p+4(c+d)-6\min(c,d).
\]
Indeed, among unmarked boundaries at least \(\max(0,f+h-r+p)\)
have doubles on both sides and receive zero instead of \(-2\).
Among marked boundaries the sum is \(-8p+4(c+d)-6t\) with \(t\)
the number having doubles on both sides, at most \(\min(c,d)\).

If for every possible class
\[
                 4(r^2+ab)+K+B>4r(g-1),                        \tag{2}
\]
then summing (1) yields some integer score at least \(g\). This
argument only adds the end corrections after summing all cuts.
The class of the ending boundary need not be the class at the start.

## Finite calculation

For \(9\le r\le129\), \(0\le a\le b\le r\), \(b-a=0,1\),
\(r+a\ge17\), first apply the coarser inequality of
[SEGMENTS.md](SEGMENTS.md#summation-and-corollaries). For the
remaining triples [check_two.py](check_two.py) checks (2) for all
\(0\le p\le r\) and \(\max(0,a+p-r)\le c\le\min(a,p)\).
The analogous interval for \(d\) only needs its endpoints and
the two possible interior breakpoints \(c\) and \(a+b-c-r+p\).
The expression is affine between them. Just 27 triples remain.

For these, keep the \(b\) double runs of one color, and retain only
\(k\le a\) double runs of the other, shortening the rest to singletons
in the matching list. The explicit choice \(k\in\{0,1,2\}\) is in
the orders function of the verifier. It never reduces the required
score \(g\). The 27 cases lead to 26 distinct tests \((r,b,k,g)\).

[check_two.cpp](check_two.cpp) generates all choices of the \(b\)
positions up to a cyclic rotation, and all choices of the \(k\)
positions. This covers every order by simultaneous rotation of
the lists. It applies the robust interval calculation of
[UNIVERSAL.md](UNIVERSAL.md#a-lower-bound-valid-for-every-completion)
with unknown unit marks on all changes of color. If necessary it
branches on the next unknown mark, stopping with failure if six
splits on a path do not suffice. All 123,184 orders passed in
136,156 nodes. The Python verifier checks the count for each test by
the independent rotation formula times \(\binom rk\). All original
distances are covered, since the nested rung algorithm can choose
any of the retained sites and still places every other letter.

The [coordinate audit](audit_two.py) separately evaluates the table
on individual cuts, verifies the claimed contacts and every unit
step, and checks the exact sum against the histogram calculation.
It checks 560,840 drawings on 70,285 words, including all size
and mark patterns with two through four runs
per color admitting a nonunit spacing, and longer examples with
variable spacings and trimmed majority lists. See
[STATUS.md](STATUS.md#reproduction) for commands.

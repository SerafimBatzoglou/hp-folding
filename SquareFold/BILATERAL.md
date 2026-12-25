# Grouping both arms beats one third for large minority count

**S82 theorem.** For every finite HP string on the four-neighbor square
lattice let \(m\) be the smaller of the numbers of H's at even and odd
indices. The deterministic polynomial algorithm [bilateral.py](bilateral.py)
produces an injective unit-step fold of the entire linear chain, with
both ends free. Its number \(V\) of nonconsecutive adjacent H pairs satisfies
\[
             V\ \ge\ \frac{1003}{1500}m-5
       \ \ge\ \left(\frac13+\frac1{1000}\right)\mathrm{OPT}-6.       \tag{1}
\]
If the word has no HH, it achieves \(V\ge69m/100-1\).

Each H can supply at most two contacts plus one per free end, and
every contact uses one H of each index parity. Thus \(\mathrm{OPT}\le2m+2\),
which gives the second inequality. The first implies **strictly more
than one third** of optimum for \(m\ge2834\), and at least
\((1/3+1/2000)\mathrm{OPT}\) for \(m\ge5668\). Without HH the
strict improvement holds for \(m\ge72\). These are sufficient
thresholds. The constant loss still matters for a universal ratio.
The unrestricted three-eighths problem is open.

The construction is also included in [solve.best](solve.py) whenever
the earlier candidates have not already attained their exact or
three-eighths guarantees.

## Units, cuts and weights

Use \(m\) H sites of each parity, ignoring any others in the proof.
All sites stay in the drawing. At \(m=0\) use a straight walk.
Append four P's at even length or five at odd length to form an even
circle. No short gap or HH adjacency crosses this seam.

On each parity form maximal clusters of sites two steps apart. Pair
the sites within each cluster, leaving a singleton **first** if the
size is odd. Use the forward reading for X and the reverse reading
for Y. Name the parities so the pair counts \(x,y\) satisfy \(x\le y\).
Each unit is a singleton or a pair. In a list read in the stated
direction a singleton has incoming distance at least four, a pair
has incoming distance two or at least four and then internal distance
two. The distances are original backbone step counts.

Mark a unit by its first site in the specified reading. Write
\(A=m-x,\ B=m-y\) for the two numbers of marks. Use every cut of
the circular list of \(A+B\) marks. Take the next \(B\) marks as
the first arc and the remaining \(A\) as the second. Pair every X
mark of the first arc to a Y mark of the second in reverse order.
The counts agree. Over all cuts these pairs run through the full
product once. Indeed for an X at rank \(i\) and cut starting at
\(j=i-B+1,\ldots,i\), the forward Y rank of its partner is
\(j-1-N_X(i)\bmod B\), where \(N_X(i)\) counts X marks strictly
before rank \(i\) in forward numbering from zero. This follows by
subtracting the X count between \(j\) and \(i\) from the last
Y rank before \(j\). Use periodic numbering across the seam.
This is the [S44 bijection](MARKED.md#every-ordered-pair-appears-once).

Pay 3 for two singletons, 4 for a singleton and a pair in either
order, and 6 for two pairs. The sum of payments over all cuts is
\[
   W=3AB+xB+yA+xy=3m^2-2m(x+y)+2xy .
\]
We claim
\[
                      V_{\rm sym}\ge\frac{W}{2(A+B)}-5 .           \tag{2}
\]
Without HH replace the 5 by 1.

Unwrap a nonempty cut from its first X mark to its first Y mark
in forward sequence order. Each unit extends inward by zero or two.
Within an arm these intervals are disjoint and ordered. Compare
the two **innermost** marks. If their forward separation is less
than three plus the sum of their extensions, remove this last unit
pair, losing at most six in weight. The preceding physical endpoints,
if present, now have at least five steps between them. One removal
therefore suffices. This handles HH even when a unit contains an
opposite mark. Without HH no removal is needed. Indeed an odd mark
separation of one is impossible, three would forbid either extension
and five would forbid two extensions.

For remaining weight \(w\) the drawing lemma below gives at least
\(\lceil(w-2)/2\rceil\) contacts before a possible unit outer cap
costs one. Empty lists score at least zero. Thus each cut loses
at most \(3+1+1=5\) relative to half its original weight. Without
HH only the loss of one from the drawing lemma remains. Take the
largest certified value and apply the product sum to get (2).

## Drawing lemma for two grouped arms

Use any two such lists with equal numbers of units, in inward order
on the two disjoint arms, whose inner separation after all extensions
is at least three. The labels on each arm after its first unit are
\[
               L=(4),\qquad S=(4,2),\qquad T=(2,2).
\]
Label 4 stands for any even distance at least four. The label of
one arm places no restriction on the other. In particular runs
of arbitrarily many T's are allowed.

Maintain a horizontal contact with any subset of its two outer rays
guaranteed free, or a vertical contact with the low site on either
arm. Use the precise [S59 interfaces and moves](HOOK_PAIRS.md#interfaces-and-drawing-rules).
These specify a free upper half-plane above the interface and, for
the vertical case with the low site on the left arm, two free left
rays. Use reflection for the other side. We may choose either arm
as the center at each horizontal contact. At a vertical contact the
low arm is the center. Both arms always keep their original parities.

For clarity the finite proof below uses the following even moves.
Take a nonempty prefix from each pending list. On the center arm
use its last site, at distance \(d\). On the other use its last
site alone, or an earlier one and the last, at advances \(e,r\)
with \(r=0\) for one partner. These lengths are sums of consecutive
pending gaps. Any skipped letters are included in the paths.

* In the horizontal case use the ordinary link or a slide for
  one partner. Use the horizontal double for two partners if
  \(d\ge4\) and either the partner ray is free, \(e=2\), or
  \(d\ge6\). The link into a vertical contact is available at
  \(d,e\ge4\), and also at \(d=2\) when the partner ray is free
  or \(\min(e,r)=2\) for a double.
* From vertical use a shared partner at \(d=e=2,\ r=0\).
  With \(d\ge4\) use a pivot for a single and also for a double
  when \(\min(e,r)=2\) or \(d\ge6\). The higher single rise
  is available at \(d\ge6,\ e\ge4\).

A plain single gives one, a slide, share or double gives two.
The additional side contact in a slide or share is across the
arms. Every gain uses a new vertex. All ray conditions and output
promises are those of S59, interchanging left and right when the
center is on the other arm. An advance represented by a sum of
labels is either exactly two or at least the stated even lower
bound. All these moves survive increasing any long label. The
[optimizer](bilateral.py) uses actual distances.

Open with the first sites forming a horizontal rung and the lower
U cap, both rays free. Alternatively take the first site on one
arm with both sites of the other first unit when that unit is a
pair. Use either S59 double opening, for a vertical interface or
a horizontal one with the pair-side ray free. If the outer gap
is just one, the single opening is an edge and the two double
openings are the other three sides of a unit square, counting
the edge to the first partner provisionally. Only this edge can
be covalent. Close above the last horizontal contact or on the
free side of the vertical contact by the usual odd U. Unused
pending sites lie in that cap. Erase the padding to get the
required linear walk.

### Finite proof for unbounded lists

After each pair of units store records \((f,P,Q,v)\). Here \(f\)
is an interface, \(P,Q\) are the suffixes of still pending advances
and \(v\) is a lower bound on twice the provisional score minus the
total payment so far. Different records can have different drawings.
Use all openings above with their unconsumed sites pending. For
each subsequent pair of letters append their gaps to the suffixes
and subtract their payment. At initialization and after every feed,
close under the listed moves until no new value is possible. A move
consumes a nonempty prefix on each side, so decreasing minimum
pending length is a valid processing order. Keep the largest value
per key. Keep at most one pending gap per arm after closure.

[check_bilateral.py](check_bilateral.py) drops values below −8
and clips each remaining value above its residue modulo two to
that residue. It discards a weaker horizontal promise if a stronger
one with the same pending gaps gives at least its value. Omit a
new state if its records witness all promises of a previously
retained state at equal or greater values. In that event the
earlier state itself can be used, since every one of its records
has a witness on the current prefix. No upper estimate is used.
All four opening cases and all nine subsequent label pairs are
included. Every state has an entry at least −2, permitting
immediate closure. This proves the drawing lemma by induction.

| Verification | States | Transitions |
|---|---:|---:|
| S59 move generator and forward closure | 126 | 1,134 after opening |
| [Independent table and recursive closure](replay_bilateral.py) | 69 | 625 including opening |

The second program retains every weaker ray mask, drops balances
below −7, and clips above 1. After searching it separately rechecks
that the final list of states covers the four openings and every
one-step successor of every listed state. It imports no solver code.
The optimizer keeps the actual best score per consumed-prefix pair
and interface within this buffer rule. It can therefore reconstruct
a walk with the claimed score.

## The difficult distribution and the contacts from HH

Set \(p=x/m,\ q=1/2-y/m\), so \(p,q\ge0,\ p+q\le1/2\).
The leading coefficient in (2) is
\[
   F=\frac{2-p+2q-2pq}{3-2p+2q}
    =\frac23+\frac{p+2q-6pq}{6(3/2-p+q)} .
\]
Put \(c=1003/1500=2/3+1/500\).

If \(p+4q\ge2/55\), then \(F\ge c\). For \(q\ge1/6\)
the numerator of the correction is at least
\(1/2-2q+6q^2\ge1/3\). At \(1/110\le q\le1/6\) it
suffices that \(2q\ge(3/250)(3/2+q)\), true already at
\(1/110\). For \(0\le q\le1/110\) substitute the lower
bound \(p\ge2/55-4q\) in the numerator. The resulting
\(2/55-(2+12/55)q+24q^2\) decreases throughout this interval
and the required right side \((3/250)(3/2+q)\) increases.
The same endpoint comparison suffices.

It remains to consider \(p+4q<2/55\), where almost all Y sites
are in pairs and most X sites are singletons. Thin X by keeping
the first, third, fifth and so forth within each cluster. This
leaves \(A=m-x\) centers spaced at least four apart. Keep just
the \(y\) pairs on Y, with \(2y\) sites. Let \(b\) be the number
of these centers at distance one from at least one kept Y site.

### Few adjacent centers

At \(b\le207m/1000\), omit these \(b\) centers. Write \(a=A-b\).
The remaining selected sites are nonconsecutive, the centers are
spaced at least four apart and every selected Y cluster is even.
There are \(a>y\) centers. Apply the [S61 matching estimate](SURPLUS.md)
to the \(y\) double units and use the [single-floor drawing](SIDE.md).
Each matched double gives two contacts, so
\[
                         V\ge 2y-y^2/a.
\]
Here \(a/m\ge 793/1000-p>189/250+4q\). For
\(0\le q\le1/110\),
\[
        (189/250+4q)(1-2q-c)-(1/2-q)^2>0
\]
since the constant is positive and the derivative is
\(4(1-c)-378/250+1-18q>0\). Hence \(V\ge cm\).

### Many adjacent centers

Let \(T\) count retained centers with two adjacent retained Y sites,
and \(E\) those with exactly one. Thus \(T+E=b\). A center counted
in \(T\) occupies the middle of a two-step Y gap. Write \(T_i\)
for those internal to a pair and \(T_b\) for those between pairs.
A center counted in \(E\) is at the first or last interior site of
an inter-pair Y gap of length at least four. All these statements
use the retained Y sites, even if other H's occur inside the gaps.

We claim a second bound
\[
       V_{\rm mark}\ \ge\
       \frac{2Ay+\max(T^2/2,AE/2)}{A+y}-5 .                        \tag{3}
\]
Use the same product of cuts, now with one mark per retained center
and one for the **first** Y in each retained pair. The two arms
have constant roles. Write the ordered matches of one nonempty
cut as \(X_j\) against \(Y_j,Z_j\), where \(Y_j\) is the mark and
\(Z_j\) is two steps later in the inward reading. Write \(k\)
for the number of matches. The following three drawings underlie
[marked](bilateral.py).

1. Open with a horizontal double. At each later center use the
   [horizontal double](CAPACITY.md#drawing-a-list) with Y advances
   \(e,2\), where \(e\) runs from \(Z_j\) to \(Y_{j+1}\).
   The Y ray is always free. When \(e=2\) and both advances
   to the next match have an H at their first step, get one
   bonus. Indeed the two first steps are at \((0,1),(1,1)\)
   above the old rung. Each \(T_b\) gap supplies such a first
   step on Y. At least \(T\) centers have such a first step
   on X, because each center between two Y sites has a Y
   on its forward side. Thus the product has at least \(TT_b\)
   potential bonuses.
2. Shift the assignment. Open with \(X_1,Y_1\) only. Give
   \(X_{j+1}\) the partners \(Z_j,Y_{j+1}\). The first Y
   advance is now always two, so the horizontal double works
   with any even second advance and no incoming ray promise.
   The same first-step bonus now gives at least \(TT_i\)
   potential bonuses. The last \(Z_k\) goes into the closing
   cap. The shift uses one fewer partner in total.
3. Open with a vertical double, then use the vertical
   [pivot](PIVOT.md) with second advance two, keeping the
   original assignment. When the advance from \(Z_j\) to
   \(Y_{j+1}\) has length \(e\ge4\), its first step above
   \(Z_j=(0,1)\) is \((0,2)\) and \(Y_{j+1}\) is at \((0,3)\).
   This follows directly from the upper loop of the pivot.
   An H on this first step gives a new same-arm contact at
   sequence distance \(e-1\ge3\) along that arc. Use also the
   reversed word, keeping the same centers and pairs but
   reversing their directions. At least \(E/2\) marks are
   first steps in one direction. Thus the product has at least
   \(AE/2\) potential bonuses in that direction.

These bonuses are separate from the center-partner contacts and
from each other. In the first two drawings they join interior
points on opposite arms. Each arc between them includes at least
three steps. In the third drawing the complementary arc includes
the rest of the double and the center arm. The first-step bonuses
are charged to the outgoing transitions of matches. The product
sum includes one possible outgoing transition at the last match
of each cut which must be subtracted.

Here are all the losses for a cut. Start from \(2k\) plus its
potential bonuses. Subtract at most one for the missing final
transition and one for a unit opening cap. In the unshifted
drawings let \(D\) be the forward separation from \(X_k\) to
\(Y_k\). For \(D=3\) the contact with \(Z_k\) is covalent,
costing one. For \(D=1\) drop the last double, costing two
and at most one bonus leading into it. The new inner cap, if
any, is then long. At \(D\ge5\) there is no cost. In the
shifted drawing subtract one for the initial single and at most
one if \(D=1\) for the final cap. This gives loss at most five
in every case, including a single match. Empty cuts need no
drawing. Take maxima after averaging. Since
\(\max(TT_i,TT_b)\ge T^2/2\), this proves (3).

At \(b>207m/1000\) we have either \(T\ge7m/40\) or
\(E>32m/1000\). Since \(A/m>53/55\), the bonus in (3) is at
least \(49m^2/3200\) in either case. The deficit satisfies
\[
 \frac{\tfrac23(A+y)m-2Ay}{m^2}
            =\frac{p+4q}{3}-2pq < \frac2{165}.
\]
Finally \(49/3200-2/165>(3/2+1/110)/500\), and
\((A+y)/m\le3/2+1/110\). Substituting in (3) proves (1)
in the last case.

## Stronger coefficient without HH

Here we can thin X and use **all** Y sites, including the singletons.
When \(x<y\) we have \(A>B\). The [S61 weighted estimate](SURPLUS.md)
with \(m-2y\) singletons and the [S69 floor](SIDE.md) give at least
\[
 \left\lfloor\frac{3m-2y}{2}-
        \frac{4(m-y)^2-(m-2y)^2}{4(m-x)}\right\rfloor
       =\lfloor mG\rfloor,\qquad
             G=\frac34-\frac{(1+4q)p}{4(1-p)} .
\]
If \(F\ge69/100\) apply (2) with loss one. Otherwise
\[
                     -7+38p+62q-200pq<0 .
\]
At \(p=1/2-q\) this expression is \(12-76q+200q^2>0\).
Consequently \(p<1/2-q\), which is \(x<y\), and \(q<19/100\)
since otherwise the expression is decreasing or constant in
\(p\). At \(p=24/(124+400q)\) the expression times \(124+400q\)
is \(44+88q+24800q^2>0\). Thus \(p\) lies below this threshold,
equivalent to \(G>69/100\). This proves the no-HH assertion.

## Algorithm and validation

The two cut searches take quadratic time in the number of H's,
plus linear time for the input and output. Each chosen symmetric
cut uses a bounded number of records per unit and stores predecessor
links. The S61 selection uses the earlier polynomial algorithm.
The full solver can stop earlier on a proved exact family or once
its three-eighths test succeeds.

Run from the SquareFold directory with assertions enabled.

~~~sh
python3 check_bilateral.py
python3 replay_bilateral.py
python3 audit_bilateral.py
~~~

[audit_bilateral.py](audit_bilateral.py) tested 4,535 inputs,
including all words of lengths zero through eleven, random strings,
and families with controlled interior and exterior H marks. It
checked 7,361 ordered unit pairs, 2,606 nonempty schedules after
trimming, and 650 additional schedules with a forced unit outer
cap and up to 65 pairs of units. In total it checked 17,371 walks
with 151,889 contacts counted directly. The arithmetic replay
covered 5,302,625 triples of counts through m = 500. The audit tests unit caps, both orientations of the low arm, the product
bounds, and the piecewise choice of algorithm. The small word
HHPHHPPHP catches a covalent last edge in an unshifted double
with \(D=3\). The proof and code both deduct it. These physical
tests supplement the two finite inductions. External review
and formal verification remain pending.

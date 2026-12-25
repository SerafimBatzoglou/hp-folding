# Rounding, contact cycles and a closing edge

**Update.** [S61](SURPLUS.md) settles every full-list case under these
spacing conditions, for arbitrary endpoints and parity counts.

Suppose a finite linear HP string on the ordinary square grid has
no HH. Let X denote the H sites of one index parity and Y those
of the other. Require that no two X sites be two indices apart.
There is no constraint on the Y spacings beyond the absence of HH.
Write \(x,y\) for the two counts, \(m=\min(x,y)\), and \(e_X,e_Y\)
for the numbers of chain endpoints of these colors.

**Theorem.** A deterministic polynomial construction always gets
at least
\[
                         T(m)=\lfloor(3m+2)/4\rfloor
\]
contacts. This is at most **one contact** short of the integer
target \(\lceil 3\,\mathrm{OPT}/8\rceil\). The exact three-eighths
ratio follows under any one of these conditions.

* \(x=y\) and \(e_X=0\). This includes both P tails.
* \(x>y\) and \(e_Y=0\).
* Both ends are H of opposite parities, except possibly when
  \(x=y=m\equiv1\pmod4\), the endpoint Y is isolated at distance two
  and there are at least \(m/4\) disjoint two-step pairs of Y's.
* The usual degree bound \(U=\min(2x+e_X,2y+e_Y)\) satisfies
  \(3U\le8T(m)\), or the stronger tests below apply.

These conclusions apply to [solve.best](solve.py), which uses
[priced.py](priced.py) on this class. Its early return on the
[three-arm family](THREE_ARMS.md) is exact there and also meets
the displayed score bound. Previous sufficient conditions continue
to apply, including the [small-count result](CHAIN.md) and
[arbitrary Y with X spacing at least six](SHARE.md).

**Update.** [S58](ROUND_UP.md) improves the guarantee to
\(\lceil3m/4\rceil\) and closes all balanced cases, all cases
in residue three and further unequal counts.

## Numerical bound

Form units as in [the weighted circle theorem](PRICED.md).
There are \(s\) close pairs S of Y sites and \(\ell=y-2s\)
singletons L. Let \(B=y-s\) and match these \(B\) units to X
in nested order at values 2 and \(3/2\), respectively. By the
[two-direction drawing](FLOOR.md), a maximum of value \(W\)
gives a score at least \(\lfloor W\rfloor\).

If \(x\ge B>0\), the weighted circle theorem reads
\[
 W\ge \frac{3y}{4}+
         \frac{(x-y)(3y/4-s)+3R/4}{x},                              \tag{1}
\]
where \(R=r_+r_-\ge1\) when \(x>B\). For \(x\ge y\)
this is strictly above \(3m/4\) unless \(x=y=B\).
If \(x<y\) put \(d=y-x\); the same right side becomes
\[
               \frac{3m}{4}+\frac{d(s-3d/4)+3R/4}{m}.
\]
Here \(s\ge d\), so this too is strictly above \(3m/4\).

For \(B\ge x=m>0\), restrict to any \(m\) units and all X's.
If \(m\) is odd, a half circle and its complement have opposite
majorities, so give at least \((m+1)/2\) pairs by reversing one
list. For \(m=2k\) we get \(k+1\) pairs. Indeed any unbalanced
half suffices. Otherwise the halves coincide pointwise by sliding
the cut. Cut after a non-X and before X, take all \(k\) X's
of the first half against the \(k\) non-X's of the second, then
add the last non-X of the first against the first X of the second.
Thus \(W\ge 3(m+1)/4\) in either case. This stronger bound may
be rounded down as usual.

When \(m>0\) we have now proved \(W>3m/4\) in all cases.
Because \(2W\) is integral, the floor is at least \(T(m)\).
For \(m=0\) there are no contacts. The following table compares
this result with [the degree bound](SPARSE.md#parity-and-ends).

| \(m\) | \(T(m)\) | \(\lceil3(2m+2)/8\rceil\) | Sufficient upper bound on OPT |
|---|---:|---:|---:|
| \(4k\) | \(3k\) | \(3k+1\) | \(2m\) |
| \(4k+1\) | \(3k+1\) | \(3k+2\) | \(2m\) |
| \(4k+2\) | \(3k+2\) | \(3k+3\) | \(2m+1\) |
| \(4k+3\) | \(3k+2\) | \(3k+3\) | \(2m-1\) |

For \(x>y=m>0\), (1) gives \(W>3m/4+1/4\). In fact
\(3m/4-s\ge m/4\), and with \(d=x-m\) we have
\(dm+3>m+d\). Hence in the last row \(W>3k+5/2\),
which gives score at least \(3k+3\). This proves the second
case of the theorem. Likewise for \(x<y\) with \(B\le x\)
the condition \(d(4s-3d)+3R>m\), now with \(d=y-x\),
suffices in the last row.

## Contact cycles when X has no free endpoint

Suppose \(x=y=m>0\), \(e_X=0\) and a fold has score \(2m\).
Every X then has exactly two H neighbors and two P neighbors
joined to it along the chain. Two X's cannot share an adjacent
P, as both would be bonded to it, contradicting the X spacing.

No Y can have three H neighbors. Indeed for three of its neighboring
X sites, one is perpendicular about Y to each of the others.
Both opposite square corners are occupied because their neighboring
X sites use every direction. Neither corner can be P by the preceding
observation. This gives the middle X three H neighbors, impossible.
Thus even if one or both endpoints are Y, every Y has exactly two
H neighbors by the total score.

The H adjacency graph is consequently a union of simple cycles.
At any Y bend, the two incident X's force their other common neighbor
to be H by the same argument. The resulting unit square exhausts
the degrees of all four vertices and is an entire component.
Every other component bends only at X sites. Every straight side
between consecutive bends has even length, since its ends have
the same parity. The perimeter is twice the sum of the eastward and
northward lengths, hence divisible by four. This is true of the
unit squares too. Every component therefore contains an even
number of Y sites.

In particular odd \(m\) implies \(\mathrm{OPT}\le 2m-1\).
Together with the table and \(U\le2m\) this proves the first case.

## Keeping one endpoint while closing the chain

If both ends are H of opposite parities then the length \(n\)
is even and at least four. Omit just the endpoint Y from the
selection and use **all** X's, including the endpoint X. On this
selection let \(W'\) be the maximum priced matching value. Then
we can draw the original linear word with at least
\[
                              1+\lfloor W'\rfloor                  \tag{2}
\]
contacts. This strengthens [the earlier closing construction](JOINED.md)
for the priced matching by retaining the X endpoint.

Indeed draw the original even cycle without padding. The shortest
possible seam advance between selected sites is three because the
endpoint Y and the next P are unselected. This allows no new two-step
cluster of Y sites, no adjacent selections and no X spacing below
four. The only other seam distances needed in [the drawing](FLOOR.md#available-moves)
are odd advances at least three, including at the two caps.
The same two reading orders therefore prove the inner guarantee.
The closing edge from residue zero to \(n-1\) becomes a scored
contact upon opening the chain. It is distinct from every counted
edge since the endpoint Y was omitted. With an empty matching
draw a rectangle of width one and height \(n/2-1\).
The extra optimization still takes quadratic time.

For \(x<y\) the new smaller count is still \(m\), so (2) gives
\(1+T(m)\), sufficient by the table. Suppose \(x\ge y=m\).
At \(m=1\) the equal case has optimum at most one and is immediate.
For \(x>m=1\) two eligible pairs sharing the Y are attainable
by the [three-H construction](STRIP.md#three-h-sites). Now take
\(m\ge2\). With \(s'\) pairs among the remaining \(m-1\) Y's,
applying (1) at \(x=m\) gives
\[
                         W'\ge 3m/4-s'/m>3m/4-1/2.                \tag{3}
\]
If there are extra X sites, one may take a sublist of \(m\)
of them for this numerical argument. Half-integrality and (2)
settle rows zero, two and three of the table. In row two we use
\(U\le 2m+1\) for opposite endpoints. Row one follows as well
if \(s'<m/4\), for then \(W'>3k+1/2\).

For \(x>m=4k+1\) we may take \(m+1\) X sites. By (1),
\[
             W'\ge \frac{3(m-1)}4+
                   \frac{2(3(m-1)/4-s')+3R/4}{m+1}.
\]
If \(s'<(m-1)/2\) then the fraction exceeds \(1/2\), as
\(R\ge1\). If \(s'=(m-1)/2\) then \(W'\) is an even integer,
and the positive fraction already gives \(W'>3k\).
Either way (2) gives at least \(3k+2\).

Finally if \(x=y=4k+1\), a score of \(2m+1\) requires saturation
on both colors. By the [endpoint rectangle](BALANCE_ENDS.md#the-endpoint-obstruction)
this is impossible if the endpoint Y has another Y two steps away.
Without saturation \(T(m)\) suffices. If it is isolated, removing
it preserves \(s'=s\), giving exactly the exception stated above.

## Checks and scope

[check_closing.py](check_closing.py) generates induced contact cycles
rooted at X with initial edge east through length 18. Of 7,566 cycles,
6,274 had odd Y count and all were excluded by the shared-P test.
Eight cycles passed the test. This checks a necessary local condition
only. The second test reconstructs 8,718 walks, covering all allowed
words and choices of X with opposite H endpoints through length 22
and 600 larger balanced examples. Direct contact counts confirmed
48,796 contacts on the retained sites and every extra endpoint
contact. In 3,545 walks the shortest seam advance was three.

These are partial results for one choice of spacing constraints.
No general elimination of the one-contact deficit or of the
spacing hypotheses is asserted.

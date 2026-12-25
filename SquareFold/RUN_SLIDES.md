# Combining reflections of parity runs with compressed matching

**S80 theorem.** In the ordinary square HP model take a finite linear word
without HH. Color its H's by index parity and read them circularly.
Assume both colors occur, in \(r\) maximal runs each, and **every
run has size at most ten**. A short gap joins successive H's of a run
two backbone steps apart. Append two or three P's to make the circle
even, so a gap over the seam is long. Call the color with more short
gaps Y, breaking a tie either way. Let X be the other color.

[solve.best](solve.py) achieves at least \(3\,\mathrm{OPT}/8\)
in polynomial time with both ends free if either row applies.

| Sizes allowed on X | Sizes allowed on Y | Minimum \(r\) |
|---|---|---:|
| 1 through 10 | 1 or 5 through 10 | 500 |
| 1 through 10 | 1 or 4 through 10 | 4,000 |

Run order, H counts, internal spacings and P tails are otherwise
arbitrary. [S15](NINE.md) continues to cover all \(r\) at maximum
size nine. The new test (3) below applies also to runs of sizes two
and three at any \(r\). The unrestricted problem remains open.

## A reflection with two drawings

Let \(m\) be the smaller H count. Each H has at most two available
neighbors besides the chain, plus one per free end, so the optimum
is at most \(2m+2\). Set \(g=\lceil(6m+6)/8\rceil\). Then
\(g-1\le 3m/4+1/2\). The solver can stop if it meets the target for
a sharper degree bound. Its early exact return is covered by the
[rail construction](THREE_ARMS.md).

Use [S15's reflections](NINE.md). For cuts \(j=0,\ldots,r-1\) pair
runs \(j+k\) and \(j-1-k\) modulo \(2r\) for \(0\le k<r\), reading
in opposite directions away from the cut before \(j\). Every pair
of opposite runs occurs exactly once. Indeed the sum of its indices
is \(2j-1\bmod 2r\), and each cut covers all runs.

Each paired block starts with a horizontal H–H rung at any pair of
sites in the two runs. Use [links, slides and doubles](WEIGHTED.md#geometry)
until we choose to stop. Let \(p,q\) count internal gaps on X and Y
and \(a,b\) the short ones. Reflect left and right as needed.
Let \(D_x\) count each short X gap once per side on which the run
extends beyond that gap. For \(p>0\) this is \(2a\) minus the short
indicators of the first and last gaps, subtracting the same indicator
twice at \(p=1\). For \(p=0\) it is zero.

Make two independent drawings. At the start of a block give one
drawing both clear outer rays and the other no ray promise. The
starting cap permits both. Require at least one drawing to finish
the block with both rays clear. Use the one-row [square](bundles.py)
in that drawing for the next color change and the height-three
ordinary switch in the other. Advances are odd and at least three
because the colors change, there is no HH and the seam is padded.
The square earns two contacts beyond the next rung by vertical
adjacency on both arms. The ordinary switch restores both rays,
giving the entry condition for the next block. The drawings can
use different starting and ending sites in every block. Draw all
skipped residues in the advances and caps, then remove the padding
as in [S2](SPARSE.md). All earned edges have original H endpoints
and are noncovalent.

Let \(F\) be the maximum sum of the two payments **after** the first
rung within a block under these entry and exit rules. Put \(E=9F-2pq\).
For all \(0\le p,q\le9\) the following inequalities hold.
\[
\begin{aligned}
14E &\ge 9[ab+(p-a)(q-b)],                                      \tag{1}\\
4E &\ge 3D_xq+(2p-18a)(q-b) \qquad(q\ge3).                    \tag{2}
\end{aligned}
\]

### Finite proof of (1) and (2)

Represent the lists by short/long bits. The [weighted arm moves](WEIGHTED.md)
have these exact guarantees.

* A link uses one gap per side for one point. Two long gaps reset both
  rays. Otherwise retain clear bits and set the bit on each short side.
* A right slide uses one gap per side for two points. Require the
  right ray clear and either the left ray clear or the left gap short.
  Only the right ray can stay clear, exactly for a short right gap.
* A double uses one long left gap and two right gaps for two points.
  Require the first right gap short or the right ray clear. Only the
  right ray can stay clear, exactly for a short second right gap.
  Allow also the reflected slide and double.

Fix the first rung. For each pair of suffixes, incoming ray mask and
exit requirement (unrestricted or both rays clear), maximize over
stopping if allowed and each applicable move plus its value on the
remaining suffixes. Store impossibility separately. Next maximize
over starting rungs by allowing either list to discard a first
site before starting. For incoming masks 0 and 3 add the two
values, requiring exit mask 3 on one designated drawing. Take the
larger sum over the two designations. Induction on the total number
of gaps gives \(F\).

[check_run_slides.cpp](check_run_slides.cpp) evaluates this suffix
recurrence with a leading sentinel and the next gap in the low bit.
It checks (1) on \(1023^2=1,046,529\) pairs and (2) on 1,039,368.
[audit_slide_bounds.py](audit_slide_bounds.py) separately grows
prefixes forward, planting the first rung at every prefix and using
the move generator of the solver. Both find two equalities in (1)
with positive right side and two in (2) with \(D_x>0\).

### The reflection bound

Each block earns two first rungs over the two drawings and each
join another two. Average over cuts and drawings. With X and Y
counts \(x,y\), put \(P=x-r,\ Q=y-r\). Write \(A,B_s\) for the
two short counts. The best score \(V\) satisfies
\[
 V\ \ge\ 2r-1+\frac{PQ}{9r}+\frac{\sum E}{18r}
 \ \ge\ 2r-1+\frac{PQ}{9r}
       +\frac{A B_s+(P-A)(Q-B_s)}{28r}.                         \tag{3}
\]
The last term sums (1) using all opposite run pairs. A lower bound
strictly above \(g-1\) suffices. [run_slides.py](run_slides.py)
optimizes a single drawing over all masks, hence covers each of
the drawings in this argument. It stores a best predecessor per
prefix pair and mask, with the best legal switch at each boundary.
There are \(xy\) prefix pairs across all cuts. Reconstructing at
most one walk per cut also takes polynomial time.

## What failure of the reflection would imply

Normalize by \(r\) and put
\[
 w=m/r-1,\quad d=|x-y|/r,\quad T=(Q-B_s)/r,\quad D=\sum_x D_x/r,
 \qquad \theta=\frac9{32}+\frac{27}r-2(w-27/8)^2 .
\]
Here \(D\) sums over X runs. Suppose the middle expression in (3)
is at most \(g-1\). Completing the square gives
\[
                 0\le \sum E/r^2\le\theta-2wd.                   \tag{4}
\]
As \(r\ge500\), we get \(2.96<w<3.79,\ 0\le\theta\le0.33525\)
and \(d<0.06\).

Set \(a_0=A/r,\ b_0=B_s/r\). By (1),
\(a_0 b_0+(P/r-a_0)T\le14\theta/9\).
Since \(b_0\ge a_0\), this first gives \(a_0<w/2\).
The left side is then at least \(a_0 Q/r\), so
\(a_0\le14\theta/(9w)<w/16\). It follows also that \(T<1/5\).
Every Y run has \(q=0\) or \(q\ge3\). At \(q=0\) inequality (2)
is automatic. Sum it and use \(P/(2r)-9a_0/2\ge7w/32\) in (4).
This gives the directed bound
\[
 0\le D\le D_*=\frac{4\theta}{3w}-\frac7{24}T-\frac83d<0.16 .      \tag{5}
\]

## Compressed matching

Use X as centers. Greedily pair successive Y sites at distance two,
starting at the linear beginning. Each S unit has two sites, each
remaining L unit has one. Write \(sr\) for the number of S units,
\(B=y-sr\) for the total number of units and \(fr\) for the number
of Y runs of size four giving two S units. Every cluster of \(k\)
Y sites at steps two produces \(\lfloor k/2\rfloor\ge(k-1)/2\)
pairs. Each of the \(fr\) runs contributes at least one extra to
twice the pair count beyond its short gap count. Thus \(2s\ge w-T+f\).
In particular \(s>d\) and \(0<B<x\).

Apply [S77 equation (2)](BETWEEN_CENTERS.md#paying-for-physical-short-gaps)
to the full list. With \(K\) the adjusted half-weight in that theorem,
\[
  2xK\ge 2x(2B+y)-4B^2+(2B-y)^2+r^2H-BrD,\qquad
  H=(M+R(2))/r^2 .                                                \tag{6}
\]
The score is at least \(\lfloor K/2\rfloor\). The first three
terms on the right sum to at least \(3xm+4(x-m)\). For \(x\ge y\)
their excess over \(3xm\) is \((x-m)(4B-m)\), with \(B\ge m/2\).
For \(y>x\) the excess is \(dr^2(4s-3d)\ge0\).
If this construction also scores at most \(g-1\), then
\(K\le2g-1\le3m/2+2\). Put
\[
       h=\min(s,(x-B)/r),\qquad z=w-T-2d>2.64 .
\]
We have \(2h\ge z+f\), since \(h\ge s-d\). From (6),
\[
                H\le (1+w+d-h)D_*+4(w+1)/r .                   \tag{7}
\]

### Counting starts of marked runs

Recall the opposite readings in S77. Cancel X's against partners
by the parenthesis rule. Each uncanceled X has a plain slot. Each
partner has a marked slot containing the X's since the preceding
slot, followed by that partner. A marked run has as many X's as
partners, and each prefix has at least as many X's as partners.

Let \(\ell r,tr\) count marked runs starting with L and S in the
first reading. Set \(n=\ell+t\), and use primes in the second
reading. A stretch of plain slots immediately before a marked run
is in the same X run as the first group of canceled centers. That
group has at least as many centers as there are units in the first
Y run, by the prefix property. The X run has size at most ten.
Thus at most nine plain slots precede a start with L. At a start
with S the first Y run contains at least two units, and at least
three except possibly in the \(fr\) runs above. Counting all
\(x-B\) plain slots gives
\[
       h\le9\ell+8t,\qquad h\le9\ell+7t+f,                      \tag{8}
\]
and likewise with primes. In the size-five row \(f=0\).

Use the S77 counts \(C,M,E_U\), with U the second reading.
We have \(r^2H\ge 2C+M+E_U\). Each pair of marked runs contributes
its smaller length to \(C\). Thus \(C/r^2\ge nn'+tt'\), strengthened
to \(nn'+2tt'\) in the size-five row. Each first L compares with
every strictly higher ranked S in the other reading. These give
\(M/r^2\ge\ell(s-t')+\ell'(s-t)\). Each first S in U adds one
to \(E_U\) per run in the first reading, giving \(E_U/r^2\ge t'n\).

**Size-five row.** Exchange readings if necessary so \(\ell\ge\ell'\).
Combining the preceding bounds gives
\[
 H\ge7tt'+2\ell\ell'+2\ell t'+\ell't+h(\ell+\ell').
\]
The right side is increasing in each variable, so for a lower bound
replace \(t,t'\) by \((h-9\ell)_+/7,(h-9\ell')_+/7\), and truncate
\(\ell,\ell'\) at \(h/9\). Divide by \(h^2\), writing \(l,l'\) for
the truncated counts divided by \(h\). This gives
\[
 \frac H{h^2}\ge \frac{1+l'(68l-1)}7
       \ge\frac{271}{1904},
\]
by \(l\ge l'\) and the minimum of \(68(l')^2-l'\). Hence
\(H\ge271z^2/7616\).

**Size-four row.** Put \(\beta=\max(h/8,(h-f)/7)\). We claim
\(H\ge6\beta^2\). If \(n\ge h/3\), the bounds for \(2C+M\) give
\[
 H\ge (4t+\ell)t'+(t+2\ell+h)\ell'+h\ell
   \ge (4h/3-3\ell)_+ n'+h\ell\ge 4h^2/27 .
\]
Use \(n'\ge h/9\) for the last step. This suffices since
\(\beta\le h/7\). The same holds for \(n'\ge h/3\).

Otherwise every marked run in U starting with S has a second
partner. A second S contributes to \(E_U\) for every first-reading
run of length at least two, hence at least \(tr\) times. A second
L contributes to \(M\) at least \((s-2n)r\ge tr\) times. None of
these comparisons was counted at rank one. This adds \(tt'\)
after normalization. Thus
\[
 H\ge 6tt'+2\ell\ell'+2\ell t'+\ell't+h(\ell+\ell').
\]
By (8), \(t\ge\beta-9\ell/7\) and likewise for \(t'\). As before
truncate \(\ell,\ell'\) at \(7\beta/9\) and substitute the resulting
nonnegative lower bounds for \(t,t'\). Since \(h\ge7\beta\), the
constant term \(6\beta^2\) has only nonnegative corrections.
This proves the claim.

From \(f\le2h-z\) we have \(\beta\ge\max(h/8,(z-h)/7)\). Subtract
\((1+w+d-h)D_*\) from six times the square of this last maximum.
The minimum occurs at \(h=8z/15\). Right of that point the expression
increases. Left of it the derivative is
\(-12(z-h)/49+D_*<0\) by \(z>2.64\) and (5).

## Closing the inequalities

In (7), the size-five row can use \(h\ge z/2\). The size-four row
uses the minimum just proved. Therefore simultaneous failure implies
\[
 c z^2 - (1+w+d-(1-u)z)D_*-4(w+1)/r\le0 ,
\]
where \((c,u)\) is \((271/7616,1/2)\) or \((2/75,7/15)\), respectively.
The left side increases with both \(T,d\) in the ranges above.
Indeed \(1+w+d-(1-u)z\ge 1+uw>2.38\), \(c<0.036\) and \(z<3.79\).
The derivative in \(T\) is at least
\(2.38(7/24)-2(0.036)(3.79)-0.16>0\).
For \(d\) it is at least
\(2.38(8/3)-4(0.036)(3.79)-3(0.16)>0\).
Moving towards \(T=d=0\) preserves \(0\le D_*<0.16\).

Set both to zero, multiply by \(w\), and reduce \(r\) to the
minimum \(r_0\) in the applicable row. The resulting lower bound is
\[
 c w^3-\tfrac43(1+uw)
 \left(\tfrac9{32}+\tfrac{27}{r_0}-2(w-27/8)^2\right)
 -4w(w+1)/r_0 .
\]
This cubic is strictly positive. To check by expansion, put
\(v=w-53/16\) in the first row and \(v=w-133/40\) in the second.
In each case \(|v|<1/2\). The constant exceeds \(0.003\), the
linear coefficient has magnitude less than \(0.021\), the quadratic
coefficient exceeds six and the cubic coefficient is between zero
and two. Thus \(0.003-0.021|v|+5v^2>0\) is a lower bound.
[audit_slide_bounds.py](audit_slide_bounds.py) checks these
inequalities with rational arithmetic. This contradicts (7) and
proves the theorem.

## Replay and limits

See [the handoff](STATUS.md) for commands. [audit_run_slides.py](audit_run_slides.py)
reconstructs individual cuts, checks their two-drawing bounds,
recounts nonconsecutive edges from coordinates, and checks the
marked-run inequalities on actual selections. The two large fixtures
use a single physical reflection apiece and the all-shifts S77
certificate. They avoid a full optimization at those sizes.

The hard cases left by this argument include Y runs of size two.
A single S can then start and finish an entire marked run. The
additional comparison at rank two is unavailable and the directed
inequality (2) can fail at one gap. For example, take nine short
X gaps and one short Y gap. Then \(F=3,\ E=9,\ D_x=16\), so
\(4E=36<48=3D_xq\). The unrestricted solver can do better than
the separate lower bounds used here.

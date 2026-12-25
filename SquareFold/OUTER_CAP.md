# A contact inside the opening cap

**S92.** Use a finite linear HP word, the four-neighbor square lattice
and free ends. The fold is an injective unit-step walk and its score
counts only nonconsecutive adjacent H pairs. Let \(m\le M\) be
the H counts by index parity.

**Theorem.** [solve.best](solve.py) achieves
\[
 V\ge0.34601\,\mathrm{OPT}-
 \begin{cases}
 49/40 & m<32,\\
 11/10 & m\ge32.
 \end{cases}
\]
It gives the following multiplicative guarantees without subtraction
and with arbitrary HH.

* \(47/140\) of optimum for \(m\ge42\).
* \(17/50\) of optimum for \(m\ge81\).
* \(3/8\) of optimum for \(M\ge\lceil1227m/1000\rceil+8\),
  relaxed to \(M\ge\lceil1227m/1000\rceil+7\) for \(m\ge27\).

The larger-size guarantees in [S91](MATCHED_EDGES.md) continue to
hold. The unrestricted three-eighths problem remains open.

## A cap credit valid for all three openings

Take the two symmetric readings of S91. In either one call the
X reading forward, so the Y reading is backward. Write \(i,j\)
for the first sites of the opening X and Y units. The outside
arc has odd length \(D=(i-j)\bmod n\) on the even padded circle
of length \(n\). If both first sites are marked and \(D\ge5\),
credit **one actual contact** in addition to the S91 score of
the list. Its endpoints are \(i-1,j+1\).

Indeed the two sites are H by the definition of the marks. Both
are inside the opening arc, outside every arm move and the closing
cap. The two distances around the circle between them are \(D-2\)
and \(n-D+2\), each at least three. They are therefore nonconsecutive
also in the linear word after removing the padding.

Here are the coordinate checks in [the drawing routine](bilateral.py).
Translate and reflect to put the opening center at \((0,0)\).
Write \(D=2a+1\), \(a\ge2\).

* A single opening uses the lower U with first partner at \((1,0)\).
  The two neighbors inside it are \((0,-1),(1,-1)\).
* A vertical double opening uses the very same U up to the first
  partner and then turns above it. The two neighbors are unchanged.
* A horizontal double opening goes left to \((-a,0)\), down to
  \((-a,-1)\) and right to the first partner \((0,-1)\) before
  continuing to its mate. The two interior neighbors are now
  \((-1,0),(-1,-1)\).

These are all adjacent pairs, disjoint from all previously claimed
edges. Either arm may supply the center. The implementation leaves
the scheduler's required charge unchanged and increases the score
used to compare the plans by one. This distinction allows it to
use the same proof of the drawing lemma. All scores below count
this credit in **two half contacts**.

## Improving the constant from 28 to 21

Keep the [types and counts of S91](MATCHED_EDGES.md#1-the-symmetric-estimate).
In one orientation let \(q\) be its number of directed HH edges
between the selections. Let \(r,s\) count marked units, \(l=q-r\)
and \(m'=q-s\) the units with both sites marked, and
\(v=2r-q,\ w=2s-q\) the units with one mark. Write \(c,d\)
for the type 5 counts and \(e,h\) for the type 6 counts on X
and Y respectively. Recall
\[
 c+e\le v,\qquad d+h\le w,\qquad c+d+h\le s,\quad c+d+e\le r .
\]

Let \(G\) be the total extra half contacts over the product cuts,
including the new credit. We prove
\[
\begin{aligned}
G\ \ge{}&
 (rs-ch-de-r-s-\min(r-c,s-d))_+\\
 &+(lm'-2\min(l,m'))_+ + c(c-1)+d(d-1).                         \tag{1}
\end{aligned}
\]

**First credit.** Count one for every compatible marked pair,
excluding every opening and every overlap. There are at most
\(r+s\) such openings by the cyclic order argument in S91. Type 5
is a double with its internal step **unmarked**. An overlap needs
the other selection at the middle site of every involved double,
so no type 5 can overlap. This leaves at most \(\min(r-c,s-d)\)
overlaps of marked units.

**Second credit for two fully marked units.** Each such pair can
use one more half contact at a nonopening. At an opening with
\(D\ge5\) use one of the two half contacts in the new cap credit.
There are at most \(\min(l,m')\) overlaps. Also at most
\(\min(l,m')\) pairs in this product can open with \(D=1,3\).
For fixed \(i\) the candidate Y first sites are \(i-1,i-3\).
The Y double starting at \(i-1\) uses \(i-3\) too, so at most one
is possible. For fixed \(j\) the candidates \(j+1,j+3\) on X
give the same conclusion.

**Additional credits for type 5.** Each type 5 on X forces a
distinct type 3, 4 or 8 on Y by S91 (2). Pair the \(c\) type 5
units with the \(c\) forced units in the entire product. All these
pairs earn two half contacts after opening, since a type 8 may
use its type 4 mark. Count the second one here. At an opening
with \(D\ge5\) again use one half contact inside the cap. There
are no overlaps. Distance three is impossible here. It would put
a selected Y at \(i-1=j+2\), by the mark at the first X, whereas
the Y unit at \(j\) has a long incoming gap in the backward reading.
Distance one eliminates at most \(c\) pairs. The same argument
with exchanged arms gives \(d(d-1)\). These two products are
disjoint from each other and from the two-fully-marked product.
This proves (1).

The uniqueness argument for short openings on **two doubles**
does not extend to every marked pair. A singleton at \(i-1\)
can be followed in its own reading by a double starting at \(i-3\).
Only the three indicated products need a short-opening count.

Now we have
\[
                              G\ge4q-21.                           \tag{2}
\]
For \(q\le5\) use zero. For \(q\ge12\) use S91's
\(7q^2/16-3q\), which exceeds or equals \(4q-21\) by
\(7(q-4)(q-12)/16\). For the other six values the minimum of
the right side of (1) under the displayed count constraints is

| \(q\) | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum | 3 | 7 | 12 | 18 | 24 | 33 |

To reproduce the table take \(\lceil q/2\rceil\le s\le r\le q\)
by symmetry. Take \(0\le c\le\min(v,s)\) and
\(0\le d\le\min(w,r-c,s-c)\). Substitute the largest possible
\(e=\min(v-c,r-c-d),\ h=\min(w-d,s-c-d)\). This gives the
[first check](check_outer_cap.py). The [replay](replay_outer_cap.py)
lists the counts of both marks, only type 5, only type 6 and
all other singly marked units independently on each arm and
filters by the incidence constraints. It visits 1,434, 2,785,
5,114, 8,810, 14,590 and 23,126 configurations respectively.

As in S91 put \(u=q_1+q_2\), let \(N,L\) be the two selected
H counts and \(a,b\) their unit counts. Each direction pays at
most \(2u\) half contacts for dropped pairs and covalent caps.
Averaging (2) over the readings repays at least \(2u-21\).
Consequently
\[
               2(a+b)V\ge NL+2ab-(a+b)-21 .                      \tag{3}
\]

## A second directional estimate using spaced centers

Let \(K\) be the fixed S88 set of alternate X sites per cluster,
and \(p\) the total number of selected HH edges incident to \(K\).
In the given orientation let \(j\) count those among the \(q\)
directed edges. Set
\[
       R=(q-u+p)_+,\qquad S=\max(j,\lceil q/2\rceil).
\]
At least \(R\) X units have long marked entry. Indeed, if the
incoming advance to the marked X site is two, its intervening Y
lies between two neighboring X sites of one cluster. Exactly one
belongs to \(K\), so this Y uses up an edge outside \(K\).
Distinct such Y's use distinct edges. At most \(u-p\) directed
edges can therefore lack long X entry.

The opposite arm has at least \(S\) marked units. Each unit
contains at most two marked sites and the \(j\) neighbors of
centers belong to distinct units by spacing. Each of these \(R\)
long entries faces all \(S\) marked units compatibly. Apply the
ordinary S91 exception counts just to those two sets. Thus
\[
 G\ge g(q,j)=\max\left(0,4q-21,
      \left\lceil7q^2/16-3q\right\rceil,\ RS-R-S-\min(R,S)\right).
                                                                    \tag{4}
\]

## Finite comparison and implementation

Use [S91, Section 3](MATCHED_EDGES.md#3-finite-arithmetic) with
the new ordinary claims up to \(m=83\). For the surplus assertion
only \(27\le m\le66\) is new. Keep \(n=\lceil1227m/1000\rceil+7\)
majority H's in that range. The actual selection rule is in
[matched_edges.py](matched_edges.py). For all other sizes use
S16 or S91, since the new cap credit never decreases the lower
bound and the selections then agree.

For clarity, to reproduce the calculation let \(t\) be one less
than the ceiling of the required score using \(U=2m+1+[M>m]\)
in the ordinary case, or \(\lfloor(3m+2)/4\rfloor\) in surplus.
Use the notation \(J,D,Q,B(p)\) of S91. Under \(V\le t\) impose
\(J\le21\) from (3) and the first three comparisons of S91 (4),
including the bounds on incidences. Only 18 incidence choices
survive. In every such case verify
\[
 2J + \min_{q,j}\{g(q,j)+g(u-q,p-j)\}>4u ,
\]
contrary to (4) and the symmetric product sum. The minimum is
over \(0\le q\le u,\ \max(0,p+q-u)\le j\le\min(q,p)\).
No estimate on the numbers of flagged runs is needed.

The first program tests 113,380 unit inventories and loops over
the smaller directional count \(q\). The second visits 135,567
inventories in double counts, uses no root formula and distributes
the \(p\) center edges and \(u-p\) other edges independently.
Both recover the same 18 residual incidence choices by count.

[The physical audit](audit_outer_cap.py) checks 1,152 explicit
opening shapes in both directions, 8,616 ordered selections and
48,676 cuts. It finds 10,273 cap credits and 579 selections where
the general short-opening uniqueness assertion would be unsafe.
It verifies the restricted counts used above. Together with the
boundary examples it checks 23,742 walks and counts 114,565
physical contacts. The combined solver passed the exact comparison
on all 65,520 words of lengths 4 through 15. The smallest observed
positive-optimum ratio was one half. The computer-assisted proof
awaits external review and formal verification.

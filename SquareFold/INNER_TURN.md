# Keeping the first sites at an overlapping turn

**S94.** A finite linear HP word folds as an injective unit-step walk
in the four-neighbor square lattice with free ends. The score counts
adjacent H pairs at nonconsecutive indices. Let \(m\le M\) be the H
counts at the two index parities and \(V\) the score of the polynomial
algorithm [solve.best](solve.py).

**Theorem.** For every word, including those with consecutive H's,
\[
                 V\ \ge\ 0.34622\,\mathrm{OPT}-1.081 .
\]
In particular the exception at \(m=21\) in [S93](PRIOR_DOUBLE.md)
is removed. The following ratios hold **without any subtraction**.

| Sufficient condition | Fraction of optimum |
|---|---:|
| \(m\ge39\) | \(47/140\) |
| \(m\ge80\) | \(34\%\) |
| \(m\ge158\) | \(34.3\%\) |
| \(m\ge429\) | \(34.5\%\) |
| \(m\ge1658\) | \(34.59\%\) |
| \(m\ge2369\) | \(34.6\%\) |
| \(m\ge26775\) | \(34.62\%\) |
| \(M\ge\lceil1.227m\rceil+7\) | \(3/8\) |

[S16](UNIVERSAL.md) gives three eighths through \(m=16\).
[S93](PRIOR_DOUBLE.md) gives it for \(m\ge512\) and
\(M\ge\lceil1.223m\rceil+9\). [S83](SWING.md) gives \(34.5\%\)
without HH. For a uniform improvement over one third it thus
suffices to handle words with HH and \(17\le m\le38\). The
three-eighths goal remains open, even at unbounded size.

## 1. One extra terminal move

Keep [S91's two symmetric readings](MATCHED_EDGES.md#1-the-symmetric-estimate)
and [S92's opening credit](OUTER_CAP.md). We recall the conventions.
Pad the word with four or five P's to an even circle. Select H's
on the two parities X and Y, with counts \(N,L\). Read X forward
and Y backward, or reverse both. In each reading, group maximal
clusters at index spacing two into doubles with a singleton **first**
when the cluster size is odd. There are \(a,b\) units and \(x=N-a\),
\(y=L-b\) doubles on X,Y. All original sites are drawn.

Call the X direction forward. A selected edge from Y at position
\(p-1\) to X at \(p\) marks both sites. Let \(q\) be the number of
these directed backbone edges. The two \(q\)'s sum to \(u\), the
number of selected backbone HH edges. A site is first or second
in its unit. Its incoming advance on its arm is short at distance
two and long at any even distance at least four.

Take the first sites as representatives. At every cut of their cyclic
list match the X representatives in the next \(b\) places with the Y
representatives in the complement in reverse order. Every unit pair
occurs once. Its basic price in half contacts is \(2+|X||Y|\), where
the two lengths are unit lengths. The sum is \(NL+2ab\).
Each drawing realizes at least the floor of half its charge, less
one per unit-length cap. Count S92's opening contact as two additional
half contacts outside the drawing recursion.

For a pair with first sites \(p,t\) let the inward distance be
\(D=(t-p)\bmod n\), with \(n\) the padded length. An overlap occurs
if \(D\) is at most the sum of the extensions, two per double.
Only the last match can overlap. Earlier work deleted this match.
We may instead keep just its first sites, allowing even **short**
incoming advances to these two final singletons. We retain the old
alternative too.

**Terminal lemma.** After any nonempty prefix of the S91 drawing
lemma, charge three half contacts on the two terminal first sites.
Charge four if either has a marked long entry or both have marked
entries. This preserves the same floor guarantee.

**Certificate.** Use the S91 label alphabet, opening rules, balances
and transitions without modification through the prefix. At the
final step append just one advance on each side. A weak entry may
ignore a mark. Each of the following lower bounds is tested by
subtracting the indicated price, closing under the physical moves
and checking that some balance is at least \(-1\). Write \(L,S\)
for long and short incoming gaps and a bar for an H immediately
before the destination.

| Entry | \(L\) | \(S\) | \(\bar L\) | \(\bar S\) |
|---|---:|---:|---:|---:|
| \(L\) | 3 | 3 | 4 | 3 |
| \(S\) | 3 | 3 | 4 | 3 |
| \(\bar L\) | 4 | 4 | 4 | 4 |
| \(\bar S\) | 3 | 3 | 4 | 4 |

The [forward induction](check_inner_turn.py) checks the solver's
actual requests, including some weaker charges, from 849 nonroot
states. It tests 32,266 prefix transitions and 20,376 terminal ones.
The [independent replay](replay_inner_turn.py) checks all sixteen
entries from each of 587 nonroot states, covering 22,310 prefix and
9,392 final transitions in signed gap coordinates. The replay proves
the full table. The forward test suffices for the implementation.
The covering order on states is preserved by appending the same
final advances, exactly as in S91. No continuation after the test
is required. Any pending advances are included in the closing arc.

Here is the credit over the S91 accounting. In an overlap with
\(D=1\) we have either a marked singleton against an internally
marked double, or two fully marked doubles. In the first case the
singleton has a marked long entry. In the second both first sites
are marked. Charge four, subtract two for the new covalent inner
cap and retain **two**. With \(D=3\) both units are doubles and
both second sites are marked. The new closing arc has length three.
Retain **four** if both doubles are fully marked, **three** otherwise.
In particular every overlap supplies at least the usual S91 marked
bonus. The assertion concerns the total drawing score and does not
prescribe the exact pair used to realize a contact.

If a cut consists solely of an overlap, use the same net credit
directly in the upper comparison \(V\le t_0\) below. Its value after
division is at most two. All comparisons using it have \(t_0\ge2\).
Equivalently one may take the maximum of two and the best plan value
when forming the upper comparison. No terminal request is made at
the root. Empty cuts contribute zero.

Let \(G\) sum the net credits just specified, S91 bonuses on
noninitial nonoverlapping pairs and the S92 opening credits on
ordinary openings. For either reading the resulting inequality is
\[
  2(a+b)V\ \ge\ NL+2ab-(a+b)-2u+G.                         \tag{1}
\]
Here and below one can use \(\max(2,V)\) for the single-match
convention. Indeed an overlap has respectively two or three
backbone edges between the units, paying its full original price
of four or six. Its new inner cap has already been deducted from
the credit. Every other unit cap uses an edge of its own pair.
S91 proves disjointness of these charges. Rounding costs at most
\(a+b\).

We immediately have
\[
                         G\ge 7q^2/16-2q.                   \tag{2}
\]
Use S91's gross lower bound \(7q^2/16\) from one credit per
compatible pair and a second on two fully marked units. All
overlaps now pay these credits. If the numbers of marked units
are \(r,s\), at most \(r+s\) first credits are lost at openings
by the cyclic argument in S91, and at most \((q-r)+(q-s)\)
second credits by the same argument on fully marked units.
This proves (2).

## 2. How the two marks constrain each other

A sharper estimate for small \(q\) is
\[
                          G\ge 4q-11 .                       \tag{3}
\]
Averaging over readings cancels \(2u\) in (1) at a cost of at
most **11** half contacts, down from 21 in S92. We give all
details of the count, since charging arbitrary losses at both
ends of a list would miss this improvement.

Classify the marked units on the two arms as follows.

| Marks and entry | S91 types | X count | Y count |
|---|---|---:|---:|
| Both sites marked | 8, 9 | \(f\) | \(g\) |
| First only, short | 5 | \(c\) | \(d\) |
| Second only | 6, 7 | \(i\) | \(j\) |
| First only, long, including singletons | 3, 4 | \(A\) | \(B\) |

Thus \(2f+c+i+A=2g+d+j+B=q\). The marked unit counts are
\(r=q-f,\ s=q-g\), of which \(t=r-i,\ w=s-j\) have a marked
first site. Let \(z\) count directed edges between two second
sites. The table of edge counts according to the two sites is

| X endpoint | Y first | Y second |
|---|---:|---:|
| First | \(e=q-f-i-g-j+z\) | \(g+j-z\) |
| Second | \(f+i-z\) | \(z\) |

Every second-second edge gives an overlap at inward distance
three. Indeed if its X site is \(p\), the first sites are \(p-2\)
and \(p+1\). A mixed edge gives an overlap at inward distance
one. If both units are doubles the two mixed edges of that overlap
are paired and the units are fully marked. Denote their number of
**pairs** by \(h\). Every remaining mixed edge uses a singleton on
its first-site side. All these implications reverse by inspection
of the two distances. The overlap pairs share no unit, since the
opposite unit contains the site one step inward from the first
site in either case. Consequently
\[
\begin{gathered}
 0\le z\le\min(f+i,g+j),\qquad
 0\le h\le\min(f,g,g+j-z,f+i-z),\\
 g+j-z-h\le A,\qquad f+i-z-h\le B.
\end{gathered}                                                 \tag{4}
\]

Each type 5 first mark forces a first mark of long entry on the
other side. For X starting at \(p\) the Y site \(p-1\) is selected
and \(p+1\) is absent since the second X is unmarked. Exchange
arms for the converse count. These are distinct first-first edges,
so \(e\ge c+d\). At least \(n_X=(d-A)_+\) fully marked X units
and \(n_Y=(c-B)_+\) fully marked Y units have long entry.

**First-marked products.** Before exceptions all \(tw\) pairs
receive one credit. A second is available on at least
\[
             F=fg+Aw+(f+c)B+n_Xd+cn_Y
\]
of them. These are disjoint products, by the S91 bonus rules.
The S92 cap pays both credits at openings of outside distance at
least five. Distance one loses at most \(e\) pairs. For outside
distance three the first X at \(p\) and first Y at \(p-3\) require
selected Y at \(p-1\) and X at \(p-2\) from their marks. Both
entries are short, and neither can be a singleton. Such pairs lose
at most
\[
             S=\min(f+c-n_X,g+d-n_Y,t+c-e,w+d-e)             \tag{5}
\]
first credits and at most \(\min(S,f-n_X,g-n_Y)\) seconds.

For the last two bounds in (5), count **all** distance-one
first-first edges as well as the distance-three exceptions.
Each first-marked X can contribute at most once at each distance.
To contribute at both, Y at \(p-1\) and \(p-3\) must both be
first sites, so the former is a singleton. Therefore Y at \(p+1\)
is absent. The X unit has short entry and unmarked second site,
hence type 5. The total on X is at most \(t+c\), and similarly
\(w+d\) on Y. This proves (5).

There is one useful refinement. If \(h=f=g>0\) and
\(A=B=c=d=0\), replace \(S\) by \(\min(S,h-1)\). All first-marked
units come in overlap pairs with representatives \(p,p+1\).
For an outside distance-three exception at \(p\) another such
pair must start at \(p-4\). The earliest pair in the linear word
cannot have this predecessor, since the padding prevents a wrap.

**Pairs with a second-only mark.** Reserve one credit on each
pair with a second-only unit and another marked unit, omitting all
pairs of second-only against type 5. This leaves
\[
              R=i(g+B)+j(f+A)+ij .
\]
The following quantities count compulsory overlap contributions.
\[
        I=(i-z)_++(j-z)_+,\qquad Z=(z-\min(f,g)+h)_+ .
\]
At least \(I\) second-only units meet singletons in overlaps,
since at most \(z\) on each side use second-second edges. These
give two credits each. At least \(Z\) of the \(z\) distance-three
overlaps have a second-only unit, since \(h\) fully marked units
per arm were already used. Each distance-three overlap allows
two extra credits on top of our count. Indeed we counted at most
one there if a second-only unit occurs, and at most two otherwise.

Combining the contributions gives
\[
\begin{split}
 G\ \ge\ &2z+I+\big(F-e-\min(S,f-n_X,g-n_Y)\big)_+\\
 &+\max\{rs-cj-di-r-s,\quad tw-e-S+\max(I+Z,R-r-s)\}.        \tag{6}
\end{split}
\]
The two alternatives count first credits. One charges at most
\(r+s\) openings across the entire marked product. The other
uses (5) on first-marked pairs, then either the compulsory
overlaps or at most \(r+s\) losses on the remaining \(R\) pairs.
The \(I\) outside the maximum pays only their **second** credit.
This separation avoids counting any overlap twice at the same
credit level.

For \(q\ge15\), (2) implies (3). For \(0\le q\le14\), minimize
(6) over nonnegative integer class counts of total mark count
\(q\) on each side and (4) with \(e\ge c+d\). The minima are

| \(q\) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound | 0 | 0 | 2 | 3 | 6 | 9 | 13 | 17 | 24 | 30 | 39 | 47 | 58 | 68 | 81 |

The [first program](check_inner_counts.py) loops over unit classes
first and uses exchange symmetry, retaining 311,616 profiles.
The [replay](replay_inner_counts.py) first splits the \(q\) edges
into \(2h\) paired mixed edges, \(z\) second-second edges, unpaired
mixed edges in each direction and \(e\) first-first edges. It
recovers the unit classes afterward and visits 616,994 ordered
profiles. Both prove (3). We will also use the same minimum with
the two additional inequalities \(f+c+i\le x,\ s\ge v\), writing
\(g(q,x,v)\) for its maximum with the ceiling of (2). For \(q>14\)
use just that ceiling.

## 3. Finite comparison

Put \(U=2m+1+[M>m]\). It bounds optimum because a contact uses
one H on each parity, with capacity two per H and one extra for
each free end. When the counts tie, one parity has at most one
extra. In the ordinary comparison select the first \(m\) minority
H's and the first \(m+[M>m]\) majority H's. For surplus select
\(\lceil1.227m\rceil+7\) majority H's, using the S93 alternative
at \(m\ge512\) when applicable. Three eighths in surplus suffices
for all the other claims against optimum.

For \(17\le m<288\), let \(t_0\) be one less than the ceiling
of \(0.34622U-1.081\), taking the maximum with
\(\lceil47U/140\rceil-1\) for \(m\ge39\). Skip cases where
[S92](OUTER_CAP.md) already gives a score above \(t_0\) on the
ordinary selection by its additive inequality against \(U\).
There are 52 remaining choices of \(m,U\). For the new surplus
range \(17\le m\le26\), use \(t_0=\lfloor(3m+2)/4\rfloor\).
The remaining sizes in the surplus claim follow from S16, S92
and S93. In particular for \(m\ge512\) the S93 majority threshold
is at most the new one.

Suppose the comparison fails, so \(V\le t_0\). Use \(a\ge b\),
\(k=2b-L\), and the spaced set of \(a\) centers obtained by taking
alternate X sites starting at the first of each cluster in the
original forward order. Let \(p\) count incident selected HH edges.
Set
\[
 \begin{aligned}
 J&=NL+2ab-(2t_0+1)(a+b), & K&=2u-J,\\
 D&=2a(L+2b)-4b^2-2a-4at_0, & Q&=2aL-2b^2+k^2-2at_0 .
 \end{aligned}
\]
Equations (1) to (3) give
\[
     J\le11,\qquad 7u^2\le64(K+u),\qquad G\le K
                 \quad\text{in each orientation}.             \tag{7}
\]
For the middle bound average (2) and use \(q_1^2+q_2^2\ge u^2/2\).
All inventories passing \(J\le11\) in the finite tests have \(a>b\).
Keep [S91's comparisons (4)](MATCHED_EDGES.md#3-finite-arithmetic)
\[
 \begin{gathered}
 \max(0,u-2x,\lceil D/4\rceil,\lceil Q/2\rceil)\le p\le\min(u,L),
 \qquad u\le N+2y,\\
 H(\lfloor p/2\rfloor)+H(\lceil p/2\rceil)\le K,\qquad
 H(v)=(v-x)_+(v-3)_+ .
 \end{gathered}
\]
In one reading let \(v\) count the directed edges incident to
the spaced set. Their Y endpoints are at least four apart and
thus in separate units. The class count \(f+c+i\) is at most
the number \(x\) of X doubles. Necessary conditions are therefore
\[
 \begin{gathered}
 0\le q\le u,\qquad \max(0,p+q-u)\le v\le\min(p,q),\\
          \max\{g(q,x,v),g(u-q,x,p-v)\}\le K .                 \tag{8}
 \end{gathered}
\]
In the first check it suffices to use the least possible \(p\).
Reducing \(p\) can only weaken the \(H\) test and the two lower
bounds on the numbers of marked Y units, by distributing the
reduction across \(v,p-v\).

Finally let \(I_1,I_2\) be the two [S93 flag counts](PRIOR_DOUBLE.md#1-directed-score).
They lie between zero and \(\min(a-b,b)\) and sum to at most \(u\).
Each \(I_v(I_v-3)\le K\), since every old credited pair still
receives its credit in the same orientation. Put
\(R_v=(x-k-I_v)_+\) and \(L_v=(k-I_v)_+\). S93 (1) requires
\[
 D+L_1L_2+I_1I_2+\min(2R_1R_2,yR_1/2,yR_2/2)\le4u+2x .
\]
These conditions are inconsistent. The first check loops over
\(a,b\), finds 335,371 ordinary inventories and 2,114 surplus ones,
and uses a quadratic upper bound on \(u\) from (7). Only nine
ordinary choices survive to the final conditional comparison (8).
The replay loops over both double counts, tests 406,287 ordinary
and 2,060 surplus inventories and enumerates \(u\) directly.
For (8) it maximizes the allowable Y count in each direction
separately and tests the sum against \(p\). It applies the filters
in a different order. Both checks finish with zero unresolved cases.

## 4. Unbounded sizes

For \(m\ge288\) follow [S93, Sections 3 and 4](PRIOR_DOUBLE.md#3-sizes-and-targets)
with two substitutions. First replace the ordinary normalized
target by \(T=0.34622(N+L+z)-1.081z\), where here \(z=1/m\)
and \(N,L\) are normalized. Then \(t=2T+z\le1.386\), since
\(N+L\le2+z\). This is enough for the preliminary split in S93,
as \(2NL-t^2-42z^2>0\). Second, in unnormalized units summing
(2) gives
\[
                     G_1+G_2\ge7u^2/32-2u .
\]
The S93 flag bounds on this sum still hold by preservation of all
S91 credits. In the mixture with \(\lambda=85z\), (7) **of S93**
therefore uses \((4+2\lambda)E+4D\) in the squared term. All other
terms, domains and sign arguments are unchanged. In particular
\(D>0\) still implies \(0\le k\le9/16\) in the remaining region.

The [integer coefficient check](check_prior_counts.py) and the
[independent determinant replay](replay_prior_counts.py) have an
optional `inner=True` setting for these substitutions, called by the two
S94 count scripts. The numbers of boxes tested in the product and
linear branches are as follows.

| \(N,L\) | Coefficient check | Determinant replay |
|---|---:|---:|
| \(1,1\) | 33 / 17 | 27 / 9 |
| \(1+z,1\) | 49 / 17 | 39 / 13 |
| \(1,1+z\) | 29 / 13 | 27 / 9 |

All boxes close. This proves the additive statement against \(U\)
in the ordinary comparison. The multiplicative thresholds follow
by checking \(\lceil0.34622U-1.081\rceil\ge rU\) from the specified
size through \(U\ge1.081/(0.34622-r)\), after which rounding is
unnecessary. The \(47/140\) threshold also uses Section 3.

## 5. Implementation and validation

[The solver](matched_edges.py) evaluates both the previous plan and
the truncated alternative on overlapping cuts with at least two
matches. It schedules the winning list with the original physical
moves and retains the fixed-center comparisons through \(m=287\).
Each extra plan costs linear time per cut. The algorithm remains
polynomial in the word length. As before, an earlier return after
proving \(3/8\) against an upper bound is sufficient.

[The physical audit](audit_inner_turn.py) reconstructs labels and
incidences from indices. It checks the credit inequality, overlap
costs and short-opening restrictions on 8,776 oriented selections
and 54,482 nonempty cuts. It finds 9,299 distance-one and 4,127
distance-three overlaps. Of these, 2,446 are single-match cases.
The other 10,980 **all** increase the guaranteed cut value. This
is a comparison with the deleted last match in the same cut.
It does not imply an improvement of the overall maximum in every
word. The audit checks 23,446 injective walks and recounts 103,038
physical contacts. The combined solver also passed all 65,520
exact comparisons of lengths four through fifteen, with smallest
observed positive-optimum ratio one half.

Run the following from the SquareFold directory with assertions
enabled. The last command uses the existing exact tables generated
by `exact.cpp`.

```sh
python3 check_inner_turn.py
python3 replay_inner_turn.py
python3 check_inner_counts.py
python3 replay_inner_counts.py
python3 audit_inner_turn.py
python3 check_small.py 15
```

This is a computer-assisted proof with independent implementations
of the checks. External mathematical review and formal verification
remain pending.

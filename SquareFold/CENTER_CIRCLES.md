# Twenty-five seventy-thirds by matching isolated centers

**S128 theorem.** For every finite linear HP string on the ordinary
four-neighbor square lattice, [solve.best](solve.py) produces an
injective unit-step fold with free ends whose score satisfies
\[
                    V\ge\frac{25}{73}\operatorname{OPT}.
\]
Only nonconsecutive adjacent H pairs score. This is **34.246575…%
without additive loss**, an improvement of \(1/2774\) over
[13/38](LIFT.md). The proof is computer-assisted. The unrestricted
three-eighths problem remains open.

The new argument handles the jump from 26 to 27 contacts at an
upper bound of 76. Choose isolated H sites of one parity, spaced
at least four apart. Read these sites together with the opposite
units in circular order. At 19 of each, only two orders up to
rotation can miss the required matching. In each exceptional order,
at least five places either admit an extra site or certify different
runs of isolated sites. This gives a restriction on the run counts
even though the original HP string may have arbitrary length.

## 1. Reduction and algorithm

Write \(v=\operatorname{OPT}\), let \(m\le M\) be the H counts
by index parity and put \(n=m+[M>m]\), \(U=m+n+1\). Every contact
uses one site of each parity. The two available sides per H and
one extra per H end imply \(v\le U\). With tied counts some parity
has at most one H end.

Through \(v=53\) use [S110](PREFIX_SHARDS.md). Otherwise \(m\ge26\).
By [S127](LIFT.md), S110 and [S99](SHORT_RUNS.md), unless three
eighths is already attained, the previous guarantee is
\[
 B(U,v)=\max\left\{20,\ \left\lceil13v/38\right\rceil,\
  \left\lfloor(9U-1)/26\right\rfloor,\
  \left\lceil(34622U-105332)/100000\right\rceil\right\}.
\]
The last term suffices at \(U\ge300\) by substitution and slope.
For \(54\le v\le U<300\), retain \(73B(U,v)<25v\).
The following are all remaining capacities, with the required
scores \(t+1=\lceil25U/73\rceil\).

| Capacities | Scores in order |
|---|---|
| 76, 77, 78 | 27, 27, 27 |
| 111, 112, 114, 115 | 39, 39, 40, 40 |
| 149, 150, 152, 153 | 52, 52, 53, 53 |
| 184, 187, 190 | 64, 65, 66 |
| 222, 225, 228 | 77, 78, 79 |
| 257, 260 | 89, 90 |

An independent enumeration uses \(9/26-1/272>25/73\). Below
272, a failing score \(s\) must be between 20 and 93. Require
\(25\min(U,\lfloor38s/13\rfloor)>73s\), \(9U\le26(s+1)\) and
\(34622U\le100000s+105332\). The largest \(s+1\) at each capacity
recovers the table.

Use the old proof only outside this table. At a listed capacity the
[solver step](concentration.py) may exit on reaching the fraction
against the degree upper bound. Otherwise it uses the first \(m,n\)
H sites of the respective parities, masking the rest as P without
removing positions. Use the same polynomial constructions as
[S127 Section 2](LIFT.md), including the [S83](SWING.md) nested
matching and all the marked, inserted and directed comparisons.
Stop on reaching \(t+1\). Restoring H sites cannot lower the score.
Prove the table directly even at 77, without any test on a closed
cycle. None of the finite proof enumerations is run by the solver.

## 2. Counting the available centers

Keep [S127 Section 3](LIFT.md)'s notation and comparisons for every
row. On the padded even circle split each parity at gaps greater
than two into clusters and group each cluster into doubles with a
first singleton if odd. Name the colors X,Y with site counts \(N,L\)
so their unit counts satisfy \(a=N-x\ge b=L-y\), where \(x,y\)
count doubles. Let \(k=L-2y\). Isolated means having no H neighbor
in the selected linear string. A run is a maximal consecutive part
of one parity in the circular list of selected H sites.

For clarity, here is where we add restrictions at \(U=76\) only.
Then \(\{N,L\}=\{37,38\}\), \(a\ge b\ge19\) and \(t=26\).
Let \(E,F\) be the **lower bounds** on isolated X,Y totals from
a pair of directional profiles in S127. Take every other X from
the start of each spacing-two cluster in forward order as a fixed
set of \(a\) centers. These have circular spacing at least four.
Let \(q_i\) and \(v_i\) be the directed HH count and upper bound on
incidences with the fixed centers in reading \(i\). Put
\[
             D=\max_i(q_i-v_i),\qquad d=x-D,\qquad T=E-d.
\]
Each edge missed by these centers uses a distinct omitted X in a
given reading. These sites are nonisolated. Thus \(D\le x\), and
at most \(d\) isolated X sites are outside the centers, as in
[S108 (2)](BLOCKS.md). We have at least \(T\) isolated centers.

### A single run, using both kinds of opposite unit

Suppose one X run contains \(r\) isolated X sites. Group these
sites at distance two into \(j\) doubles and \(r-2j\) singletons,
leaving \(c=r-j\) units. Then \(j\le x\), and \(j\le d\) once
the detailed profiles are available. Each double uses a different
omitted isolated site. All opposite units are on the complementary
arc since no Y double can straddle an isolated X. The chosen sites
are nonconsecutive. Any equal numbers of whole units on the two
arcs can be matched in opposite orders by S83.

At \(c\ge18\), eighteen matches already give \(18\cdot3=54\)
half contacts. Otherwise match every X unit, choosing
\(p=\min(c,y)\) Y doubles and filling with singletons.
By the charges 3, 4 and 6 according as a match uses zero, one
or two doubles, the total is at least
\[
                 3c+j+p+(j+p-c)_+.                                 \tag{1}
\]
The last term counts forced double against double matches.
Require this to be at most 53. Maximize \(r\) over \(j\) to
bound a single X part. For a Y run interchange roles, using
\(j\le y\) and \(p=\min(c,x)\). Unlike a test using only opposite
doubles, (1) still works when fewer than 14 of them are available.

## 3. The circle of isolated centers and opposite units

Choose any number up to \(T\) of isolated centers, each an X token.
Take any Y units as Y tokens. Every token has its own interval in
the circle, since an isolated center cannot lie inside a Y double.
No two chosen sites are consecutive. Deleting whole Y units preserves
the cluster rule of S83. In a nested matching the used tokens read
\(i_1,\ldots,i_s,j_s,\ldots,j_1\) after some cut, with each pair
\(i_h,j_h\) of opposite colors. Each match earns four half contacts
against a Y double and three against a Y singleton.

**Finite circle lemma.** The following statements hold for arbitrary
binary circles, counting nested opposite pairs. Here the run counts
refer to the token circle alone.

| X tokens | Y tokens | Conclusion |
|---:|---:|---|
| 21 | 18 | At least 14 pairs |
| 20 | 19 | At least 14 pairs |
| 18 | 19 | At least 14 pairs or at most 8 runs of each color |
| 19 | 19 | At least 14 pairs or one of the two orders below up to rotation |

The two orders are
\[
             X^{13}Y^7(XY)^5XY^7,\qquad
             X^7(YX)^5YX^7Y^{13}.                                  \tag{2}
\]
Section 5 proves the finite claims. The first two rows exclude
failure when
\[
        (T\ge21,\ y\ge16)\quad\text{or}\quad(T\ge20,\ y\ge17),
                                                                         \tag{3}
\]
respectively. Choose the stated number of Y units, preferring
doubles. There are at most two singleton Y units in the selected
list, so 14 matches earn at least \(56-2=54\) half contacts.

For the remaining two rows take \(L=37,y=18\). Use **all** 19 Y
units. Just one is a singleton. At \(T=18\) a failure leaves at
most eight X runs among the 18 chosen centers and these Y units.
Two chosen centers are separated in the original H list by a Y
exactly when the intervening arc contains a Y token. This follows
from the use of every Y unit and the isolation of the centers.
Keep the chosen centers among \(E\) isolated X sites and add the
other \(d\) sites arbitrarily. If \(P\) counts the original X runs
represented by these \(E\) sites, then
\[
                               P\le8+d.                             \tag{4}
\]

### Replacing a Y unit

At \(T=19\), failure requires (2). In each circle count the gaps
between consecutive chosen X centers with exactly one Y unit
between them. There are five and six, respectively. If any site
of such a Y unit has an X neighbor in the selected word, that X
is strictly between the two centers because they are isolated.
Remove this whole Y unit and use the extra X. All its Y neighbors
have been removed. Do the following according to spacing.

* If the extra X is at least four steps from both centers, put
  another X singleton in place of the deleted unit.
* If it is two steps from either adjacent center, combine it with
  that center as an X double. Leave all other X centers as singles.

No cluster now has more than one singleton, even if the extra
X is two steps from both centers. All Y units still obey the cluster
condition. In the second option the double occupies the position of
the corresponding center in the remaining order. For each of the
eleven gaps, each of the 19 choices of the original singleton Y,
and each of the three operations, there is a nested matching of
weight at least 54. In these 627 small tests the single Y deleted
may itself have been the singleton. The calculation uses price
\(2+ij\) for units with \(i,j\) sites, including the new X double.

Consequently failure implies every site in those five or six
gaps is isolated. Distinct gaps are separated by X centers,
so they give at least five distinct eligible Y runs. Among
\(F\) isolated Y sites choose one from each of as many of these
runs as possible, filling the rest arbitrarily. If \(Q\) counts
the original Y runs represented, then
\[
                               Q\ge\min(F,5).                       \tag{5}
\]

## 4. Applying the tests to relaxed totals

To explain why the comparisons suffice, suppose the target fails.
Use all five steps of [S127 Section 3](LIFT.md) with the table in
Section 1 and the same ordering of units. The initial table of
directional counts still goes through 22, using the quadratic
bound above 22. In the detailed searches we allow 28 and the
largest encountered is 27. Only when \(U=76\) add (1), the exclusion
\(D>x\), and (3)–(5) with their stated hypotheses.

In particular, write \(u\) for the selected HH count and set
\[
 K=2u-NL-2ab+(2t+1)(a+b),\qquad
 \delta=(a+b-(N-2x)k)_+.
\]
Let \(G_0\) be the S127 lower bound for the larger directional
credit. On the lists of positive isolated counts with lengths
\(P,Q\) put \(Z=\sum_{i,j}\min(e_i,f_j)\). The two final
inequalities of [S107](CONCENTRATION.md) require
\[
              2Z+2PQ+\delta\le K,\qquad
              2Z-PQ+G_0\le K.                                    \tag{6}
\]
Adding the first to twice the second gives the intermediate test
\(6Z+2G_0+\delta\le3K\).

Here is a subtle point about relaxing profiles. Each retained profile
standing in for an actual one can only increase the upper bounds on
incidences and long first marks and decrease the lower credit.
Therefore \(E,F\) are still lower bounds and \(d\) is still an
upper bound on the number of omitted isolated X sites. All the
circle arguments apply **directly at these parameter values**.
In particular the exceptional cases in (4) and (5) require only
the ability to choose 18 or 19 isolated centers. We do not assume
monotonicity of those two conditional implications as \(T\) varies.

Reduce the lists to totals \(E,F\), choosing the retained sites as in
(4) or (5) when applicable. Run identities are always those of
the original selected H list. Remove parts that reach zero.
Every pair of positive parts contributes \(2\min(e_i,f_j)+2\)
or \(2\min(e_i,f_j)-1\) in (6), both positive, so neither sum can
increase. All single-part caps, (1) and the two-part and interval
bounds of [S109](SLOTS.md) remain valid. In the interval bound use
the lower total \(T\) and the upper omitted count \(d\). For fixed
largest X part and part counts, fill remaining parts to their caps
as in S127 to minimize \(Z\). Thus some admissible choice must
still satisfy (6) if the score fails.

The two calculations below exhaust these tests and both return
zero choices satisfying all of them. This proves the target at
all 19 capacities, subject to the finite circle lemma.

## 5. Finite proofs and independent checks

### Circles

[The first program](center_circles.cpp) starts with all circular
orders of 18 X and 18 Y tokens. For each number of runs per color
from 1 to 18 it enumerates positive compositions of each total.
Rotate the X composition to a lexicographically greatest shift,
keeping all Y compositions. The expected count is
\[
 \sum_{r=1}^{18}\binom{17}{r-1}\frac1r
   \sum_{\substack{0\le i<r\\r\mid18g}}
       \binom{18g/r-1}{g-1}=252594128,\qquad g=\gcd(i,r).
\]
Indeed a fixed composition under a shift by \(i\) repeats a
length-\(g\) composition \(r/g\) times. The program tries each
run boundary as a cut. At different-colored ends it consumes
a maximal set of outside pairs using just the exposed runs.
At equal colors it tries discarding either end run. Every
success witnesses 14 nested pairs. No optimality of this
procedure is needed.

[The continuation](check_center_circles.py) takes **all** remaining
words. If a circle fails to have 14 pairs, so does each deletion
of one letter. To enumerate possible failures at one higher
count, insert the extra symbol at every circular gap, including
inside runs, and identify rotations. For every projected word,
compute all interval feasibility tests by length. For \(j>0\)
one can skip either endpoint, or use opposite endpoints and ask
for \(j-1\) pairs in the interior. The bits of a mask stand for
the starting positions. This tests all cuts together. Grow from
\((18,18)\) to \((19,18)\), then to both \((20,18)\) and
\((19,19)\), and from \((20,18)\) to \((21,18)\) and \((20,19)\).
Exchange colors to read the result at \((18,19)\).

[The independent replay](replay_center_circles.cpp) constructs binary
words on the sites, using a period recursion. It checks that each
accepted base word is the least rotation and verifies its period
by trying rotations. Different paths in the binary recursion give
different words. Thus distinct accepted words represent disjoint
orbits of the verified sizes. Their sizes sum to
\(\binom{36}{18}=9075135300\), proving coverage independently of
the pruning rules. For every cut the replay tests the longest
common subsequence with the reversed complement by the bit
recurrence proved in [S12's circle calculation](ROUND.md#finite-proof-and-independent-replay).
In such a correspondence the first indices increase and the
second decrease, with equality impossible. A length of 28
therefore supplies at least 14 nested pairs on one side of the
diagonal. The replay grows Y first, reaches \((20,19)\) from
\((19,19)\), and uses color exchange for \((21,18)\).

| Counts, up to color exchange | Possible failures up to rotation |
|---|---:|
| 18, 18 | 4,102 |
| 18, 19 | 206, with at most eight runs per color |
| 18, 20 | 3 |
| 19, 19 | 2 |
| 18, 21 | 0 |
| 19, 20 | 0 |

For (2) the two calculations independently maximize weight on
each circle after replacement. The forward check uses memoized
linear subwords and all rotations, the replay uses a table by
length and starting position. A nonempty solution either skips
an endpoint or pairs the two endpoints and continues inside.
Both verify the minimum **54** in 627 cases. This completes the
finite circle lemma.

### Counts and physical walks

[The unit-first check](check_center_counts.py) and
[edge-first replay](replay_center_counts.py) use the separate
programs from S127. The first enumerates the run size and number
of doubles for (1). The replay enumerates singletons and doubles
and charges as many of the doubles as possible opposite singletons
to obtain a lower bound. Both use exact integer arithmetic.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Site and double count choices | 28,494 | 35,230 |
| Cases entering detailed comparisons | 3,768 | 7,778 |
| Distinct parameter tuples evaluated | 1,138 | 1,140 |
| Detailed profiles before pruning | 5,371,051,978 | 5,395,106,172 |
| Tables checked against original Python | 179 | 179 |
| Distinct final run tests | 622 | 2,088 |
| Unresolved | 0 | 0 |

The first check only needs to consider the smaller directed count first.
The replay tries both orders. If a first direction has no affordable
profile, the second direction need not be generated. The counts of
queries therefore need not agree.

[The physical audit](audit_center_circles.py) checks all 19 solver
requests and explicitly constructs site spacings for each of the
627 replacements. It runs S83 on the masked word, verifies the
weight and scores the resulting coordinates with the removed sites
both absent and restored. There are 163 other walk checks, including
123 selected-word solver calls. These tests check the implementation.
The circle and count proofs give the general result. External review
and formal verification are pending.

### Reproduction

Run from SquareFold with assertions enabled. The circle growth
uses the files produced by the first executable.

```sh
mkdir -p .scratch
clang++ -O3 -std=c++17 center_circles.cpp -o .scratch/centers
.scratch/centers > .scratch/centers.words 2> .scratch/centers.log
python3 check_center_circles.py
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_center_circles.cpp -o .scratch/rcenters_checked
.scratch/rcenters_checked
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined lift_edges.cpp -o .scratch/lift_edges
python3 check_center_counts.py
python3 replay_center_counts.py
python3 audit_center_circles.py
```

# Retaining a site when freeing a center

**S132 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, the deterministic polynomial-time
algorithm [solve.best](solve.py) produces an injective unit-step
walk with both ends free and
\[
                  V\ \ge\ \frac{43}{125}\operatorname{OPT}.
\]
Here \(V\) counts adjacent H pairs at nonconsecutive indices.
This is **34.4% with no additive loss**, a gain of \(1/4000\) over
[S131](TWELVE.md). This proof is computer-assisted. The unrestricted
three-eighths goal remains open.

At optimum 64 we need 23 contacts instead of 22. We can afford
two singleton partners among twelve pairs. If the first H of a
double blocks a potential partner, we can sometimes free that
partner and **keep the second H**. We prove a lower bound on the
number of opportunities to do this, and combine it with a count
of the orders in which twelve pairs can be drawn.

## 1. Reduction and algorithm

Let \(m\le M\) be the H counts by index parity, \(n=m+[M>m]\)
and \(U=m+n+1\). Each contact uses one H on each parity.
Each H has at most two available sides plus one for a free end.
At equal counts some parity has at most one end. Thus
\(v=\operatorname{OPT}\le U\).

For \(v\le53\), [S110](PREFIX_SHARDS.md) gives three eighths.
Otherwise \(m\ge26\). As in [S127 Section 1](LIFT.md), unless
three eighths already holds, use S110, S131 and the ordinary
selection of [S99](SHORT_RUNS.md) to obtain the previous bound
\[
 B(U,v)=\max\left\{20,\ \left\lceil\frac{11v}{32}\right\rceil,\
 \left\lfloor\frac{9U-1}{26}\right\rfloor,\
 \left\lceil\frac{34622U-105332}{100000}\right\rceil\right\}.
\]
For \(U\ge480\) the last term suffices by substitution and slope.
For \(54\le v\le U<480\) retain \(125B(U,v)<43v\).
There are 29 possible optima. The 45 capacities and requests
\(W=\lceil43U/125\rceil\) are as follows.

| Capacities \(U\) | Required contacts \(W\), in order |
|---|---|
| 64, 65, 66, 96, 97, 98 | 23, 23, 23, 34, 34, 34 |
| 128, 129, 130, 157, 158, 160, 161 | 45, 45, 45, 55, 55, 56, 56 |
| 189, 190, 192, 193, 221, 222, 224, 225 | 66, 66, 67, 67, 77, 77, 78, 78 |
| 253, 254, 256, 257, 282, 283, 285, 286, 288 | 88, 88, 89, 89, 98, 98, 99, 99, 100 |
| 314, 317, 320, 346, 349, 352 | 109, 110, 111, 120, 121, 122 |
| 378, 381, 384, 407, 410, 413, 416, 439, 442 | 131, 132, 133, 141, 142, 143, 144, 152, 153 |

Independently, \(9/26-1/465\ge43/125\), so failure requires
\(U<465\) and an achieved score \(20\le s<160\). Check
\(125s<43\lfloor32s/11\rfloor\), then enumerate \(125s/43<U<465\)
with \(9U\le26(s+1)\) and \(34622U\le100000s+105332\).
Requesting \(s+1\) gives the same table.

The solver is unchanged outside the table. At these capacities
[concentration.improve](concentration.py) accepts an existing
solution if its score meets the fraction against the actual
degree upper bound. Otherwise use [S127 Section 2](LIFT.md).
Keep the first \(m,n\) H sites on the two parities, treating
all other H sites as P while preserving every position. Use
the two insertion searches [S105](INSERTS.md) and [S106](FIVE.md),
[S83](SWING.md) nested matching, and [S94](INNER_TURN.md)
with request \((n,W)\), including the S85 interval search if
needed. Take the best walk and allow stopping at \(W\).
Restoring H sites cannot reduce its score. All searches are
polynomial. In particular the largest smaller count is 220,
within the fixed-center search range of [matched_edges.py](matched_edges.py).
We prove these requests directly, without using
the guarantee of any step they replace or assumptions on H ends.

## 2. A count for retained sites

Use the even circle obtained by padding the selected word with
four or five P's. Group each parity into maximal clusters at
spacing two. Put a singleton first in each odd cluster and pair
the remaining sites into doubles in forward order. Write \(N,L\)
for the H counts of the parities X,Y, \(x,y\) for their double
counts and \(a=N-x\ge b=L-y\) for their unit counts. Prefer
smaller \(N\) at equality. Let \(k=b-y\).

Use every other X site from the first of each cluster as fixed
centers. They have spacing at least four. A center is free if
it has no immediate neighbor among the retained Y sites. A run
is a maximal block of one parity in the circular list of selected
H sites. An isolated site has neither immediate neighbor selected.
Choose **any** \(E,F\) isolated sites of X,Y respectively, occupying
\(P,Q\) runs. We will use lower bounds for \(E,F\) from S127.

**Incidences.** Let \(u\) count selected HH backbone edges and
\(p\) be any lower bound on the number incident with fixed X
centers. The latter edges use distinct nonisolated Y sites,
because two fixed centers cannot be two steps apart. Thus
\(p\le L-F\). At least \(a-L+F\) centers are free. At least
\(\lceil(u-L+F)/2\rceil\) omitted X sites are nonisolated, since
each omitted site accounts for at most two edges.

**Represented runs.** We have
\[
 P-Q\le\min\{L-F,b-\lceil F/2\rceil\},\qquad
 Q-P\le\min\{N-E,a-\lceil E/2\rceil\}.                      \tag{1}
\]
When \(P>0\), cut at one chosen X site in each represented X
run. Each resulting gap contains Y, including the whole circuit
if \(P=1\). No Y double crosses such a cut since the X is isolated.
At most \(Q\) gaps contain any chosen Y. Every other gap needs
one of the \(L-F\) other sites and a unit disjoint from the
at least \(\lceil F/2\rceil\) units meeting the chosen Y sites.
This proves the first inequality, also immediate at \(P=0\).
Exchange X and Y for the second.

**Retention lemma.** Starting with \(t_0\) free centers against
all \(b\) Y units, there are at least
\[
                 a-t_0-b+\lceil(F-Q)/2\rceil                    \tag{2}
\]
blocked centers which can be freed simultaneously by deleting
just the first site of one double per center. The second sites
become singletons. All \(b\) units survive.

Designate the last site of every Y unit, including its only
site for a singleton. At least \(\lceil(F-Q)/2\rceil\) designated
sites are isolated. Indeed, in a represented Y run with \(f\)
chosen sites, pair the chosen sites in order leaving at most
one unused. Each pair supplies an isolated designated site in
its closed span. If neither endpoint is designated, the first
endpoint starts a double. Its second site is strictly between
the two endpoints and is interior to the Y run, hence isolated.
These spans are disjoint and \(\sum\lfloor f/2\rfloor\ge
\lceil(F-Q)/2\rceil\).

Each other designated site touches at most one center. This
leaves at least (2) blocked centers touching only first sites
of doubles. Two first sites cannot be two steps apart, so each
such center has exactly one Y neighbor. Those neighbors are
distinct. Deleting them frees the centers. Each remaining second
site starts a new cluster, and any former singleton was first in
its original cluster. Thus each resulting cluster has at most
one singleton, as [S83](SWING.md) requires. Any subset of the
deletions works as well.

## 3. Thirteen free centers and sixteen partners

A token is a free X center or a retained Y unit. Seek \(h\) nested
opposite pairs, meaning that from some cut the used tokens read
\(i_1,\ldots,i_h,j_h,\ldots,j_1\), each \(i_l,j_l\) of opposite
colors. With at most \(s\) singleton Y tokens, this gives at least
\(4h-s\) half contacts by S83, with one rounding down at the end.

**Lemma.** With \(a\ge24\) fixed centers and 16 retained Y units
of which at least 14 are doubles, 13 free centers suffice for
23 contacts.

Use [S130 Lemma 1](BLOCKED_CENTERS.md#1-the-compatibility-graph)
with \(h=12\). In a deficient circle with \(t_0\) free centers,
a blocked center can replace the one or two Y units touching it.
Each Y token has two available places, even for a singleton.
A replacement uses one place of one token or the last and first
places of consecutive Y tokens. Different blocked centers can
be assigned disjoint places by spacing. If no one or two such
replacements give twelve pairs, the blocked centers form a
clique in the graph of replacements preserving deficiency, where
adjacency requires disjoint places and joint deficiency.
The following computation bounds the size of that clique.

| Free centers | Deficient circles up to rotation | Maximum clique | Total centers possible in a failure, at most |
|---:|---:|---:|---:|
| 13 | 64,890 | 10 | 23 |
| 14 | 3,944 | 8 | 22 |
| 15 | 125 | 3 | 18 |
| 16 | 2 | 2 | 18 |
| 17 | 0 | — | — |

For more than 17 free centers take any 17. Thus twelve pairs
can be recovered, giving at least \(48-2=46\) half contacts.
The deletions preserve all cluster conditions by S130.

We checked the table twice using the two exhaustive procedures
of [S130 Section 3](BLOCKED_CENTERS.md#3-two-independent-checks-of-the-table),
now with counts 13 and 16. For the first enumeration, rotation
of the X run composition gives
\[
 \sum_{r=1}^{13}\frac{\binom{15}{r-1}}r
 \sum_{d\mid\gcd(13,r)}\varphi(d)\binom{13/d-1}{r/d-1}
 =2,340,555
\]
composition pairs, including ties. [The generator](center_circles.cpp)
leaves 64,890 words after discarding explicit witnesses.
[The interval check](blocked_centers.cpp) tests each remaining
rotation class and grows deficient orders by inserting one X
before each Y. Any deletion from a deficient order is deficient.
The longest path bound in increasing order of places required
24 refinements by full clique search. There were 6,130,774
interval tests and 129,420 search nodes.

[The replay](replay_blocked_centers.cpp) gives X weight 16 and
Y weight \(-13\). By coprimality each base circle has a unique
rotation with positive proper nonempty prefix sums. This covers
\(\binom{29}{13}=67,863,915\) labeled orders in 2,340,135
rotations. Test all cuts by longest common subsequence with the
reversed complement, at threshold 24. The equivalence follows by
keeping the pairs on one side of the diagonal in a reversed
correspondence, or doubling a nested matching in both directions.
Insert X at every position of the deficient circles and normalize
rotations. The separately constructed graph and clique search
used 8,070,446 subsequence tests and 192,329 search nodes.
Both implementations obtained all rows above.

**Corollary.** Suppose \(a\ge24,\ b\ge16,\ y\ge15\), there are
at least twelve free centers against all Y sites, and
\[
                     a-b+\lceil(F-Q)/2\rceil\ge13.             \tag{3}
\]
If exactly twelve centers are free, (2) gives at least one
retention. Free this center, leaving at least 14 Y doubles.
Otherwise no deletion is needed. Keep 16 Y units preferring
doubles. This preserves at least 13 free centers. The lemma
gives 23 contacts.

## 4. A stronger two-block bound

Let \(t=W-1\) and assume every relevant drawing scores at most
\(t\). Use \(W\ge3x\) in this section. Fix a Y run containing
\(r>0\) isolated sites. Order all X units from just after these
sites. Split the list into two consecutive nonempty blocks. For
each block enlarge its span by one position at either end. Write
\(B\) for its number of X units, \(j\) for its number of doubles
and \(s\) for the number of Y sites outside its enlarged span.
By [S108 Section 2](BLOCKS.md), the two outside counts satisfy
\(s_1+s_2\ge L+r-1\). Indeed the specified isolated Y sites are
outside both spans, which overlap in at most one position.

**Block test.** If
\[
                        6B+j\ge3W+k+1,                         \tag{4}
\]
then \(s+j\le W-1\).

Suppose \(s+j\ge W\). Group the outside sites afresh. There are
at most \(k+2\) singletons, since the cut breaks at most two
doubles. The enlarged span ensures separation, so we can match
whole units in reverse order by S83. If there are fewer than
\(B\) outside units, match them all against a selection including
all \(j\) X doubles. This is possible since \(s\ge W-j\ge2j\).
For each pair the charge is at least twice the number of Y sites
in it plus two if the X unit is double. This gives \(2(s+j)\)
half contacts.

Otherwise match the entire X block, choosing outside doubles
first. Their selected number is at least
\[
       \min\{B,\max(0,\lceil(W-j-k-2)/2\rceil)\}.
\]
Add this to \(3B+j\) to lower bound the charge. If the minimum
is \(B\), (4) implies \(4B+j\ge2W\). Otherwise the charge is
an integer at least
\((6B+j+W-k-2)/2\ge 2W-1/2\).
Both cases give \(W\) contacts, proving the test.

Put \(H=\lceil(3W+k+1)/6\rceil\). If \(a\ge2H\), split into
two blocks of at least \(H\) units. If \(H<a<2H\), put \(c=a-H\).
The two end segments of length \(c\) are disjoint and the middle
contains at most \(H-c\) doubles. Some end has at least
\(j_0=\max(0,\lceil(x+c-H)/2\rceil)\) doubles. Use that end as
one block if \(6c+j_0\ge3W+k+1\), leaving \(H\) units for the
other block. Whenever either rule succeeds both blocks pass (4).
Thus \(L+r-1+x\le2(W-1)\), giving
\[
                           r\le2W-1-L-x.                       \tag{5}
\]

## 5. The exhaustive comparison

Assume failure with score at most \(t=W-1\) at a listed capacity.
Use the five steps of [S127 Section 3](LIFT.md#3-finite-comparison)
with the following details. As there put
\[
 J=NL+2ab-(2t+1)(a+b),\quad K=2u-J,\quad
 \delta=(a+b-(N-2x)k)_+ .
\]
For the chosen isolated sites let \(e_i,f_j\) be the positive
counts by run, \(Z=\sum_{i,j}\min(e_i,f_j)\). With \(G\) the
larger symmetric credit from the two readings, failure requires
\[
 \begin{aligned}
  2u-10\le G\le K,\qquad 2Z+2PQ+\delta&\le K,\\
  2Z-PQ+G&\le K,\qquad 6Z+2G+\delta\le3K .                    \tag{6}
 \end{aligned}
\]
We may use any subsets of the isolated sites. Adding one to a
positive part cannot decrease \(Z\), and adding a new part on
the X side increases \(Z\) by at least \(Q\), hence also
increases \(2Z-PQ\) when \(Q>0\). The same holds on Y.

1. Enumerate both double counts, and \(0\le u\le
   \min(N+2y,L+2x)\). Use the incidence, quadratic, spaced-center
   and flag comparisons of S127. Omit both directed bounds and
   the flag test at \(a=b\) as in [S109 Section 5](SLOTS.md).
   Here equal counts can reach the detailed step only at 64.
   The symmetric readings and spaced-center comparison apply by
   [S91 Section 2](MATCHED_EDGES.md). The implementation takes
   X first at a tie in unit counts if \(N<L\), the two insertion
   searches test both parities, and S83 does not require the
   unit counts to differ. There is no cycle test.
2. Split \(u=q_1+q_2\). Use the S94 and S99 incidence tables
   through directed count 34, retaining the quadratic bound at
   all sizes. Both checks verify \(u<m\) on reaching the next
   step. Start with positive isolated totals \(N-u,L-u\).
3. Use the S127 single-run and two-block restrictions, adding
   (5) whenever its hypotheses apply. Apply the last inequality
   of (6) after minimizing \(Z\) by concentration under the caps.
   At \(W=23\) also use the [S128 one-run bound](CENTER_CIRCLES.md).
   Here \(a\ge b\ge16\). At least 16 units in one isolated run
   give 16 matches worth at least 48 half contacts. With \(c<16\)
   units containing \(j\) doubles and \(p'=\min(c,y)\) available
   opposite doubles, require
   \[
                  3c+j+p'+(j+p'-c)_+\le45 .
   \]
   Exchange the parities for a Y run. The code can extend the
   test through 17 because the left side already exceeds 45
   for 16 and 17.
4. Use the detailed S127 profiles for the two readings, retaining
   all the credits from S108 and S109. For each reading \(i\)
   let \(g_i,v_i,l_{X,i},l_{Y,i}\) be its credit lower bound,
   incidence upper bound and upper bounds on long first marks.
   Require \(v_1+v_2\ge p\), where \(p\) is the incidence lower
   bound from step 1. Use
   \[
   \begin{aligned}
     G_0&=\max(2u-10,g_1,g_2),\\
     E&=N-\lfloor(u+l_{Y,1}+l_{Y,2})/2\rfloor,\\
     F&=L-\lfloor(u+l_{X,1}+l_{X,2})/2\rfloor,\\
     D&=\max\{q_1-v_1,q_2-v_2,\lceil(u-L+F)/2\rceil\},\\
     d&=x-D,\qquad T=\max(E-d,a-L+F).
   \end{aligned}
   \]
   By S127 and Section 2, \(G\ge G_0\), \(E,F\) are lower bounds
   for the isolated totals, \(p\le L-F\), \(d\ge0\) bounds the
   number of isolated X outside the centers and at least \(T\)
   centers are free. Use the improved X part cap with at most
   \(d\) isolated doubles and apply (6) again.
5. At \(W=23\) exclude every row in the following table where
   all four lower bounds hold. Keep the indicated number of
   Y units, preferring doubles. Dropping units cannot reduce
   the number of free centers.

| Minimum \(T\) | Minimum \(a\) | Y units required | Minimum \(y\) | Pairs | Proof |
|---:|---:|---:|---:|---:|---|
| 13 | 24 | 16 | 14 | 12 | Section 3 |
| 14 | 28 | 15 | 13 | 12 | S131 |
| 15 | 26 | 15 | 13 | 12 | S131 from 15 free |
| 15 | 27 | 17 | 11 | 13 | S130 |
| 16 | 24 | 17 | 11 | 13 | S130 from 16 free |
| 21 | — | 18 | 8 | 14 | S128 |
| 20 | — | 19 | 9 | 14 | S128 |
| 19 | — | 20 | 10 | 14 | S128 exchanging colors |

The clique bounds of [S131](TWELVE.md) and [S130](BLOCKED_CENTERS.md)
only use the number of Y units, allowing two places per singleton.
The charge is at least 46 half contacts in each row since the
singleton allowances for 12, 13 and 14 pairs are 2, 6 and 10.

For the final run tests at all capacities use the S109 slot and
two-part bounds with \(h=\lceil W/2\rceil\). Enumerate the
largest X part and the numbers \(P,Q\) of represented runs.
Use (1) and, at \(W=23\), the corollary of Section 3 when
\(a\ge24,\ y\ge15,\ E-d\ge12\). The tests depend only on the
chosen totals and part counts before concentrating the parts.

Also apply [S130's alternating sequence test](BLOCKED_CENTERS.md)
with \(z=13\) at \(W=23\), and \(z=h\) otherwise. Take
\(j=\min(b,y+4z-2W)\) opposite units preferring doubles.
Here \(b\ge z\), since \(W\le m\) and \(b\ge\lceil L/2\rceil\),
with \(b\ge16\) in the special case. If \(j\ge z\), require
\[
                         P\le z-1+d+b-j.
\]
Indeed keeping the chosen isolated X centers loses at most \(d\)
represented runs and deleting \(b-j\) Y units merges at most
that many more. With \(z\) runs left, alternate one token per
run and pair the ends inward. At most \(4z-2W\) singleton Y
partners occur, giving \(W\) contacts.

Finally minimize \(Z\) by filling positive parts to their caps
as in S127. Check both inequalities involving \(PQ\) in (6)
with \(G_0\). Replacing a directional profile by one with
smaller credit and larger incidence and long-mark capacities
remains valid. It only lowers the required totals, which can
be chosen afresh, and relaxes the bound on omitted isolated
sites. Equations (1)–(3) hold for **every** such choice. Both
comparisons leave no possibility of failure.

## 6. Computations and reproducibility

The [unit check](check_retain_counts.py) and [edge replay](replay_retain_counts.py)
make the independent reductions from Section 1. The first uses
[unit counts](coarse_units.cpp) and the second [edge classes](coarse_edges.cpp)
to extend S94/S99 through 34. The former uses the symmetry of
the two lists and propagates the minima over marked-double
allowances and incidence requirements. The latter lists the
raw minima and scans them for each budget. Each matches its own
Python implementation through 14. The [audit](audit_retain.py)
checks all 14,910 common minima through 34.

For detailed profiles use [S127 Section 4](LIFT.md#4-independent-calculations-and-reproduction)
with the unchanged integer enumerators [lift_units.cpp](lift_units.cpp)
and [lift_edges.cpp](lift_edges.cpp). In both calculations compare
every detailed key through directed count seven against the original
Python loops. [The first calculation](check_slots.py) tries the
smaller directed count first and uses the explicit split criterion
in Section 4. [The replay](replay_slots.py) checks both orders,
finds a sufficient width by counting required opposing doubles,
and enumerates all feasible splits of the X doubles between
the end segments and the middle. Its interval relaxation and
level counts give an independent run comparison.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Initial profiles before pruning | 232,918,814 | 465,322,066 |
| Pairs of double counts tried | 170,217 | 213,801 |
| Cases reaching detailed enumeration | 14,130 | 28,220 |
| Detailed parameter tuples | 3,515 | 3,486 |
| Largest detailed directed count | 27 | 27 |
| Detailed profiles checked before pruning | 27,323,280,595 | 27,312,227,719 |
| Parameter tuples compared with Python | 714 | 712 |
| Distinct final run tests | 7,459 | 38,818 |
| Unresolved | 0 | 0 |

The counts differ because the first program tries both orders of
site counts at a tie in unit counts, while the replay uses the
solver's tie rule. The replay also tries both directed count
orders and keeps different missed-incidence counts separate.
The two proofs agree on all 45 requested scores.

**Adversarial checks.** The audit checks (1), the incidence and
retention counts, and the effect of deleting all eligible first
sites on every 13-position word with both parities represented,
in both orders. This covers 16,002 orientations and 56,034
distinct relaxed choices counted across the orientations.

It also checks 779 walks by direct verification of vertex
uniqueness, unit steps and nonconsecutive H contacts.

* In 32 examples exactly twelve centers are free against 16 Y
  units, with one singleton. Condition (3) holds. Deleting the
  first H of a double leaves thirteen centers free and two
  singletons. Score the same walk on the reduced and full words.
* In 120 layouts with 13 free centers the initial token circle
  is deficient. In 115 cases one recovery suffices and in five
  two are required by this test. Each walk is checked on the
  chosen sites and again after restoring all sites.
* At \(U=64\) there are 90 checks with tied unit counts, including
  every possible \(x\), words with consecutive H prefixes and
  reversals.
* Across the 45 capacities there are 291 solver steps, 45 direct
  S94 requests, 45 S83 drawings and four full solver runs.

These are implementation checks. The universal quantifier is
covered by the reduction and exhaustive comparisons above.
External review and formal verification are pending.

Run from SquareFold with assertions enabled. The earlier S128,
S130 and S131 auxiliary tables have their own reproduction steps.

~~~sh
mkdir -p .scratch
# S132. See RETAIN.md for retention, the 16-unit table and the count comparison.
for src in center_circles blocked_centers replay_blocked_centers coarse_units coarse_edges
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/$src" || exit 1
done
.scratch/center_circles --sixteen >.scratch/sixteen.words
.scratch/blocked_centers --sixteen <.scratch/sixteen.words
.scratch/replay_blocked_centers --sixteen
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_retain_counts.py
python3 replay_retain_counts.py
python3 audit_retain.py
~~~

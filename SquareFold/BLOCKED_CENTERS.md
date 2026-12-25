# Recovering blocked centers in a nested matching

**S130 theorem.** For every finite linear HP word on the ordinary
four-neighbor square lattice, [solve.best](solve.py) gives a
polynomial-time injective unit-step fold with free ends and
\[
                         V\ge\frac{23}{67}\operatorname{OPT}.
\]
Only nonconsecutive adjacent H pairs score. This is **34.328358…%
with no additive loss**, an improvement of \(1/2345\) over
[S129](SLACK.md). This is a computer-assisted proof. The
unrestricted three-eighths problem remains open.

The key new argument counts centers which are **blocked** by
one or two opposite units. In the previous circle test we discarded
these centers. Here we show that if too many are blocked then one
or two of them can be used by removing their neighboring units.
This supplies the 25th contact at an upper bound of 70.

## 1. The compatibility graph

Pad the word with four or five P's to a circle of even length.
Use original index parities X and Y. Fix \(a\) X sites with
circular spacing at least four, the **centers**. Fix a list of
Y units, each a singleton H site or two H's at spacing two.
Assume they come from grouping Y sites in clusters at spacing
two into doubles and at most one singleton per cluster. We can
omit whole units. Centers are H sites, and may have Y neighbors
one index away.

A center is **free** if no site of a retained Y unit is one
index away. Otherwise it is **blocked**. Read the \(t\) free
centers and retained Y units as circular tokens, one X per free
center and one Y per unit. No free center can be inside a Y
double. Seek \(h\) nested opposite pairs, meaning that after
some cut the used tokens are \(i_1,\ldots,i_h,j_h,\ldots,j_1\)
where the two tokens \(i_l,j_l\) have different colors. A circle
with fewer than \(h\) such pairs will be called deficient.

**Lemma 1.** For a deficient circle construct the following graph.
If no choice of one or two blocked centers gives \(h\) pairs
after dropping the Y units touching the chosen centers, then
\[
                     a-t\le\omega(G),
\]
where \(\omega(G)\) is the largest number of pairwise adjacent
vertices in the graph.

Give each Y token two ordered places, even when it is a singleton.
For each place make a candidate that replaces that whole Y token
by X. Also, for every two consecutive Y tokens, make a candidate
using the last place of the first and the first place of the
second. It replaces those two tokens by X. Retain a candidate as
a vertex if the resulting circle is deficient. Join two vertices
if their places are disjoint and the circle obtained by doing
both replacements is deficient. In a simultaneous replacement
each touched Y token is removed once and one X is added per
candidate. Thus two candidates on the same token can give XX.
Overlapping intervals of tokens with disjoint places also give
XX in place of their union.

**Proof.** A blocked center touches one or two Y sites. If all
are in one unit, assign the center any one of their places in
that token, using the first place for a singleton. If they
belong to two units, their two sites are separated by the center,
so they end the first unit and start the next. For a singleton
use the place prescribed by the candidate. This is harmless
because a single Y site can touch at most one center. Indeed,
two centers touching it would be just two indices apart. The
same argument gives pairwise disjoint assigned places in every
double. A center inside a Y double touches both its sites and
prevents any other center from touching that double.

The replacement describes the actual order. A center is inside
its touched unit, immediately beside it, or between its two
touched units. There is no retained token between it and the
site it touches. Two centers sharing a touched unit cannot have
a retained token between them. Cutting at a free X when available
avoids wraparound. By hypothesis all assigned candidates are
vertices and all pairs are adjacent. This proves the lemma.

In all these operations, free and newly chosen centers remain
mutually spaced at least four. There is no adjacency in the
backbone between them and any surviving Y site. Dropping whole
Y units leaves the grouping legal since deletion cannot merge
clusters. Thus the [S83 drawing theorem](SWING.md) applies to
any recovered matching. With \(s\) singleton Y tokens it gives
at least \(\lfloor(4h-s)/2\rfloor\) contacts since an X center
scores four half contacts opposite a double and three opposite
a singleton. This graph argument holds for arbitrary counts.

## 2. A sufficient condition for 25 contacts

**Lemma 2.** Suppose \(a\ge27\), exactly 17 Y units are retained,
at most two of them are singletons and at least 15 centers are
free. Then 25 contacts are attainable by the S83 algorithm.

**Proof.** Use \(h=13\). The finite computation in Section 3
proves the following table. Orders are counted up to rotation
only. The bounds on the clique number are uniform over the
deficient orders in the row.

| Free X centers | Deficient circles | Upper bound on clique number | Upper bound on all centers in a failure |
|---:|---:|---:|---:|
| 15 | 63,133 | 11 | 26 |
| 16 | 3,165 | 7 | 23 |
| 17 | 142 | 4 | 21 |
| 18 | 2 | 3 | 21 |
| 19 | 0 | — | — |

At \(t\ge19\) take any 19 free centers. Otherwise Lemma 1
contradicts \(a\ge27\) if all the replacements fail. Thirteen
pairs give at least \(52-2=50\) half contacts, as required.
The algorithm searches over nested matchings directly. The
finite graph calculations are used only for the proof.

## 3. Two independent checks of the table

### Run compositions and interval recurrence

[The first generator](center_circles.cpp) with `--blocked`
uses the [S128 run enumeration](CENTER_CIRCLES.md) at counts
15 and 17. For \(r\) runs per color rotate the X composition
to a lexicographically greatest one, then allow every Y
composition. Ties can revisit a circle. As a check, the number
of composition pairs visited is
\[
 \sum_{r=1}^{15}\binom{16}{r-1}\frac1r
    \sum_{\substack{d\mid\gcd(15,r)}}\varphi(d)
                 \binom{15/d-1}{r/d-1}=17,715,531.
\]
This counts the X composition orbits by averaging the numbers
fixed by rotations of order \(d\). The generator discards
a word only on constructing 13 nested pairs, taking opposite
ends of runs and skipping entire runs when needed. There were
63,261 rows left, including duplicates.

[The first check](blocked_centers.cpp) tests all cyclic intervals
in parallel by packing one bit per starting position. For a
positive requested pair count either omit the first token, omit
the last, or take opposite ends and reduce the request by one
on the interior. These possibilities are exhaustive. Intervals
of size zero and one admit just zero pairs. Apply the test to
the rows above, identify rotations and grow by a free X. Inserting
it immediately before each Y in turn covers every position since
moving it through other X's has no effect. Every deficient larger
circle has a deficient deletion, so this enumeration is exhaustive.

For each deficient circle order the candidate intervals of
places by their first place, breaking ties by last place.
Keep vertices by the interval test. Compute the length of a
longest path with successive vertices adjacent and in that order.
Every clique is such a path. In the 18 circles where this bound
could permit 27 total centers, search all increasing compatible
lists, testing each new candidate against all chosen ones.
A branch stops if even adding every remaining vertex cannot
increase the recorded maximum. The computation used 10,007,875
interval tests and 326,937 search nodes.

### Positive rotations and a separate graph search

[The second check](replay_blocked_centers.cpp) gives X weight
17 and Y weight \(-15\). A proper nonempty interval of the
initial circle cannot have total zero by coprimality. Thus
exactly one rotation has all proper nonempty prefix sums positive,
the one beginning after the unique minimum among the 32 starting
heights. The recursion visits all \(17,678,835=\binom{32}{15}/32\)
such words. It tests every cut by longest common subsequence
against the reversed complement as in [S128](CENTER_CIRCLES.md).
A length of 26 gives 13 nested pairs on one side of the diagonal,
since equality of indices is impossible. Conversely, 13 nested
pairs give a length-26 correspondence by taking both directions.
Grow the remaining circles at **every** token position and
normalize the rotations.

This implementation separately numbers the 34 Y places, constructs
the moved list by marking deleted positions and inserting X at
the leftmost affected token, and encodes adjacency in bit masks.
Starting with all vertices, branch on the first available vertex,
intersecting the later candidates with its neighbors on the
inclusion branch. Stop when the current size plus the remaining
count cannot beat the maximum already seen for the row. This
computes the row maxima explicitly. The run used 23,422,298 LCS
tests and 319,507 clique search nodes, reproducing the table.

## 4. Reduction to 36 comparisons

Use the smaller and larger H counts by index parity \(m\le M\),
\(n=m+[M>m]\), \(U=m+n+1\) and \(v=\operatorname{OPT}\). The
degree bound gives \(v\le U\). The [S110](PREFIX_SHARDS.md)
theorem covers \(v\le53\) at three eighths. Otherwise \(m\ge26\).
Unless three eighths already holds, [S99](SHORT_RUNS.md),
S110 and [S129](SLACK.md) give the previous lower bound
\[
 B=\max\{20,\lceil12v/35\rceil,\lfloor(9U-1)/26\rfloor,
                 \lceil(34622U-105332)/100000\rceil\}.
\]
The last term suffices at \(U\ge360\) by substitution and slope.
For \(54\le v\le U<360\), retain \(67B<23v\). There are 24
possible optimal scores and 36 capacities. The requests below
are \(\lceil23U/67\rceil\).

| Capacities | Requested scores in order |
|---|---|
| 70, 71, 72 | 25, 25, 25 |
| 102, 103, 104, 105, 106 | 36, 36, 36, 37, 37 |
| 137, 138, 140, 141 | 48, 48, 49, 49 |
| 169, 170, 172, 173, 175, 176 | 59, 59, 60, 60, 61, 61 |
| 204, 205, 207, 208, 210 | 71, 71, 72, 72, 73 |
| 236, 239, 242, 245 | 82, 83, 84, 85 |
| 271, 274, 277, 280 | 94, 95, 96, 97 |
| 303, 306, 309, 312, 338 | 105, 106, 107, 108, 117 |

Independently \(9/26-1/349\ge23/67\). Below 349, a failing
score \(s\) is between 20 and 119. Retain
\(23\min(U,\lfloor35s/12\rfloor)>67s,\ 9U\le26(s+1)\)
and \(34622U\le100000s+105332\). Taking the largest \(s+1\)
per capacity recovers the same table.

Use the previous proof only outside the table. At each listed
capacity [the solver](concentration.py) can keep the current
walk if it meets \(23/67\) against the actual degree bound.
Otherwise keep the first \(m,n\) H's of the respective parities,
masking others as P without removing positions. Use all the
polynomial constructions of [S127 Section 2](LIFT.md), stopping
on reaching the requested score. These include S83 nested
matching, isolated and marked insertions, and the S94 directed
and symmetric comparisons. Restoration cannot decrease the
score. The proof at 71 and 103 uses the new direct comparison
without assuming H ends or requiring a cycle.

## 5. Finite comparisons

Apply [S127 Section 3](LIFT.md) with the requests above. The
coarse tables go through directed count 22, with the quadratic
estimate above that. The detailed calculation allows through
32 and reaches 29. Add the following restrictions **only at
70, 71 and 72**. Then \(N,L\) are the selected parity counts
in the order giving unit counts \(a=N-x\ge b=L-y\ge17\).
Here \(x,y\) are the double counts. Use [S128](CENTER_CIRCLES.md)'s
fixed spaced X centers and the same relaxed profiles. Thus \(E,F\)
are lower bounds on isolated counts and \(d=x-D\) is an upper
bound on isolated X sites outside the centers. Exclude \(D>x\).
There are at least \(T=E-d\) isolated X centers.

1. In the S128 one-run inequality use threshold 50 half contacts.
   Even 17 matches suffice regardless of size. For fewer than
   17 units use (1) there with upper bound 49 in a failure.
2. At \(a\ge29,\ y\ge15,\ T\ge15\), take 17 Y units preferring
   doubles. At least the isolated centers are free. Lemma 2
   applies. Both calculations used the weaker threshold 29
   even though the graph checks prove 27.
3. At \(T\ge21,\ b\ge18,\ y\ge12\) or
   \(T\ge20,\ b\ge19,\ y\ge13\), use the S128 circle theorem
   with 18 or 19 opposite units respectively. There are 14
   matches, losing at most six half contacts to singletons.
   Thus the weight is at least \(56-6=50\).
4. When \(y\ge11\), put \(j=\min(b,y+2)\). Take \(E\) isolated
   X sites covering \(P\) X runs of the circular H list. Retain
   only those in the fixed centers, losing at most \(d\) sites.
   With all Y units present, the X token runs represent the
   original runs still occupied. No Y double straddles a retained
   X. Keep just \(j\) Y units, preferring doubles. Deleting
   one Y token can merge at most two adjacent X runs into one.
   The token circle therefore has at least \(P-d-(b-j)\) X runs.
   If it has 13, take one token per run in 13 successive pairs
   of runs. The resulting alternating sequence of length 26
   matches its ends inward for 13 opposite pairs. At most two
   Y units are singletons. Failure requires
   \[
                       P\le12+d+b-j .
   \]
   This test uses only upper bounds on the omissions, consistent
   with the relaxation of S128.

The [unit calculation](check_blocked_counts.py) and independent
[edge calculation](replay_blocked_counts.py) each rule out every
failure. They relax different constraints in the profile search,
so the counts need not coincide.

| Check | Unit first | Edge first |
|---|---:|---:|
| Capacities | 36 | 36 |
| Cached profile queries | 2,671 | 2,673 |
| Largest directed count | 29 | 29 |
| Detailed profiles | 33,486,958,512 | 33,530,998,802 |
| Queries checked against the original Python generators | 428 | 428 |
| Unresolved | 0 | 0 |

[The physical audit](audit_blocked.py) constructs 144 words with
27 centers and 17 Y units, two of them singletons. It includes
centers inside a double, between consecutive units and at both
ends of one double. The initial orders are deficient. On 96 words
a single recovered center gives 13 pairs, while on the other 48
the test exhausts all individual choices and succeeds with two.
The audit draws each selected word and checks the resulting walk
on it and the full word. There are 305 more walk checks across
all requests, including 228 solver steps, 36 direct requests,
36 nested matching drawings and five full solver calls. These
tests verify unit steps, distinct vertices and the number of
contacts by index pairs. The universal result uses the proofs
and exhaustive comparisons above. External review and formal
verification are pending.

## Reproduction

Run from SquareFold with assertions enabled. The two circle
verifiers below use undefined-behavior checks. The large count
generators were run with optimized C++17 builds. The S128
fourteen-pair lemma is a prior input, with its own reproduction
steps in [S128](CENTER_CIRCLES.md).

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined center_circles.cpp -o .scratch/centers130
.scratch/centers130 --blocked >.scratch/blocked.words 2>.scratch/blocked.log
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined blocked_centers.cpp -o .scratch/blocked
.scratch/blocked <.scratch/blocked.words
clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined replay_blocked_centers.cpp -o .scratch/rblocked
.scratch/rblocked
clang++ -O3 -std=c++17 lift_units.cpp -o .scratch/lift_units
clang++ -O3 -std=c++17 lift_edges.cpp -o .scratch/lift_edges
python3 check_blocked_counts.py
python3 replay_blocked_counts.py
python3 audit_blocked.py
~~~

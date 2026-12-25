# Eleven pairs on fourteen units

**S142 theorem.** Let \(m\le M\) count the H sites on the two
index parities in a finite linear HP word on the ordinary
four-neighbor square lattice. [The solver](solve.py) constructs
a self-avoiding unit-step walk in deterministic polynomial time.
Both ends are free. Let \(V\) count its adjacent nonconsecutive
H pairs and let \(v\) be the optimum.

If \((m,M)=(28,30)\), then \(V\ge21\), with arbitrary spacings
and end letters. By [S141](ENDS_58.md) this gives
\[
                  V\ge (69/200)v
\]
except possibly at **\((m,M)=(28,29)\)**. Failure would require
\(v=58,\ V=20\), both ends H on the smaller parity and all
available contact sides used on every H in every optimum walk.
By [S83](SWING.md) at least one HH backbone edge is necessary.
No failure is known. The unrestricted \(10/29\) result of
[S137](BUDGET.md) continues to hold without additive loss.
The general three-eighths goal remains open.

## 1. Two matching thresholds

Use the setup of [S130 Section 1](BLOCKED_CENTERS.md#1-the-compatibility-graph).
On the even circle padded by four or five P sites take \(a\)
X centers with mutual circular spacing at least four. The other
parity supplies fourteen Y units, each a singleton or a pair at
distance two, with at most one singleton in each spacing-two
cluster. An X center is free if it is adjacent along the backbone
to no retained Y site. We may discard some Y units and use
newly free centers. Seek eleven nested opposite pairs as in
[S83](SWING.md#1-the-drawing-theorem).

**Lemma.** With fourteen Y units, eleven pairs exist if either
\(a\ge26\) with at least twelve free centers or \(a\ge23\)
with at least thirteen free centers. At most two blocked
centers need to be recovered. If there are at most two Y
singletons, the S83 score is at least \(21\).

**Proof.** Make a circular word out of the free centers and Y
units. Count unweighted opposite pairs first. A word with
fewer than eleven nested pairs is deficient. From each Y token
we can use a place to replace it with a blocked X, discarding
the unit. A center touching two units uses the last place of
one token and the first place of the next. Each token gets
two places. S130 proves that actual blocked centers can be
represented by disjoint places in the indicated order, even
for singletons. Keep a replacement as a vertex if the new
order is deficient. Join two vertices if the places are
disjoint and performing both replacements still leaves a
deficient order. If one or two recoveries never suffice, all
\(a-t\) blocked centers must form a clique, where \(t\) is
the number free.

The following table is exhaustive up to rotation. The third
column is the maximum clique number over deficient orders.

| Free centers \(t\) | Deficient orders | Maximum clique | Largest \(t+\) clique |
|---:|---:|---:|---:|
| 11 | 69,768 | 26 | 37 |
| 12 | 18,728 | 13 | 25 |
| 13 | 1,674 | 9 | 22 |
| 14 | 86 | 4 | 18 |
| 15 | 2 | 3 | 18 |
| 16 | 0 | — | — |

For more than sixteen free centers use just sixteen. At twelve
through fifteen, compare the last column with \(a\). Under
the stated hypotheses the clique is impossible. Removing whole
units preserves the cluster condition. The S83 drawing earns
four half contacts per pair against a double and three against
a singleton. It earns at least \(44-2=42\) half contacts.

Two independent exhaustive calculations give the table.

* The [generator](center_circles.cpp) starts with eleven X and
  fourteen Y. For \(r\) runs of each color, rotate the X
  composition to a lexicographically largest one and keep every
  Y composition. For \(r<11\) there are
  \(\binom{10}{r-1}\binom{13}{r-1}/r\) choices, since a repeated
  X composition would have a period multiplier dividing eleven.
  For \(r=11\) take the all-one X list with every Y composition.
  This gives 178,556 choices in all. Remove orders with explicit
  matchings. [The interval calculation](blocked_centers.cpp)
  checks the remaining orders by removing either end of a circular
  interval or pairing its opposite ends. Grow the deficient
  orders by inserting X before each Y, then normalize by rotation.
  Deletion of an X preserves deficiency, so no order is missed.
  The longest path bound in the order of the places required
  nine refinements by clique search. The calculation used
  11,467,315 matching tests and 227,584 search nodes.
* [The replay](replay_blocked_centers.cpp) uses X weight 14
  and Y weight \(-11\). Every order at the initial counts
  has exactly one rotation with strictly positive proper
  nonempty prefix sums, by coprimality and cutting at the
  minimum. There are \(\binom{25}{11}/25=178,296\) rotations.
  Check every cut by longest common subsequence with its
  reversed complement, at threshold 22. This equivalence is
  proved in [S130 Section 3](BLOCKED_CENTERS.md#3-two-independent-checks-of-the-table).
  Insert X at every position and merge rotations. The separate
  graph construction and clique search used 8,401,052 subsequence
  tests and 5,603,239 search nodes.

## 2. Combining retention and matching

Group the sites of each parity as in [S132](RETAIN.md), placing
the singleton first in every odd cluster. Name the counts \(N,L\)
and double counts \(x,y\) so \(a=N-x\ge b=L-y\). Use the \(a\)
alternate X centers. Suppose the comparison gives lower isolated
totals \(E,F\), using \(P,Q\) represented runs, and at most \(d\)
isolated X sites off the fixed centers. Put
\[
 T=\max(E-d,a-L+F),\qquad D=a-b+\lceil(F-Q)/2\rceil .
\]

**General rule.** Suppose a matching lemma needs \(a\ge a_0\),
at least \(c\) free centers, and \(z\) retained Y units including
at least \(w\) doubles. Then it applies if
\[
 a\ge a_0,\quad b\ge z,\quad \max(T,D)\ge c,\quad
                        y\ge w+(c-T)_+.                         \tag{1}
\]
Indeed the actual number \(t\) free against all Y units is at
least \(T\). If \(t<c\), S132 (2) frees \(c-t\) centers
simultaneously by deleting just the first site of one double
each, since \(D-t\ge c-t\). Each remaining second site starts
a new cluster, and no unit disappears. This costs at most
\((c-T)_+\) doubles. Retain \(z\) units preferring doubles.
Discarding units preserves freedom and cannot merge clusters.
This proves (1) for arbitrary counts.

Use (1) on the three rows below. The last row uses only the
twelve-pair conclusion of [S132 Section 3](RETAIN.md#3-thirteen-free-centers-and-sixteen-partners).
Its compatibility calculation permits singletons with two places
each. Six singleton partners cost at most six half contacts.

| \(a_0\) | \(c\) | \(z\) | \(w\) | Pairs | Minimum half contacts |
|---:|---:|---:|---:|---:|---:|
| 23 | 13 | 14 | 12 | 11 | 42 |
| 26 | 12 | 14 | 12 | 11 | 42 |
| 24 | 13 | 16 | 10 | 12 | 42 |

## 3. The 28,30 comparison

At exactly these counts the [solver step](concentration.py)
now requires 21 contacts, keeping all sites. Use the S141
linear constructions with S94 request \((30,21)\). These include
S83 nested matching, the S105 and S106 insertion searches and
the S85 interval search as needed. No early exit can miss the
request since \(26\cdot21\ge9\cdot58\) and
\(100000\cdot20\ge34622\cdot58-105332\). The only direct return
before these candidates is the exact three-arm case in S101.
The procedure is polynomial. No other input changes.

Assume failure with \(t=20\). Apply [S140 Section 2](EXCEPT.md#2-constructing-the-walk-and-testing-failure)
to selected counts 28,30 with both table limits 20 and \(h=11\).
As in S141 use the 15-free row of S132 whenever applicable.
Both calculations verify \(a>b\) before the detailed stage.

Here the selected HH edge count \(u\) can reach 28. Use
\((N-u)_+,(L-u)_+\) as the initial isolated totals, because
each edge spoils at most one site on each parity. If either
lower total is zero, the initial lower bound on the sum of
pairwise minima is zero. The replay simply skips this
tightening. In [S132 step 4](RETAIN.md#5-the-exhaustive-comparison)
both detailed totals are positive whenever further run tests
are needed, as checked in both programs.

For each represented-run count pair apply (1) in addition to
the S140 tests. The remaining profiles all violate the run
inequalities there. This contradicts failure.

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 3,947,126 | 7,860,274 |
| Pairs of double counts | 254 | 240 |
| Initial tests with a zero lower total | 7 | 7 |
| Cases entering detailed comparison | 1,451 | 2,505 |
| Detailed parameter tuples | 459 | 459 |
| Largest detailed directed count | 14 | 14 |
| Detailed profiles before pruning | 45,537,304 | 45,537,304 |
| Tuples compared with Python | 127 | 127 |
| Distinct final run tests | 4,670 | 38,301 |
| Unresolved | 0 | 0 |

The [unit program](check_fourteen.py) uses (1) directly. The
[edge program](replay_fourteen.py) tries the number of removed
first sites, requiring 42 half contacts and, for a positive
number, \(2(a-b)+F-Q\ge2c-1\). These are the separate incidence,
credit and run calculations of S140.

## 4. Adversarial tests and reproduction

[The audit](audit_fourteen.py) verifies 3,311 common incidence
bounds, 16,002 short-word orientations and 56,034 relaxed run
choices. It checks 96 physical layouts from deficient orders.
The following additional order starts with thirteen free X
centers and fourteen Y units.

~~~
XXXXXXXXXXYYYYYXYYXYXYYYYYY
~~~

Use zero-based positions. Give units 10 and 11 one site each.
Flank each double at 16,17,19,21,22 with a blocked center on
each side. There are 23 centers. No individual recovery
suffices. Of the 45 possible pairs of blocked centers, 29 give
eleven nested matches. All 29 were drawn on the selected sites
and checked again after restoring every H. Including 64 solver
steps, 64 direct requests and four full solver tests, all 382
walk checks passed with 10,557 contacts counted directly.
The exhaustive comparisons prove the result. External review
and formal verification are pending.

Use the builds of the four S140 helpers in [EXCEPT.md](EXCEPT.md).
Run in SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch/s142
for src in center_circles blocked_centers replay_blocked_centers
do
    clang++ -O3 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined "$src.cpp" -o ".scratch/s142/$src" || exit 1
done
.scratch/s142/center_circles --eleven > .scratch/s142/eleven
.scratch/s142/blocked_centers --eleven < .scratch/s142/eleven
.scratch/s142/replay_blocked_centers --eleven
python3 check_fourteen.py
python3 replay_fourteen.py
python3 audit_fourteen.py
~~~

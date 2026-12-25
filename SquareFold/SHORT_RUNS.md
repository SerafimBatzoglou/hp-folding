# Excluding simultaneous equality by counting runs of consecutive H sites

**S99.** For a finite linear HP word write \(m\le M\) for the counts of
H sites on the two index parities. A fold is an injective unit-step walk
on the ordinary square lattice with free ends. Its score counts adjacent
H pairs whose indices are nonconsecutive. Let \(V\) be the score returned
by the polynomial algorithm [solve.best](solve.py).

**Theorem.** On every word,
\[
 V\ \ge\ \max\left\{
     \left\lceil\frac{9\,\mathrm{OPT}}{26}\right\rceil-1,\quad
     0.34622\,\mathrm{OPT}-1.05332\right\}.
\]
The first bound loses at most one whole contact at a ratio of \(9/26\).
The second improves [S94](INNER_TURN.md) at the same leading coefficient.
Retain the larger leading coefficient \(0.34750\) with loss \(2.495\)
from [S98](ONE_SPONSOR.md). The following guarantees hold **without
subtraction**.

| Sufficient condition | Fraction of optimum |
|---|---:|
| \(m=27\) or \(m\ge39\) | \(47/140\) |
| \(m\ge78\) | \(34\%\) |
| \(m\ge156\) | \(34.3\%\) |
| \(m\ge403\) | \(34.5\%\) |
| \(m\ge659\) | \(34.6\%\) |

The full three-eighths goal remains open. We give a finer description
of the outstanding cases for \(47/140\) in Section 4.

## 1. Two readings and their long entries

Follow [S94 Sections 1 and 2](INNER_TURN.md) on any selection with
positive counts \(N,L\) of X and Y sites of opposite index parities.
An unselected H is ignored for counting, and all letters are drawn.
On the even circle padded with four or five P's, read X forward and
Y backward, then reverse both. In each reading, group maximal clusters
of a single parity at spacing two into doubles, with one singleton
**first** in each odd cluster. The counts \(a,b\) of X and Y units
are independent of the reading.

In coordinates oriented along X, each selected Y at \(p-1\) followed
by a selected X at \(p\) marks both sites. Write \(q_+,q_-\) for the
numbers of such edges in the two readings, and \(u=q_++q_-\).
Write \(G\) for the total extra credit in half contacts in one
reading, as in S94. For \(V_*=\max(2,V)\) in the ordinary comparison,
\[
 2(a+b)V_*\ \ge\ NL+2ab-(a+b)-2u+G,\qquad G\ge4q-11. \tag{1}
\]
The first inequality refers to the drawings for this selection. For
an arbitrary selection one can take \(V\) here to be the best score
among these drawings. An early return reaching three eighths against
a valid upper bound suffices separately for all conclusions about OPT.

We improve the joint estimate to
\[
                       \max(G_+,G_-)\ge2u-10.                 \tag{2}
\]
If the mark counts differ, the larger is at least \((u+1)/2\)
and (1) suffices. If they agree, failure requires \(G_+=G_-=4q-11\)
by integrality. The S94 minima and the quadratic bound there restrict
\(q\) to 5, 6 or 7.

Call a marked first site long if the previous site of its parity in
its reading is absent two steps earlier. Count maximal linear runs
of consecutive selected H sites with at least two members, and let
\(s\) be their number. Over the two readings there are exactly
\(2s\) long marked first sites. Indeed each directed edge marks an
endpoint long precisely when the site across the other endpoint
is absent. Equivalently the other endpoint is an end of its run.
At a run of length two both ends contribute on the same edge.
An internal site cannot contribute. The padding prevents any wrap.

We claim that equality in (1)'s credit bound at \(q=5,6,7\) permits
at most two long marked first sites per reading. Here is the complete
small refinement of the S94 calculation. Use its notation
\((f,c,i,A),(g,d,j,B)\) for the counts of fully marked doubles,
short first-only doubles, second-only doubles and long first-only
units on the two sides. Let \(F_X,F_Y\) count **long** fully marked
doubles. The number sought is \(A+B+F_X+F_Y\).
In S94 equations (5) and (6) replace \(n_X,n_Y\) by these actual
counts, with
\[
 (d-A)_+\le F_X\le f,\qquad (c-B)_+\le F_Y\le g.
\]
Indeed a distance-three short opening can use only short entries,
so the subtractions in (5) remain valid. Each long fully marked
double against a short first-only double receives two credits by
the [S91 table](MATCHED_EDGES.md). Thus the terms \(F_Xd+cF_Y\)
in the second-credit count are valid and disjoint from the other
products there. Nothing else in (6) changes.

Enumerating the S94 nonnegative integer counts subject to its (4),
\(e\ge c+d\), and these two intervals gives the following numbers
of ordered profiles still permitting equality.

| Marks per reading | 0 long | 1 long | 2 long | 3 or more long |
|---|---:|---:|---:|---:|
| 5 | 2 | 6 | 2 | 0 |
| 6 | 0 | 4 | 1 | 0 |
| 7 | 1 | 2 | 1 | 0 |

The [first check](check_short_runs.py) chooses the long counts after
enumerating the unit types. The [replay](replay_short_runs.py) chooses
the short fully marked counts after enumerating the edge incidences.
Using the S94 lower bound before this refinement to skip strict cases
is valid since that bound holds independently. Therefore simultaneous
equality requires \(1\le s\le2\).

## 2. A check on at most two runs

Retain only the following credits in a reading. Every pair of units
appears once in the symmetric product.

* On an overlap use two at inward distance one, and three at inward
  distance three, increased to four at distance three if both doubles
  are fully marked. These are the net credits of S94.
* On any other pair with **both first sites marked**, use the S91
  bonus unless the outside distance is one or three. In those two
  cases count zero. In every other case the bonus is safe even at an
  opening, where [S92](OUTER_CAP.md) gives two. Among first-marked
  pairs the bonus is two except when a short first-only double meets
  a unit with a short first mark, in which case use one.
* Count zero elsewhere.

An overlap belongs to a single run by the compulsory consecutive
sites of S94. For two first-marked units at outside distance one
the first sites are themselves consecutive. At outside distance
three their two marks force the intervening sites to be selected.
Thus all exceptions to the ordinary first-marked product are local
to one run. This also shows why the exact distances **between**
runs are immaterial to this lower bound.

For a run indexed \(0,\ldots,n\) record \(n\), the parity class
of site 0, and the lengths of the spacing-two continuations of
the endpoint parities outwards to the left and right. Allow the
continuations to enter another run. Only their parities are needed.
To see this, consider a marked site in one arm's reading. Its
position in its unit is determined by grouping from the far end
of its own cluster. If the number of sites remaining after it
in the cluster is odd it starts a double. Otherwise it is second
if a preceding cluster site exists and a singleton if none exists.
For a mark at distance \(j\) from the entering end of the run,
\(1\le j\le n\), a preceding cluster site exists exactly when
\(j\ge2\). At \(j=1\) that site would be immediately outside the
run. The count remaining is
\[
  \left\lfloor(n-j)/2\right\rfloor+
      {\bf1}_{\,j\equiv n\bmod 2}\cdot
      (\text{continuation length at the far end}).
\]
Indeed the other parity cannot continue through the absent site
just beyond that end. If the site starts a double, the second
site is marked exactly when \(j+2\le n\). If it is second, its
mate is marked exactly when \(j\ge3\). Consequently no marked unit
takes marks from two different runs. An unmarked mate beyond a
run boundary cannot supply an additional mark for this unit.
These facts apply in each direction separately.

Enumerate positive compositions of \(2q\) into one or two parts
\(n_i\), both possible starting parities per run and both continuation
parities per end. Discard unequal directional edge counts. The
continuations of distinct runs may be dependent, so trying every
choice enlarges the family. For each profile take the larger of the
two retained totals. The minima are as follows.

| \(q\) | One run | Two runs | Required for equality |
|---|---:|---:|---:|
| 5 | 11 | 12 | 9 |
| 6 | 14 | 15 | 13 |
| 7 | 22 | 20 | 17 |

The first check constructs local unit lists with continuation
lengths 0, 1, 2 and 3, representing zero and positive lengths
of both parities, and tests 24,672 profiles including repetitions.
The replay uses only parity bits and the displayed formula.
It sums overlap credits directly from the edges. A second-second
edge gives one distance-three overlap. A mixed edge with a singleton
gives two credits. Two mixed edges on fully marked doubles represent
the same distance-one overlap, so each gets one. All these overlaps
are excluded from the remaining first-marked product. The minima
exclude simultaneous equality and prove (2).

## 3. Integral comparisons for ordinary inputs

Each contact uses both index parities. A nonterminal H has capacity
two and a terminal H has capacity three, so
\(U=2m+1+[M>m]\ge\mathrm{OPT}\). If counts tie one parity has at
most one terminal H. Take [S16](UNIVERSAL.md) at \(m\le16\).
Use S94 and S98 for selections in their three-eighths surplus
ranges. Otherwise select the first \(m\) H sites of the smaller
parity and the first \(m+[M>m]\) of the other. Order the names
so \(a\ge b\).

We use the [finite comparison in S94](INNER_TURN.md#3-finite-comparison)
with two changes. To exclude \(V\le t\), apply (2) to require
\[
             J=NL+2ab-(2t+1)(a+b)\le10 .
\]
Also, if \(v\) directed edges touch the fixed spaced X centers,
their **X** endpoints are at least four apart and their Y
endpoints are at least four apart. No two such endpoints share
a unit on either arm. Hence
\[
                     v\le\min(q-f,q-g).
\]
Use this stronger condition in the table \(g(q,x,v)\) of S94 (8).
The same monotonicity in \(v\) holds. The other inequalities of
S94 (7), (8) and its flag test are unchanged. In particular the
algorithm keeps the interval search for the first inequality of
[S91 (3)](MATCHED_EDGES.md) when the other drawings fall short.

The needed score in the ordinary comparison is
\[
 W=\max\{\lceil9U/26\rceil-1,\quad
                 \lceil(34622U-105332)/100000\rceil\}.
\]
For \(17\le m<512\) first use the S94 ceiling of \(0.34622U-1.081\),
its \(47/140\) bound against \(U\) for \(m\ge39\), and S98's
strict \(V>0.694m-1\) for \(m\ge256\).
The only new tests \(t=W-1\) are at
\[
         U=55,\quad 58,\quad 107+26j\quad(0\le j\le15).
\]
They are all in the finite range of S94. In particular the targets
at \(U=55,58\) are 19 and 20. The first check processes 311,616
unit profiles and 54,356 inventories. The replay processes 616,994
edge profiles and 107,229 inventories. The latter tests the two
orientation capacities separately and asks if their sum can reach
the required number of incident edges. Both leave zero cases.
For \(m\ge512\) S98 gives \(V>0.6945m-1\), enough for both bounds
at \(U=2m+2\) by direct comparison at 512 and of slopes thereafter.

## 4. Multiplicative consequences and audit

For each of \(m=17,\ldots,1023\) and both values of \(U\), take
the largest of \(W\) and the earlier bounds just used, including
the S98 bound from 512. The two scripts check the table at the
start of this note by integer arithmetic or exact fractions. From
1024 onward \(0.6945m-1\ge0.346(2m+2)\).

For a possible failure of \(47/140\), [S83](SWING.md) excludes
all words without HH. The remaining necessary conditions are

| \(U\) | Necessary \(\mathrm{OPT}\) |
|---|---|
| \(36,39,\ldots,78\) in steps of three | \(U\) |
| \(37,40,\ldots,52\) in steps of three | \(U-1\) or \(U\) |

Indeed the computed lower score \(v\) suffices as soon as
\(47\,\mathrm{OPT}\le140v\). The first check verifies these
exclusions directly. In the first row both chain ends must be H.
For tied counts they must have opposite parities and for unequal
counts both must have the minority parity. Each statement follows
from the capacity inequality. Thus **for every word with \(m\ge26\)
having a P endpoint, \(47/140\) holds**. None of the listed
possibilities constitutes a counterexample.

For clarity, the resulting unconditional multiplicative bound for
this implementation alone is **at least 12/37**. In the two progressions
the minimum of the proved \(v/U\) occurs at \(U=37\), where the
a one-third guarantee against that capacity needs 13 and the bound gives 12. For comparison, the
published benchmark is one third
([Istrail and Lam, Theorem 3.9](https://cs.brown.edu/courses/csci2840/spring-2025/resources/ch2/istrail_lam.pdf#page=19)).
The new proof does not give a uniform improvement on that benchmark.

[The physical audit](audit_short_runs.py) compares the local counts
in both implementations with full unit lists from the original
indices. It checks the long-entry identity, the refined S94 estimate,
the incident-edge bounds and the actual symmetric plan values.
It includes every binary word through length 13 with HH, long
flanks, single-P gaps joining distinct runs, randomized words and
examples with prescribed unit counts. On 31,972 readings the two
local implementations agree with the full-index calculation. The
audit also verifies injectivity, steps and scores of 140 constructed
walks with 10,117 contacts. The combined solver passed all 65,520
comparisons with exact optima at lengths 4 through 15, with a minimum
observed ratio of one half on positive optima. This finite observation
does not extend the theorem. External mathematical review and formal verification remain
pending.

Run with assertions enabled from SquareFold.

~~~sh
python3 check_short_runs.py
python3 replay_short_runs.py
python3 audit_short_runs.py
python3 check_inner_counts.py
python3 replay_inner_counts.py
# After generating the exact tables as in STATUS.md
python3 check_small.py 15
~~~

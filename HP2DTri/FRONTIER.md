# Two columns of backtracking give an asymptotic two thirds

**T7.** For every finite HP word with \(h\ge1\), the polynomial-time
[frontier algorithm](frontier_fold.cpp) constructs a self-avoiding
triangular-lattice fold with score S satisfying
\[
          3S\ \ge\ B-7\ \ge\ 2\,\mathrm{OPT}-14,
       \qquad B=4N-R-L.
\]
In the [notation of the previous proof](ENDS.md#1-target),
\(N=h-1\), R counts runs of zero gaps between H's, and L counts
gaps with two or more P's. The second inequality uses (1) there.
In particular, the additive loss from two thirds is at most
\(14/3\) contacts. Also **\(8S\ge5\,\mathrm{OPT}\) whenever
\(h\ge72\)**. Indeed
\[
              6(8S-5\,\mathrm{OPT})\ge B-217,
\]
and \(B\ge3N\) since the zero runs and the long gaps require
distinct flags. The right side is at least −4 for \(N\ge71\).
Use the straight fold if there are no H's.

This strengthens the asymptotic result of [T6](RATE.md). One
can retain the [all-length 3/5 guarantee](ENDS.md) by taking the
better of the two algorithms. Two thirds with zero loss remains
open here.

## Geometry

The H sites lie on the three rows of heights −1, 0, 1. Begin at
the origin with the initial P tail coming in along the negative
horizontal axis. Each transition builds one gap and its next H.
Keep the rightmost reserved column F, initially zero. X coordinates
in [the code](frontier.hpp) are measured from the current H,
with no translation in y. The chain may turn back into either of
the previous two columns.

For a zero gap take a direct step. For a singleton use two steps
through a P site off the middle row. For a long gap first choose
a three-step route through adjacent P sites A,B on the same strict
side of the axis. Both have absolute height 1 or 2. Reserve their
vertical outward rays. Here is the rule for realizing any length
\(n\ge2\) with the same first and last P.

* In different columns, use the two rays with equal lengths
  for even n. For odd n add a site to the first ray if
  \(A+u\) is adjacent to B, otherwise to the second. Here u is
  the outward unit vertical direction. Of the two possibilities
  \(A+u\sim B\) and \(B+u\sim A\), exactly one holds for the
  four nonvertical directions. Go out from A and return to B.
* In the same column x, write s for the sign of the side.
  Reserve also the ray at \(C=(x+s,2s)\), adjacent to both
  \((x,s)\) and \((x,2s)\). For n equal to two keep A,B.
  Otherwise use the site at height s and an ordinary two-ray
  route of length \(n-1\) between C and the site at height
  \(2s\), in the required order. This route stays at absolute
  height at least two and avoids the shallow site.

All routes are simple. Taking the union of reservations within
one move permits the two nested rays in the second case. We
check that the H endpoints avoid these reservations, that the
next H is new, and that the new P reservations do not meet
any earlier sites or reservations. These tests use just the
five rows of heights −2 through 2. Outside those rows a collision
could only be between two outward rays on the same side and
in the same column, already visible at absolute height two.

Every new site and reservation has x coordinate at least \(F-2\).
Update F to the larger of F and the greatest new x coordinate.
Require the new H to be in the last three columns of this updated
range. The extra restrictions in the function called compact
require the central site of a column to be filled before dropping
the column and require any reserved site at depth two to have
an occupied or reserved site at depth one in its column.
These only restrict the choices of the construction.

Store the reserved and occupied sites in the three columns from
\(F-2\) through F and the H sites in **four** columns from
\(F-3\) through F. Also store current height and relative F.
The extra column suffices for every future neighbor count. More
distant sites can never affect a move because F never decreases.
Initially mark the two negative middle-row sites as reserved
regardless of the length of the initial tail. Require the final H
to be at F, so its trailing P's can step right along its row.
These facts prove injectivity for every accepted walk.

The edge reward is the number of H neighbors of the new H among
old H sites, less one for a zero gap. Each contact is counted
once on arrival at the later H. All tests and rewards are unchanged
when a long gap changes length.

## Finite graph and construction

Enumerate reachable states from the starting state, storing
physical moves for each of the three flags. This gives 177,944
states. They can be compressed by starting with the two terminal
statuses and repeatedly subdividing a class by the following
signature. For every flag and target class, list the largest
reward to reach that class, distinguishing missing edges.
The process stabilizes since classes only split. There are
3,174 final classes. The code rechecks the terminal status
and the entire final table of maximum rewards for **each**
physical state. Thus a path in this smaller graph lifts to
a physical walk of the same score from any representative of
its starting class.

Use backward dynamic programming on the smaller graph. For the
empty suffix the value is zero on terminal classes, infeasible
elsewhere. For a nonempty suffix maximize the first reward plus
the remaining value. Store the choices and lift them from the
initial physical state. Reading out the P routes takes time
linear in their total length. The graph and its degree are
constants, so the running time is linear on a word RAM.

## Certificate for all suffixes

A profile for a suffix gives lower bounds on \(3S-B\) indexed
by starting class. Here S counts just the additional contacts to
be earned and B counts just the suffix flags, with zero runs
counted at their **right ends**. A missing coordinate gives no
promise. Tag the suffix by whether its first flag is positive.
Tag the empty suffix positive, with the terminal values above.

When prepending a flag x to a suffix tagged p, the charge is
\[
          c=4-[x=L]-[x=0\ \text{and}\ p].
\]
This is exactly the increase of B. For each state i the updated
offer is the maximum, over its x-edges to j of reward r with a
present continuation, of \(3r-c+V(j)\). This monotone update
permits replacing a profile by any coordinatewise weaker profile
of the same tag.

The [checker](frontier_cover.cpp) generates candidate profiles by
deleting values below −18 and capping values above 22, keeping
minimal profiles of each tag. Its final test uses neither truncation
nor the search's pruning decisions. It includes the empty profile
and checks all of the following directly.

1. Every profile promises at least −7 at the initial class.
2. For each profile and each prepended flag, the actual update
   covers at least one listed profile with the correct new tag.

There are 1,931 profiles plus the empty seed, giving 5,796
inclusions. The minimum is −7. Inducting from right to left
proves the bound for every word of flags, including feasibility
of the claimed fold.

## Replay

Use C++20 and Python 3.10 or later with assertions enabled.

```sh
mkdir -p .scratch
c++ -std=c++20 -O3 -Wall -Wextra frontier_cover.cpp -o .scratch/frontier_cover
c++ -std=c++20 -O3 -Wall -Wextra frontier_fold.cpp -o .scratch/frontier_fold
.scratch/frontier_cover
python3 -B frontier_check.py .scratch/frontier_fold
```

The executable accepts one HP word per line and writes the score
followed by x,y coordinate pairs in chain order. The [geometry
replay](frontier_check.py) independently checks 10,097 walks by
distinctness, step distances and direct contact counts. It includes
all flag strings through eight gaps, arbitrary-tail regressions,
long odd and even detours and the periodic T6 obstruction. This
is a computer-assisted proof using a shared move implementation.

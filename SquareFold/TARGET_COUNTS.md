# Matching the selected H counts to the integer contact target

**S103.** The input is a finite linear HP word. Both ends are free.
The score of an injective unit-step walk in the four-neighbor square
lattice counts adjacent H pairs at nonconsecutive indices. Let \(m\le M\)
count the H sites by index parity. Write \(V\) for the score of
[solve.best](solve.py). If the parities have H counts \(h_i\)
and numbers \(e_i\) of H ends, put
\[
 U_*=\min_i(2h_i+e_i),\qquad
 t=\lceil3U_*/8\rceil,\qquad d=4t-3m.
\]
Each contact uses a free edge on both parities, giving
\(\mathrm{OPT}\le U_*\). For a one-letter word the opposite parity has
capacity zero. Since \(2m\le U_*\le2m+2\), we have \(0\le d\le6\).

**Theorem.** Every word with \(m\le24\) or \(\mathrm{OPT}\le50\) satisfies the
three-eighths guarantee. On every word either of the following conditions
gives \(V\ge3\,\mathrm{OPT}/8\).
\[
 \begin{aligned}
 M&\ge\lceil1.208m\rceil+5+d+[d\ge4],\\
 M&\ge\lceil1.212m\rceil+4+d .
 \end{aligned}
\]
In particular the offsets **12** and **10**, respectively, work at all sizes
even without checking the ends. For the first offset this also follows
from the older bounds. The smaller offsets improve those bounds. When the smaller parity
has no terminal H, one has \(d\le3\), so offsets **8** and **7**
suffice. The specific sample sizes below are stronger still. For
example at \(m=29\) and no H end on the smaller parity it is enough
to have \(M=36\), even with arbitrary backbone HH. The previous
general surplus threshold there was 43.

In addition, the **35/104** guarantee of [S102](OPEN_CYCLE.md)
holds whenever \(M\ge m+3\), and whenever \(m\ge32,\ M\ge m+2\).
A possible failure must satisfy S102's full saturation and endpoint
conditions and one of the following count conditions.

| \(m\) | Possible \(M\) |
|---:|---:|
| 29 | 30, 31 |
| 32 | 33 |
| 35 | 36 |
| 38 | 39 |

None of these count pairs is known to yield a counterexample.
Three eighths remains open in general.

## 1. Selection and rounding

Apply [S101](PREFIX.md) through \(m=23\). At \(m\ge24\), select any
24 sites on each parity. Apply the identical S101 prefix projection,
unit search and spacing refinements at target
\(\lceil 3(2\cdot24+2)/8\rceil=19\). Of 320,320,101 prefixes,
232,069,791 closed by projection. Only 394 full lists reached the
unit search with 13,496 nodes. The 471 refinements took 30,463
nodes, terminating with 2,977 slide and 12,490 path certificates.
There were no failures. The independent scalar program rechecked
all 15,467 leaves. A sample of 96 literal walks passed the index-pair
audit. This proves the first assertion, since \(8\cdot19\ge3\cdot50\),
and covers \(U=54\) for 35/104 because \(104\cdot19>35\cdot54\).

For \(m\ge24\), try the
integer targets \(s=t,t-1,\ldots,\lceil3m/4\rceil\), in this order.
There are at most two. Take the first whose prescribed majority
count \(n\) is available. The table for each \(s\) uses
\(d=4s-3m\). For the additional 35/104 comparison use the final
table in Section 2 when applicable. Every one of the first targets
is at least that comparison's score at the five indicated sizes.

Use the first \(m\) sites of the smaller parity and the first \(n\)
of the larger. Unselected H's remain in the walk. On this selection
run the symmetric S94 cuts in both directions, plus the directed
constructions of [matched_edges.py](matched_edges.py) used in the
appropriate comparison below. The interval search of S85 is available
if the other constructions fall short. The actual implementation
keeps the existing candidates and skips the new drawing if the score
is already attained. Its one early exact return suffices against OPT.
All drawings use the original physical lengths with the padding
conventions of the respective proofs. Trying one additional selection
preserves polynomial time. The algorithm never computes OPT.

## 2. The finite range

For \(24\le m<256\), [the table](target_counts.py) gives the \(n\)'s
in increasing order of \(m\), then of \(s\). In four consecutive rows
starting at a multiple of four the possible \(d\)'s are \((0,4)\),
\((1,5)\), \((2,6)\), and \((3)\), respectively. Every entry satisfies
both upper bounds on the needed sample size in the theorem.

Here is the entire finite test. Take [S99 Section 3](SHORT_RUNS.md#3-integral-comparisons-for-ordinary-inputs)
with input counts \(m,n\) and failed score \(s-1\). Those inequalities
depend only on the selected sites, so no balance condition on \(m,n\)
is needed. More explicitly, name the counts \(N,L\) with \(a\ge b\)
units after grouping clusters at spacing two. Enumerate every possible
number of doubles on each side. If
\[
                NL+2ab-(2s-1)(a+b)>10
\]
then S99 already contradicts failure. The remaining cases all have
\(a>b\), checked directly. Apply [S94 (7) and (8)](INNER_TURN.md#3-finite-comparison)
with the S99 improvement requiring the marked units on **both** sides
to accommodate the incident spaced centers. The S93 flag comparison,
the two directed bounds and the symmetric comparison are all present
on the same selection. The solver includes the fixed-center construction
throughout this range. No surviving inventory satisfies these conditions.

We run the same proof for the extra comparisons with the following
values. The score is \(\lceil35(2m+2)/104\rceil\) in each case.

| \(m\) | \(n\) | \(s\) |
|---:|---:|---:|
| 26 | 29 | 19 |
| 29 | 32 | 21 |
| 32 | 34 | 23 |
| 35 | 37 | 25 |
| 38 | 40 | 27 |

The first row is redundant after the prefix calculation.
Together with S102, the table and the prefix result leave exactly
the five possible count pairs listed at the start.

## 3. Arbitrarily large inputs

For \(m\ge256\), use the least available sample
\(n=\lceil N_0m\rceil+o_d\) in the following table. Each row is
independently sufficient.

| Minimum \(m\) | \(N_0\) | \(o_0\) | \(o_1\) | \(o_2\) | \(o_3\) | \(o_4\) | \(o_5\) | \(o_6\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 256 | 1.212 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| 256 | 1.208 | 5 | 6 | 7 | 8 | 10 | 11 | 12 |
| 512 | 1.212 | 3 | 3 | 4 | 5 | 7 | 8 | 9 |
| 512 | 1.208 | 5 | 6 | 7 | 8 | 9 | 10 | 12 |
| 1,024 | 1.212 | 1 | 1 | 2 | 3 | 4 | 6 | 7 |
| 1,024 | 1.208 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| 4,096 | 1.208 | 4 | 5 | 6 | 7 | 9 | 10 | 11 |

Follow [S100 Section 3](OPEN_PAIRS.md#3-combining-the-bounds-at-every-size).
Normalize lengths by \(m\) and products by \(m^2\). Use \(z=1/m\),
\(Z\) the reciprocal of the row's minimum size, \(o=o_d\), and X the
majority with normalized count \(N\) between \(N_0+oz\) and
\(N_0+(o+1)z\). Y has count 1. Let \(a=N-x\) count X units and
\(b=(1+k)/2\) count Y units, with \(x\) X doubles and \(k\) Y
singletons. Failure implies a normalized score at most
\[
                    3/4+(d-4)z/4 .
\]
This is the only change to the assumed score. The earlier uniform
calculation used \(d=6\).

If \(a\le b\), the symmetric product suffices by S100. The lower
bounds \(N-1.125\) when \(a\ge3/4\) and \(1.25N-1.5\) otherwise
both exceed \(8z\), as verified at the row endpoints and at \(z=0\).
Here \(a\le b\le1\) and the normalized number \(u\) of selected HH
edges is at most 2, giving \(z(2(a+b)+2u)\le8z\). This argument
works after interchanging names in the symmetric cuts.

For \(a>b\) put \(\alpha=(d-2)_+\), \(a_0=N_0-x\),
\(a^+=N_0+(o+1)Z-x\). Use the following scalar allowance.
\[
 \begin{split}
 P&=1.5(a_0+b)-N_0-2a_0b,\\
 C(w)&=P+Z\big(\alpha(a^++b)/2+w-o(1/2+k)\big)_+ .
 \end{split}
\]
Indeed the failed score contributes \((d-4)(a+b)z/2\) beyond
the leading term in the symmetric bound. The floor costs
\((a+b)z\), giving \((d-2)(a+b)z/2\). Increasing \(N_0\) to \(N\)
decreases the allowance by \((N-N_0)(1/2+k)\). It follows that
all of S100 (3) hold with this \(C\). In addition \(C(10Z)\ge0\)
by S99's joint bound, which charges at most \(10z^2\) for the
net loss from HH in the better direction.

In S100 (4) use \(H=1,\ E=(a_0-1)(1+2k)\) as before, and replace
\(P_0\) by
\[
                    d(a^++x/2)+8u-o(1+2k).
\]
Indeed the \(4A\) loss in S100 (1) combines with the failed score
to cost \(dAz\), where \(A\le a^++x/2\) counts slots after splitting.
The split coefficient and rounding term are unchanged. Finally in
[S98 (12)](ONE_SPONSOR.md#surplus-selection) replace the correction
on the right of the unsplit comparison by
\[
              Z\big(\alpha a^++4u+2x-o(1+2k)\big)_+ .
\]
The unsplit price loses \(2a\) in original units, so the combined
coefficient is \(d-2\) before discarding any negative part.

These substitutions leave the box argument of S100 unchanged.
The [first calculation](check_open_counts.py) quarters rectangles
and uses successive upper bounds. The [replay](replay_open_counts.py)
bisects the longer side and solves the quadratic constraints for
both branches of the positive part. Both round outward with integers.
Each excludes the entire domain for every row and every \(d\).
The 49 comparisons took 183,321 and 158,255 boxes, respectively.

## 4. Audit and reproduction

The finite test enumerated 3,078,953 unit inventories and 311,616
profiles for the 406 sample sizes. The separate implementation
enumerated 3,057,320 inventories by numbers of doubles and 616,994
profiles by directed backbone edges, and tested how many spaced
centers could be incident to those edges. The extra five comparisons
used 1,611 and 1,533 inventories. None survived. The S103 physical audit
verified sample choices for 2,187 boundary cases and checked 130 walks
with 6,708 contacts. [S104](JOINT.md) updates the tested sample
sizes and reports the new audit totals. All 65,520 small-word regression comparisons
against exact optima through length 15 passed.

Two defects in earlier replay implementations were found and fixed.

* In the S94 replay a local product value reused the name of the
  switch controlling whether to require both marked-unit counts in
  S99. Separating the variables restores the two intended modes.
  Both S94 and S99 passed the corrected comparisons.
* The S98 and S100 replays used twice the intended offset deduction
  in twice the symmetric allowance. The coefficient of \(oz\) in
  the doubled expression is \(-(1+2k)\). The first calculations
  already used the correct coefficient. Rechecking all nine affected
  surplus bounds gave no failures. The corrected box totals appear
  in [S98](ONE_SPONSOR.md) and [S100](OPEN_PAIRS.md).

These are computer-assisted results. Independent code checks do not
constitute external review or formal verification.

Run from SquareFold with assertions enabled.

~~~sh
mkdir -p .scratch
clang++ -O3 -std=c++17 check_prefix.cpp -o .scratch/prefix
clang++ -O3 -std=c++17 replay_prefix.cpp -o .scratch/replay_prefix
.scratch/prefix 24 24 trace >.scratch/prefix24.out 2>.scratch/prefix24.leaves
python3 -c 'from audit_prefix import verify_files, Random; verify_files((24,), [24], Random(24103))'
python3 check_target_counts.py
python3 replay_target_counts.py
python3 audit_target_counts.py
python3 replay_inner_counts.py
python3 replay_short_runs.py
python3 replay_one_counts.py
python3 replay_open_counts.py
# With the exact tables described in STATUS.md
python3 check_small.py 15
~~~

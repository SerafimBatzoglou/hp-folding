# Two parity inventories left at optimum 58

**S141 theorem.** For every finite linear HP string on the
four-neighbor square lattice, let \(m\le M\) be the two numbers
of H sites by index parity. [The deterministic polynomial-time
algorithm](solve.py) returns an injective unit-step fold, with
both ends free. Let \(V\) count nonconsecutive adjacent H pairs
in that fold and \(v\) denote the optimum. We have
\[
                 V\ge(69/200)v
\]
unless **all** of the following hold.

* \(v=58,\ V=20\).
* \((m,M)=(28,29)\) or \((28,30)\).
* Both ends are H on the parity with 28 H sites. In every
  optimum fold every such H uses all its available contact
  sides. At \(M=29\) every H on the other parity does too.
  At \(M=30\) that parity has exactly two unused contact sides
  in total.

These are necessary conditions only. No failure is known.
[S137](BUDGET.md) still gives \(10/29\) unconditionally, with
no additive loss. The unrestricted three-eighths goal remains open.

## 1. Three linear requests

By [S140](EXCEPT.md) the only optimum left is 58, with
\(U=2m+1+[M>m]\) between 58 and 60. We will prove 21 contacts
at \(m=29\) and at \(m=28,\ M\ge31\). Use the following pairs
of selected counts, now allowing more than one extra H.

| \(U\) | Input counts | Selected counts |
|---|---|---|
| 58 | \(28,M\ge31\) | \(28,31\) |
| 59 | \(29,29\) | \(29,29\) |
| 60 | \(29,M\ge30\) | \(29,30\) |

Keep the first indicated number of H sites on each parity.
Treat the others as P, without changing any positions. Use
[the linear searches](concentration.py) of S140 with requested
score 21 and the larger selected count as the first parameter
of S94. This includes the S85 interval search when needed. In
particular there is no test on a cycle through the two ends at
59. The S99 skip cannot apply since
\(26\cdot21\ge9U,\ 100000\cdot20\ge34622U-105332\).
At \(m=29\) the degree bound lies between 58 and 60, so stopping
at \(69/200\) against it requires 21. At \(m=28,\ M\ge31\)
require 21 explicitly even if the degree bound is smaller.
Restoring the other H sites can only increase or preserve the
score. The operations are polynomial.

## 2. Proof of the requests

Use [S140 Section 2](EXCEPT.md#2-constructing-the-walk-and-testing-failure)
at the three displayed **selected** count pairs with \(t=20\),
preliminary and detailed limits 20, and \(h=11\). The S127
comparison uses \(N,L\) separately. Its incidence, insertion
and matching arguments do not require that the counts differ
by at most one. In particular [S109](SLOTS.md) already uses
a selection with two extra sites. Both checks verify strict
unit-count inequality \(a>b\) and \(u<m\) before using positive lower isolated totals.
The extra test here is the following.

Let \(d\) bound the number of isolated X sites off the fixed
centers, and \(E,F\) be the lower isolated totals. Put
\[
                 T=\max(E-d,a-L+F).
\]
At least \(T\) centers are free by [S132 Section 2](RETAIN.md#2-a-count-for-retained-sites).
If \(a\ge26,\ b\ge15,\ y\ge13,\ T\ge15\), keep 15 Y units,
preferring doubles. This leaves at most two singleton tokens
and at least 15 free centers. Apply the 15-free row of
[S132 step 5](RETAIN.md#5-the-exhaustive-comparison). To recall
why it works, the [S131 compatibility table](TWELVE.md) gives
at most 25 total centers in a deficient circle with 15 free
centers, at most 21 with 16 or 17, and no deficient circle
with 18. The two available places per Y unit suffice also for
a singleton. Hence twelve nested pairs are attainable, with
at most two replacements of incident units by blocked centers.
They earn at least \(48-2=46\) half contacts. Even 42 suffice.
This excludes the tested configuration.

All remaining configurations fail the two run inequalities of
S140. The three requests follow. On these changed inputs the
score 21 suffices even against \(U\). On unchanged inputs S140
continues to apply. If \(m=28\), having both H ends on that
parity is necessary to reach 58 by degree counting. The sum
of the capacities on the other parity is then \(2M\), proving
the remaining assertions.

## 3. Independent calculations

| Quantity | Unit first | Edge first |
|---|---:|---:|
| Preliminary profiles | 3,947,126 | 7,860,274 |
| Pairs of double counts | 628 | 705 |
| Cases entering the detailed comparison | 741 | 1,995 |
| Detailed parameter tuples | 262 | 262 |
| Largest detailed directed count | 13 | 13 |
| Detailed profiles before pruning | 25,161,384 | 25,161,384 |
| Detailed tuples compared with Python | 49 | 49 |
| Uses of the 15-free row | 339,613 | 848,321 |
| Distinct final run tests | 44 | 79 |
| Unresolved | 0 | 0 |

[The first check](check_ends_58.py) uses the modified selection
at 58. [The replay](replay_ends_58.py) specifies the three pairs
directly in reverse order. The programs use the separate
incidence and run calculations of S140. [The geometry audit](audit_ends_58.py)
checks 129 walks, including 54 end tests at \(m=29\), 44 of
those with degree bound 58, and 57 walks at \(m=28,\ M\ge31\).
It checks all steps, vertex uniqueness and 4,725 contacts by
direct index-pair counting. These drawings exercise the code.
The exhaustive comparisons prove the bounds. External review
and formal verification remain pending.

Use the four S140 builds in [EXCEPT.md](EXCEPT.md) and run in
SquareFold with assertions enabled.

~~~sh
python3 check_ends_58.py
python3 replay_ends_58.py
python3 audit_ends_58.py
~~~

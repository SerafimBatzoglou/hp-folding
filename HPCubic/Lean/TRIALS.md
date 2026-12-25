# A short-window proof of the mixed price inequality

[LocalClosed](CubicHP/LocalClosed.lean) proves
`LocalPlan.chain_bound`, `LocalPlan.certificate` and `LocalPlan.no_failure`
without any external proof premise. Consequently the local decisions
on both readings satisfy the price and payment specification. This
is the positive-payment part of Section 4 of
[SHIFT_DOUBLE](../SHIFT_DOUBLE.md). The numerical argument below
replaces the three-score computation there. The optimizer, geometry
required of its offers, and approximation ratio are unchanged.

## First failure

Use the notation and inequalities of [CHAINS](CHAINS.md).
Suppose some prefix of positive score has \(E_k\ge10v_k\), and
take the first such k. At every earlier index j, including zero,
\[
                 E_j \le \max(1,10v_j-1).
\]
For positive scores this follows by integrality. For zero score it
is the proved zero-payment bound. Keep only the last
\(n=\min(k,11)\) marks. In the resulting trial let index 0 refer to
the original origin and let index \(j>0\) refer to \(k-n+j\).
The values \(b,v,E,R\) at a retained index include the whole earlier
prefix. The number of retained marks is a lower bound on the
actual number, so the capacity inequality with \(6j\) still holds.
Successive marks each increase excess and position by at least one.
Also the first position is at least two and \(R_1\ge1\).
If \(n=11\), never use a length estimate on the first increment
or a pool starting at 1. Its actual predecessor may have been
discarded. Pools starting later can still use the origin as m.

The [trial reduction](CubicHP/Trial.lean) proves all these claims.
Write \(s=v_k\). The [ceiling formula](CubicHP/Ceilings.lean) gives
the following complete list of possible ranges.

| Window length n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum s | 68 | 66 | 65 | 62 | 60 | 59 | 56 | 54 | 53 | 53 | 50 |

Indeed for \(k\ge11\) a nonzero residue modulo ten costs at least
18 from a maximum of 68. Residue zero costs at least 36 from 71.
These **646** possibilities include all positive s. Eleven was
chosen by experiment. Sufficiency follows from the checked proofs
for these cases.

## An interval proof for a fixed n and s

For each of the four lists f of positions, scores, excesses and
wide-gap counts keep upper bounds \(U_f(i,j)\) for \(f_j-f_i\).
The reverse entry supplies a lower bound. Initialize with the ranges
just proved, \(v_n=s\), \(E_n\ge10s\), site limit 138, excess limit
690 and monotonicity. The following rules tighten the bounds.

1. Add bounds through any intermediate index. If the two opposite
   bounds sum to less than zero there is a contradiction.
2. Every gap known to be at least two contributes at least one to
   the wide-gap count. Add these contributions over any interval.
   Use \(E_j+6j+2R_j\le3\lfloor5b_j/3\rfloor\) in either direction.
   Similarly bound earlier excess from earlier score, or infer a
   lower bound on score from excess above one.
3. For a single mark j use any upper bound t on \(v_j-v_m\).
   Either \(b_j-b_m\le I(t)\) or
   \(E_j-E_{j-1}+6\le3J(t)\). Refutation of either alternative
   proves the other. Refutation of both gives \(v_j-v_m>t\).
4. For \(m<i<j\) let \(q=b_j-b_i\). A bound \(t\ge v_j-v_m+3q\)
   gives the analogous disjunction
   \[
   b_i-b_m\le I(t)
   \quad\text{or}\quad
   E_j-E_{i-1}+6(j-i+1)+2(R_j-R_i)\le3J(t).
   \]
   Propagate in either direction. If both fail, use a known upper
   bound on q to raise the lower bound on \(v_j-v_m\), or a known
   upper bound on \(v_j-v_m\) to raise the lower bound on q.
5. If \(b_i-b_m\ge2\) and \(q\le3\), the length lower bound
   \(y_j\ge 2+\lceil(E_j-E_{j-1})/3\rceil\) can certify
   \(y_j\ge q+2\) or \(q+3\). This forces \(v_j-v_m\ge q+2\) or
   \(q+4\), respectively, by the short-gap construction.
6. When necessary split on an integer difference \(\Delta\) at
   an integer a. Prove contradictions under both \(\Delta\le a\)
   and \(-\Delta\le-a-1\). The search chooses score increments
   and short site gaps from the end of the list.

For example take \(n=s=1\). Then \(E_1\ge10\), which rules out
\(E_1+6\le3J(1)=9\). Hence \(b_1\le I(1)=3\). But capacity
requires \(10+6+2\le3\lfloor5b_1/3\rfloor\le15\), impossible.

A second example explains why the special phase restriction in the
original proof is redundant for this induction. For the first three
marks at consecutive sites with \(v_3\le6\), if \(b_3\le13\), then
\(E_3\le63-18-2=43\). Otherwise \(b_1\ge12>I(6)\), giving
\(E_1\le3J(6)-6=21\). Pool just marks two and three from the
origin. Here \(t\le9\) and \(b_2\ge13>I(9)\). Thus
\(E_3-E_1\le3J(9)-12=24\). In particular **\(E_3\le45\)**.
[three_pool](CubicHP/LocalClosed.lean) proves this directly. No
generated proof uses the earlier phase bound of 57.

## What Lean verifies

[TrialFacts](CubicHP/TrialFacts.lean) and
[TrialRect](CubicHP/TrialRect.lean) prove the inference rules.
A bound on \(f_j-f_i\) is stored as a natural r and asserts
\(f_j+1024\le f_i+r\). The split test is \(r+r'=2047\), and
the contradiction test is \(r+r'<2048\). All indexing, direction,
integer rounding and threshold conditions are part of the rules.
The offset is an encoding choice. Each inequality still has its
usual interpretation on unbounded natural numbers.

[trials.cpp](trials.cpp) found proofs in 27,246 search nodes,
maximum depth 18. Sharing repeated subproofs and omitting unused
steps left 647,975 records, including the branch hypotheses. The
largest case has 16,875 records. This counts different objects from
the 68,146,759 transitions of the original computation.

[make_trials.py](make_trials.py) writes 15 serial batches and
[All](CubicHP/Trials/All.lean), which proves coverage of every
possible n and s by induction. [TrialReplay](TrialReplay.lean)
turns each record into an ordinary proof application. For numerical
side conditions it supplies reflexivity on true. The kernel must
reduce the test to true. Each branch hypothesis is abstracted in
its own function, and every trial proof has type
`Trial n s → False`. No claim about correctness of the generator
or its pruning is assumed. Compilation uses the checked-in proofs
directly and resumes at completed batches.

From this directory run the following with the pinned dependencies.

~~~sh
export LEAN_NUM_THREADS=2
lake build
lake env lean -j2 Audit.lean
python3 -B make_trials.py --negative
~~~

The last command regenerates the traces under undefined-behavior
sanitization, checks every file byte for byte and lowers the first
initial score upper bound by one in a temporary copy. It requires
a kernel rejection at the affected inference. The audit checks
that all 646 contradictions occur in the dependencies of
`physical_suffices` and that the special phase rule is unused.
Use `python3 -B make_trials.py --write` to regenerate after
intentional generator changes, then repeat the build and checks.

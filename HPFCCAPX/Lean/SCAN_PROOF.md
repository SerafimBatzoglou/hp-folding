# Checking arbitrary FCC solutions by bounded sums

[Scan.Program.resources](FccHP/ScanMain.lean) gives a fixed closed expression over the two input bit strings. It returns zero on rejection and one plus the exact unordered nonconsecutive HH score otherwise. Its evaluation has a polynomial charge that includes the unary sizes of intermediate answers and loop sums. [Machine.fcc](MACHINE_PROOF.md) provides the translation to the pinned machine model, including input and output conventions.

## Why the counter test suffices

For a word of length $n$, require $4\max(0,n-1)$ certificate bits. The [little-endian calculation](FccHP/ScanBits.lean) proves the four weighted bit lookups agree with StepCode.four. An out-of-bounds lookup returns zero, which makes the arithmetic total even on malformed certificates. The length check takes priority in the returned value.

For positions $i<j$, scan steps $i,\ldots,j-1$. [Six counters](FccHP/ScanTable.lean) count positive and negative contributions on each axis. Each table row gives four code numbers for which to increment the counter. These are all constant tests. All four reserved codes increment nothing. After $k$ steps each counter is at most $k$. The three signed differences give the trace at $i+k$ minus the trace at $i$, by induction using the table calculation on all sixteen codes.

* All possible displacements in the step table preserve even parity. If a reserved code occurs, the consecutive positions coincide. Thus excluding all collisions forces every step to belong to the twelve-element direction set. [Conversely](FccHP/ScanValidity.lean), a valid fold has no collisions. There are no conditions on its ends.
* All three counter pairs balance exactly on a collision. For contact, require one balanced pair and two with difference one in either order. [These conditions](FccHP/ScanGeometry.lean) are equivalent to membership in the FCC direction set. Only equality and adding one are needed.
* Count a contact precisely when the test passes, both letter bits are one and $i+1<j$. The [sum over all ordered positions](FccHP/ScanScore.lean) equals Fold.score since only the smaller index contributes. Every partial count is at most $n^2$ even on malformed input.

This proves [Scan.exact_eval](FccHP/ScanCheck.lean). Empty and singleton words have no pairs of distinct positions. A repeated site is rejected even if the walk also has many contacts.

## Costs in the expression language

[Term](FccHP/ScanLanguage.lean) has natural constants and registers, tape lengths and indexed bit reads, fixed binary arithmetic and tests, and finite sums. A loop evaluates its bound once. For each smaller index it shadows the loop register while evaluating the body. Every evaluated node pays one plus its answer and pays for all its children. Each summand incurs an additional one plus the final sum to cover **every** accumulator, since all summands are nonnegative. The definition of the charge is a mathematical cost measure. The evaluator need not recompute the sum at each iteration.

[Term.uniform](FccHP/ScanPolynomial.lean) proves the bound by structural induction with a polynomial $p$ bounding the environment at length $N=|u|+|a|$. For a binary operation on children with bounds $b,d$, its own value is at most $1+b+d+bd$. For a sum with bound-expression charge at most $b$, the number of iterations is at most $b$. Inside the body, $p+b$ bounds every register including the shadowed one. Let $d$ bound the body charge under this new polynomial. The result is at most $bd$, and the total charge is at most
\[
 1+bd+b+b(1+bd+d).
\]
All bounds are polynomials in $N$ for a fixed term.

[The actual verifier](FccHP/ScanMain.lean) uses registers 0 and 1 for the two outer indices and register 2 for the rescan. It sums collision and contact indicators separately. For length-and-validity bit $b$ and contact count $c$ it returns $b(1+c)$. The [closed expression](FccHP/ScanLoops.lean) ignores the incoming environment. Its evaluation agrees with Format.check on every input after the stated encoding of rejection and success.

## Validation

Run `python3 -B scan_check.py`. The comparison evaluates the actual expression on all four-bit certificates for HH, all eight-bit certificates for HPH and HHH, the empty and singleton cases, and a fixed sample of longer paths and incorrect lengths. The separate Python scorer walks on integer coordinates, checks for repeated positions and uses squared distance two. The probe also computes the charge for words through length two. The universal bound is by induction, independent of these tests.

All 661 pairs agreed. Of these, 66 had the wrong certificate length, 267 had invalid paths and 328 represented legal folds, including 110 with a positive contact score.

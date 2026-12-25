# Polynomial time for the protected witness decoder

[CorrectCost.correction](FccHP/CorrectCostReceive.lean) computes the exact bits of Protect.receive for any string of the specified length. Proximity to a codeword is needed only to prove successful recovery. The machine has to terminate and agree with the specified decoder even on unrelated strings.

## From bits to samples

For message length $t$ put $q=2^{\lceil\log_2 t\rceil+2}$ using the natural ceiling logarithm at zero. The selected prime $p$ lies in $(q/2,q]$. For $t>0$ we have $q\le 8t$, and the zero case has fixed size. For each sample $i$ compare every possible inner symbol with its received block. At position $j+qi$ use the parity of the binary inner product with $j$ to compute one expected bit. Sum the disagreements. The [selection predicate](FccHP/CorrectCostNearest.lean) requires minimum distance and strict improvement over every earlier index. The characterization of list argmin proves that this selects precisely the specified symbol, ties included. Summing the indices weighted by that indicator finds the unique selected index. Reduce it modulo $p$ to obtain the field sample.

## Eliminating arbitrary rectangular systems

Represent field elements by their least nonnegative residues. Products, sums and differences reduce modulo $p$. [Inversion](FccHP/CorrectCostInverse.lean) searches for the unique $y$ with $xy=1$ or $x=y=0$. This includes the field convention at zero. Given an equivalence between $n$ positions and the column type, [store](FccHP/CorrectCostSerialization.lean) first the right sides and then the coefficients in row-major order. Each unary residue including its delimiter costs at most $p$ bits. For at most $m$ rows the full tape including the length header costs at most $2+2mp+mnp$ bits. Even a zero-column table retains its right sides.

Take the first row $a$. Its pivot is the first nonzero coefficient in the assigned order. For each remaining row $b$ subtract $(b_j/a_j)a$ including the right side, using pivot $j$. A sum over the pivot indicator supplies the multiplier, zero if no pivot exists. Drop the head. Denote the resulting operation by shrink. To undo one step on a vector $x$, add $(a.\mathrm{rhs}-a\cdot x)/a_j$ at the pivot and leave other entries alone. With no pivot this leaves $x$ unchanged even for a contradictory right side. This recurrence is the exact behavior of Linear.solve.

After $k$ forward steps the table has $m-k$ rows for $0\le k\le m$. The [forward loop](FccHP/CorrectCostForward.lean) uses the same table bound at every step. The [reverse loop](FccHP/CorrectCostSolve.lean) after $i$ iterations stores the solver output for the table after $m-i$ forward steps. Initially that table is empty and the vector is zero. Recompute the table after $m-i-1$ steps from the original, then undo its head using the current vector. The new vector costs at most $np$ bits. These two bounded loops use at most quadratically many table steps and avoid recursively multiplying the cost of coefficient queries. At $i=m$ the vector is the required solution, with the original convention for free variables and inconsistent rows.

## Both systems

Set $e=q/8$ rounded down. The [first system](FccHP/CorrectCostFirst.lean) has $t+e$ numerator coefficients and $e+1$ denominator coefficients. Lead with the equation fixing the last denominator coefficient to one. For every field point $z$ use the powers $z^j$ in the first block and $-y(z)z^j$ in the second, with right side zero. Split the returned vector at the same index. For the [second system](FccHP/CorrectCostSecond.lean) evaluate these two polynomials at each field point. The $t$ columns are $D(z)z^j$ and the right side is $N(z)$. Solve again and send each coefficient to the bit indicating that it is nonzero. All dimensions and field operations fit the proved polynomial bounds.

## Independent checks

Run `python3 -B correct_cost_check.py` and `python3 -B protect_check.py`. A separate Python elimination with normalized pivots and clearing above pivots for the final vector matched 1,248 intermediate matrix tapes and solutions over four primes, including 754 inconsistent systems. The recovery tests covered 134 cases for 35 messages over five prime fields. The Lean proof uses neither script as a premise.

# Protecting and recovering a witness

This formalizes the witness code in [SOURCE Section 1](../../HPAPX/SOURCE.md). There are two versions. [Protect.recover](FccHP/ProtectWitness.lean) proves the manuscript construction for a numbered field of order $q=2^b$. [Protect.receive_send](FccHP/ProtectCode.lean) gives a fully specified prime-field implementation with the same binary length and correction radius. The latter avoids needing an efficient extension-field constructor for this particular code. [The graph code](TOWER_PROOF.md) has a separate implementation.

## Binary inner code

Represent a symbol by its $b$ bits. At each of the $q$ masks output its inner product with the mask over the two-element field. For distinct symbols, choose a coordinate where they differ. Adding the corresponding unit vector to a mask permutes the masks and interchanges agreement with disagreement. [Protect.distance](FccHP/ProtectHadamard.lean) proves exactly $q/2$ disagreements.

[Protect.nearest](FccHP/ProtectNearest.lean) scans all $q$ symbols in order and minimizes Hamming distance from the received block. Even in a tie, any incorrect answer costs at least $q/4$ corrupt bits by the triangle inequality. Summing the $q$ blocks in their explicit binary numbering shows that fewer than $q^2/32$ corrupt bits cause fewer than $q/8$ symbol errors. [Protect.read_bound](FccHP/ProtectBlocks.lean) rounds down to the integral bound $e=\lfloor q/8\rfloor$.

## Two linear systems for the polynomial code

Take a numbered field of size $p$, a polynomial $f$ with $t>0$ coefficients, and all $p$ evaluations with at most $e$ errors, where $t+2e\le p$. The received values are $y_i$ at the distinct points $z_i$. [Protect.equations](FccHP/ProtectWelch.lean) encodes the following linear constraints on coefficient arrays.
\[
  \deg N<t+e,\qquad \deg E\le e,\qquad [X^e]E=1,\qquad
  N(z_i)=y_i E(z_i)\quad\text{for every }i.
\]
The degree bounds are built into the array lengths. To prove feasibility take the monic product of $X-z_i$ over all erroneous positions, multiply by a power of $X$ to reach degree $e$, and set $N=fE$. This [existence proof](FccHP/ProtectFeasible.lean) never supplies error positions to the algorithm.

For **every** solution, $N-fE$ vanishes at the correct evaluations, at least $p-e\ge t+e$ distinct points. Its degree is less than $t+e$, hence [Protect.identity](FccHP/ProtectIdentity.lean) proves $N=fE$. The monic row ensures $E\ne0$. Compute the quotient by solving a second linear system for $t$ coefficients of $g$, requiring $g(z_i)E(z_i)=N(z_i)$ at every point. The true message is a solution. The same degree argument gives $gE=N$ for any solution. Cancelling $E$ gives $g=f$. This is [Protect.correct_eq](FccHP/ProtectOuter.lean). The use of the second solve implements exact division without requiring executable polynomial operations from Mathlib.

[Protect.Linear.solve_ok](FccHP/ProtectSolve.lean) proves the actual solver correct on consistent systems. Process the rows in order. For a nonzero row choose its first nonzero coefficient. Eliminate that coordinate in all remaining rows, recursively solve the shorter list and adjust only the pivot coordinate to satisfy the first row. Every transformed row has zero coefficient there. Since the first row now holds, satisfying each transformed row is equivalent to satisfying its original. A zero row of a consistent system needs no action. The row updates store coefficient tables to avoid repeated expansion of earlier computations. The solver is total on inconsistent input too, with no promised solution in that case.

## Explicit field selection

For $t\ge1$ choose $b=2+\lceil\log_2 t\rceil$, $q=2^b$. Then $4t\le q\le8t$. The manuscript version uses a field of size $q$ for all $q$ blocks. The implemented alternative [searches](FccHP/ProtectPrime.lean) in increasing order for the first prime strictly above $q/2$ and at most $q$. Bertrand's postulate in Mathlib proves success within the bounded list. Use residues modulo this prime $p$. Since $t\le q/4$ and $2e\le q/4$, the inequality $t+2e\le p$ still holds.

Evaluate the polynomial with the witness bits as coefficients at the $p$ residues. Embed each result into the first $p$ symbols of the binary code. Fill the remaining $q-p$ **blocks** with the inner encoding of zero. On input, ignore the extra blocks and reduce each of the first $p$ decoded symbols modulo $p$. A correct inner symbol remains correct, so the count of erroneous evaluations can only decrease. [Protect.unpack_bound](FccHP/ProtectPadding.lean) proves the injection for this claim. The polynomial decoder then returns every coefficient exactly. Read zero as false and nonzero as true. Total binary length is $q^2\le64t^2$.

## Verifying a recovered candidate

For any Boolean acceptance predicate, [Protect.recognized](FccHP/ProtectVerify.lean) proves that decoding, checking acceptance and re-encoding for equality recognizes exactly the encodings of accepting witnesses. A separate recovery function checks acceptance and returns an optional witness. Its outputs are always valid, even on arbitrary corrupt inputs. At distance strictly below $1/32$ from an accepted codeword it returns the corresponding witness.

[Protect.from_testers](FccHP/ProtectFamily.lean) composes this result with the [finite-alphabet theorem](TEST_PROOF.md) under a precise assignment-tester premise. For a system with $m$ tests and $N$ designated code positions, [Protect.Tester](FccHP/ProtectProximity.lean) requires the following.

* Every accepted codeword extends to a passing assignment with those designated bits.
* If the verifier has an accepting witness, for every assignment violating $u$ tests there exists an accepted codeword at distance $s$ from its designated bits with $ms\le LuN$, for a fixed integer $L$.

Use accuracy $32L$. For each feasible prefix the returned assignment has $32Lu<m$, hence $32s<N$. One fold therefore supplies a verified accepting witness for every index of that prefix, and any reported candidate at any index verifies. [The verifier proof](VERIFIER_PROOF.md) supplies the testers. See [construction](PROTECTED_TIME_PROOF.md) and [correction](CORRECTION_TIME_PROOF.md) for the machine bounds.

## Independent checks

After building run `python3 -B protect_check.py`. Python independently chooses the prime by trial division, evaluates the message polynomial and takes bit parities. Lean emits its own encoding and runs the actual nearest decoder and both linear solves on the Python input. Cases include intact messages, random flips at the largest permitted count, flips at the end of the padded word and flips concentrated in active blocks along differences between inner codewords.

The suite checks 134 received words for 35 messages across five prime fields. Both single-bit messages have zero corruption budget. All 33 others have four cases. In the executable implementation row coefficients and partial solutions are stored as vectors, so looking up one value does not rerun earlier pivot updates. [Protect.receive_eq](FccHP/ProtectCode.lean) connects the vector output to the pointwise formula used for correctness. These tests check the implementation. The proof of the error bound applies to all positive message lengths.

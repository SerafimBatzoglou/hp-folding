# From a circuit tape to an amplified graph

[GateTape.machine](FccHP/GateTapeAmplifier.lean) gives one total polynomial-time binary transducer for each fixed positive amplification scale L. On the tape of any circuit C it writes GraphTape.encode (C.tests L). For positive input width and L at least Compare.target 16, [GateTape.tester](FccHP/GateTapeAmplifier.lean) also supplies the tester guarantee for acceptance by C. The produced graph is exactly the materialized graph in Verifier.compile.

## Dimensions and data

Write U(j) for j ones terminated by zero. The packet is U(t), U(n), and the existing Format.circuit encoding, in that order. The latter contains two columns of n unary wire addresses, n four-bit truth tables and the unary output address. The numbering puts the t input wires first. [GateTape.parse](FccHP/GateTapeCircuit.lean) works even with arbitrary data following the circuit. To split a column, add the lengths of its unary fields or take exactly four times the number of truth rows. Preserve the suffix for later fields. Program.Output means a total polynomial-time extension on raw strings with the stated agreement on the semantic family. In particular no assertion about a successful parse is required to bound the time on other strings.

## Small field and block masks

Put w = ceil(log₂ t) + 2 with the library convention for t = 0, and D = 2^w. The code has D² positions. For t positive, D ≤ 8t. At zero D is four. [Unary.radix](FccHP/UnaryPowers.lean) uses a cap 8t + 4, and checks the bound at every doubling. Use the first prime p strictly above D/2 and at most D. [Unary.trial](FccHP/UnaryPrime.lean) tests primality by trial division with explicit cases below two. For each candidate require that it qualifies and that all smaller candidates fail. Exactly one indicator is one by [Unary.minimal and Unary.unique](FccHP/UnarySearch.lean) and the existing prime existence proof. Summing candidate times indicator therefore implements the exact increasing search. [Unary.unarySum](FccHP/UnarySum.lean) writes a column of unary fields, reads its length and subtracts the number of delimiters.

For a field point x and a time i the increment is x^i modulo p. Multiply the previous residue by x, then reduce at each step. [Unary.iterate](FccHP/UnaryTrace.lean) carries the clock, current value and input. It charges their full sizes through Limit.exact. State is bounded by p, even for x = 0 and i = 0. Modular subtraction and the finite-field numbering agree with [the residue formulas](FccHP/UnaryField.lean).

Divide output address j by D to obtain block u and mask v. The row samples block u modulo p, and the encoded bit uses residue z when u < p and zero otherwise. The [inner product proof](FccHP/UnaryInner.lean) identifies coordinate k under the actual finite-function equivalence with bit k in little-endian order. Sum the products of the corresponding bits modulo two. The divisors 2^k are bounded by D. [Unary.encodeAt](FccHP/UnaryEncoding.lean) covers unused blocks as well.

## The four families

[RuleCost.Plan.network](FccHP/RuleCostNetwork.lean) computes the sizes, designated addresses, four wire positions and sixteen predicate entries per row. Split the row number by the actual nested sums, and recover product indices by division and remainder.

* The first n rows check the supplied gates. One additional row requires the designated output.
* The p² start rows specify the indicator of residue zero at time zero.
* The p·t·p update rows select the old residue z or z minus the increment, according to the input bit. Each row also queries the new residue indicator.
* The D²·p emit rows require the encoded output when the corresponding final indicator is live.

These calculations preserve repeated operands. The [column writer](FccHP/ColumnNet.lean) and [amplification machine](AMPLIFICATION_PROOF.md) now apply with all their input generation requirements proved.

Run `python3 -B protected_time_check.py` from this directory. The independent Python calculations check 19 field layouts, 175 modular powers and 23,456 mask and sample pairs against Lean, including unused blocks. The same script checks the [threshold machinery](THRESHOLD_TIME_PROOF.md). These are tests of concrete definitions. The universal time bounds come from the Lean theorems.

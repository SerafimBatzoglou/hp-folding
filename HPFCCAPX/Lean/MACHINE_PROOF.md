# Single-tape polynomial-time verification of unrestricted FCC solutions

[Machine.fcc](FccHP/RamFCC.lean) proves polynomial-time feasibility and exact score computation for the binary FCC problem. The two algorithms apply to every pair of bit strings, including wrong lengths, walks leaving the direction alphabet and self-intersections. The same theorem bounds legal certificate length by four times word length, bounds scores by six times word length, and identifies the entire attainable score set with that of unrestricted folds.

## Endpoints and conventions

[The input](FccHP/RamProducer.lean) is the library pairing of the H/P word $u$ and certificate $a$. Each word bit $b$ becomes the pair $1b$, followed after all pairs by one zero, then the certificate unchanged. Thus $L=2|u|+1+|a|$. Machine.pair_inj proves injectivity. Every binary word, including the empty word, is admitted.

Let $v=0$ for rejection and $v=k+1$ for a valid score $k$. The [output code](FccHP/RamOutput.lean) consists of $v+1$ zeros followed by one. This prefix-free unary encoding meets the library's two-bit minimum and true terminator requirement, and distinguishes rejection from a legal score of zero. Machine.resultCode_inj verifies injectivity. Since $k\le6|u|$, unary output costs only linear length. The separate feasibility machine returns a Boolean.

## Translating the expression

[Scan.Program.correct](SCAN_PROOF.md) relates a bounded-sum expression to Format.check at all inputs. [Machine.correct](FccHP/RamLoop.lean) compiles each expression fitting the register layout into BoundedWhile and proves three properties. The execution obeys ProgramBoundedIn, preserves every cell below the destination register and every cell at or above 100, and writes the exact result to the destination.

* The [pair prelude](FccHP/RamLoad.lean) publishes tape bases in registers 1 and 5, length $L$ in 0 and word length in 3. Set register 2 to zero for the initial variable environment and register 4 to $L-2|u|-1$. The input buffers start at or above cell 100. The [width recurrence](FccHP/RamCode.lean) places the FCC expression starting at register 6 and bounds its highest scratch register by 27.
* A [bit read](FccHP/RamRead.lean) returns zero past the tape length. The library's bounds also cover the unselected branch. Multiply the offset by its in-range bit before forming the address even on this branch. The resulting address lies within the specified bound, including on empty tapes.
* In [binary operations](FccHP/RamBinary.lean) the second operand starts above the first answer. Boolean combinations test equality to one on each operand. The results of all arithmetic operations are covered by the expression charge or a fixed constant.
* For a sum evaluated at register $r$, evaluate its bound at $r+2$, clear the accumulator at $r$ and index at $r+1$, then enter the loop. The bound is sampled only once. The body can therefore use $r+2$ for its answer. The [prefix invariant](FccHP/RamPrefix.lean) after $i$ iterations is that the index equals $i$ and the accumulator equals the sum of the first $i$ summands. Each is at most its final value. The environment maps the bound variable to $r+1$, so inner loops may shadow an outer variable without changing the outer register. [The loop proof](FccHP/RamRepeat.lean) bounds the body on every visited store.

If $p$ is the [polynomial charge](FccHP/ScanPolynomial.lean) at the zero environment, use budget $5L+101+p(L)$. The prelude publishes both tape regions under $5L+101$. The zero environment has no cost in $p$, and $p(|u|+|a|)\le p(L)$ by monotonicity over the naturals. [Machine.calc_ok](FccHP/RamCompute.lean) bounds the run with enough room for the final unary writer, which is allowed to overwrite the tapes once no further input reads are needed.

## From registers to TM0

The Lake manifest pins lean-np-complete at revision 72a959ca6179763ede06f869588fc400b659fc32. Its pairPreludeDecider combines the prelude and a scan-free body with the proved polynomial operand bound to obtain program cost and compiled bit-width bounds. The feasibility test uses $0<v$ in register 6. For the score producer, cells 0 and 1 hold the output base 8 and length. The producer wrapper's auxiliary Boolean predicate is always false because the base register holds 8. The output proof uses the whole bit slice, separately proved equal to the specified answer by Machine.publish and Machine.produced.

TM0ComputableInPolyTime.of_forwardBitProducer transfers that output slice to a deterministic, finite-support, single-tape TM0, with a polynomial step bound at the encoded input length. The theorem includes halting and exact tape contents. The machine uses a separate blank symbol. Its specification is on encoded pairs, as in the library's verifier convention. The standard axiom audit checks imported dependencies transitively.

## Checks and scope

Run `python3 -B ram_check.py`. RamProbe exports both generated register programs including the pair prelude. A separate Python interpreter executes assignments, indirect indexing, branches and bounded loops with natural subtraction truncated at zero. It compares the feasibility bit and every output bit to direct integer-coordinate scoring on 661 pairs. All 328 legal and 333 rejected cases agreed. This checks the register programs. Correctness of the TM0 simulation comes from the Lean proofs.

The theorem covers the target problem. The [full machine proof](TIME_PLAN.md) covers circuit and word construction and solution recovery.

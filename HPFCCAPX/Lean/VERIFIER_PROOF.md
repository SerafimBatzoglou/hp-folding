# From verification circuits to one FCC word

[Verifier.circuit_word](FccHP/VerifierRecovery.lean) starts with any nonempty finite family of Boolean verification circuits, each with a positive number of witness bits. It gives a single HP word and a decoder on lattice coordinates with an explicit size bound. Every candidate it returns passes its corresponding circuit. On every unrestricted fold within the allowed ratio it returns a witness at every index for which that circuit and all preceding circuits are satisfiable.

The theorem has **no tester, expansion, geometry or satisfiability hypothesis**. [Verifier.compile](FccHP/VerifierRecovery.lean) is now an explicit function using [deterministic field stages](TOWER_PROOF.md), with correctness proved by Verifier.verified. [Verifier.output](FccHP/VerifierFamily.lean) keeps the detailed graph, word and decoder construction visible via [Iterate.Output](FccHP/IterateFamily.lean). The [machine proofs](TIME_PLAN.md) implement the construction and recovery.

## Exact verification

Take $t>0$ inputs and $n$ gates. Each gate has a Boolean operation of two arguments, each an input or an earlier gate. The output may be any wire. The evaluator writes one register per gate in topological order. [State correctness and uniqueness](FccHP/VerifierState.lean) prove that every computed register has its specified value and that any assignment obeying the gate equations equals the evaluation on its own input bits. Allow repeated arguments, arbitrary fan-out, unused wires and zero gates. Require the output to be true.

Use these same witness bits as private variables in the protected verifier. [Protect.recognized](FccHP/ProtectVerify.lean) says the protected words are exactly the encodings of accepting witnesses. Thus it suffices to enforce the encoding. The decoding algorithm remains available for witness recovery from a noisy word.

Write $p$ for the prime of the [witness code](PROTECTION_PROOF.md), $q=2^{\mathrm{width}(t)}$ for the padded alphabet size, and $N=q^2$ for the number of protected bits. We have $p\le q\le8t$. For each field point $x$, stage $0\le i\le t$ and residue $z$, allocate a Boolean cell $a(x,i,z)$. Its meaning is
\[
 a(x,i,z) = \left[\sum_{j<i} x^j w_j = z\ \text{in}\ \mathbb F_p\right].
\]
Fix the initial cells to $[z=0]$. For each $i<t$ check
\[
 a(x,i+1,z) =
 \begin{cases}
 a(x,i,z-x^i) & w_i=1,\\
 a(x,i,z) & w_i=0.
 \end{cases}
\]
This is one predicate on four bits. The constants and addresses depend only on the indices. [Verifier.rows_iff](FccHP/VerifierRows.lean) proves by induction that these constraints force the stated meaning for every cell, even if a proposed assignment starts with many true cells or none.

For each protected bit and each residue check the implication from the corresponding final cell to the required binary inner-product bit. The checks for unused blocks always use the inner code of zero, with a field point selected by modular reduction. Exactly one residue is live at the selected point, so the implications determine every output. [Verifier.output_iff](FccHP/VerifierOutput.lean) proves equivalence with the encoder. [Verifier.Circuit.image](FccHP/VerifierProtected.lean) joins both systems on the same witness and proves both directions for the protected verifier, including unsatisfiable circuits.

## Graph and size

Pad unary, binary and ternary predicates to width four by repeating names. Add a trivial row for each designated bit. Use one four-bit symbol per Boolean wire, read at coordinate zero, and one private four-bit tuple per row. For slot $j$ check that its wire agrees with tuple coordinate $j$ and that the tuple passes the predicate. [Net.present](FccHP/VerifierExact.lean) proves exact projection. In the forward direction use the true tuple even for repeated names. In reverse all four equalities hold and the row passes.

The wire count is $v=t+n+p^2(t+1)+N$. The row count before padding is $m=n+1+p^2+p^2t+Np$. The graph has $v+(m+N)$ vertices and $4(m+N)$ edges. [Verifier.Circuit.size](FccHP/VerifierSize.lean) bounds their sum by $B=4000(t+n+1)^3$. At the fixed amplification scale $L=\mathrm{target}(16)$ with exponent $e$ in [the iteration](ITERATION_PROOF.md), the resulting graph size is at most $(2B)^e B$.

Apply the one-word construction at $r=\mathrm{scale}(k,L,u)$ for $k$ circuits and an arbitrary nonnegative precision index $u$. Word length is bounded by
\[
 \mathrm{Test.coefficient}(k,8,r)\left(1+\sum_i (2B_i)^e B_i\right)^4 .
\]
For each fixed $k,u$ this is polynomial in the circuit sizes. A fold at factor $1+a/b$, $b>0$, suffices if $2^r a\le 2b$. The actual mathematical constants are very large. None of the tests materialize an amplified instance.

## Reproduction

Run `python3 -B verifier_check.py`. The independent Python checker compares the emitted 4,166 predicate rows with the resulting assignments on all 18 inputs of four circuits, including an input-only circuit, repeated gate inputs, and a circuit with no accepting inputs. It recomputes the cell states and codeword directly in integer arithmetic, rejects 2,542 single corruptions of non-input wires on accepting instances, and checks endpoints and acceptances on 1,024 sampled binary constraints. The universal claims follow from the Lean proofs.

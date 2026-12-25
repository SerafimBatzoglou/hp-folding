# One circuit, one FCC word, binary fold certificates

[Objective.reduction](FccHP/ValuationMain.lean) and [Objective.encoded](FccHP/ValuationEncoded.lean) give an explicit reduction from a single finite Boolean circuit, including the decoding and objective comparison. The proof assumes no proximity tester, graph, code, threshold circuits or packing hypothesis. [The machine proofs](TIME_PLAN.md) realize the maps in polynomial time for every APX source.

## Input and guarantee

Take a fan-in-two circuit with $t>0$ binary witness inputs, $n$ gates, one feasibility output, and an array of $m$ designated output wires giving a nonnegative integer in little-endian binary. The value wires may repeat or include original witness bits. A direction specifies maximization or minimization. The source supplies a feasible baseline witness with an integer guarantee $b\ge2$ against every feasible witness. The requested factor is rational $R>1$.

[Objective.compile](FccHP/ValuationMain.lean) gives one HP word and its coordinate decoder. On every unrestricted self-avoiding FCC fold the decoded witness passes the source feasibility test. If the fold score is at least the unrestricted optimum divided by the [target factor](THRESHOLD_PROOF.md), the decoded witness has factor at most $R$ against every feasible competitor. The inequalities are cross-multiplied, covering zero values. At $R\ge b$ the program returns HPPH and uses the baseline.

## Constructing the thresholds

For a threshold of index $i$ and baseline value $V$, compare against the ceiling of $R^i V$ in maximization or the floor of $V/R^i$ in minimization. [Threshold rounding](FccHP/ValuationRounding.lean) proves the integer test equivalent to the original rational comparison. A threshold past the highest representable value fails for maximization and succeeds for minimization, subject to feasibility.

Append a true gate, then one gate for each bit from low to high. When the two current bits agree keep the previous comparison, otherwise the higher bit decides. The last gate combines the result, including the overflow case, with the original feasibility output. [Preservation](FccHP/ValuationPreserve.lean) uses uniqueness of gate evaluation to show that none of the original bits change. [The invariant](FccHP/ValuationExtend.lean) compares the low $j$ bits after $j$ updates. In all cases exactly $m+2$ gates are appended, including $m=0$.

The resulting plan goes through the [threshold transfer](THRESHOLD_PROOF.md), [verifier](VERIFIER_PROOF.md) and [deterministic graph codes](TOWER_PROOF.md). [The size proof](FccHP/ValuationPolynomial.lean) bounds the word length by
\[
 C(b,R)\,(t+n+m+3)^{4(3e+3)}
\]
where $e$ is the absolute exponent of the proximity iteration. The coefficient is explicit. This degree is independent of the source bound and requested ratio. A polynomial length bound does not certify a polynomial construction time.

## Binary solution representation

[StepCode](FccHP/StepCodeMoves.lean) uses four bits per step, with twelve allowed directions and four reserved values. Read the walk from the origin and check lattice membership, injectivity and the consecutive edges. Reject reserved values, which map to zero displacement. Every coordinate at step $i$ is between $-i$ and $i$. [The translation proof](FccHP/StepCodeOrigin.lean) gives a record of every unrestricted fold whose traced positions are the original ones translated by the negative of the first position. The empty word requires no positions. All scored contacts are unchanged. [StepCode.optimal](FccHP/StepCodeWitness.lean) proves equality of the attainable optimum, including zero.

The certificate uses $4\max(0,|w|-1)$ bits. [Objective.solve](FccHP/ValuationEncoded.lean) returns the baseline on an invalid certificate. On any accepted one it calls the coordinate decoder on the represented fold. The theorem applies to every valid encoded solution meeting the factor hypothesis.

## Independent finite checks

Run `python3 -B valuation_check.py` to compare 540 generated circuits on 8,640 input cases with integer cross-products. The checks include mixed input and derived wires, negative feasibility outcomes, rational rounding, zero output width, and thresholds past the represented range.

Run `python3 -B step_code_check.py` to compare Lean's validation and scores with direct integer coordinate walks and squared-distance tests. It checks all strings for the empty word, P, HH, HPH, HHHH and HPPH. Of 8,466 strings, 2,954 are accepted and 5,512 rejected.

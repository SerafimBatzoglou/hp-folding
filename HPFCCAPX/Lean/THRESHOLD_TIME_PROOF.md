# From a source instance to the amplified threshold systems

[CompareCost.planned](FccHP/CompareCostFamily.lean) starts with any Source.Algorithm A and a fixed rational R > 1. Put K = count A.b (level A.b A.lower R). There is a single polynomial-time TM0 function of a unary index i and the original binary instance u. For valid u and i < K it produces the complete GraphTape encoding of the materialized amplified system for query i of the actual threshold plan. The time bound applies to all binary inputs. The fixed machine may depend on A and R.

## Recovering the baseline bits

[Keep.source](KEEP_PROOF.md) produces the objective circuit, mode, output wire list and feasible baseline on valid inputs. [GateTape.objective](FccHP/GateTapeInput.lean) extracts the dimensions and the sections of that same description. [Evaluate.state](FccHP/EvaluateState.lean) evaluates any such circuit on any computed witness. Start with the t input bits. At step j both operands are in the first t + j positions by topological order. Read their values, consult the gate table, and append the output bit. Induction identifies this prefix with the restriction of the final circuit state. [Stages.run](FccHP/StagesTrace.lean) implements the iteration with the bound t + n on the data bits. It also charges the clock, retained source and delimiters. Reading the objective wires gives m bits $v_0,\ldots,v_{m-1}$ with value $V=\sum_{j<m}2^j v_j$.

## Exact scaling without storing V in unary

For fixed query i the threshold is $\lceil R^i V\rceil$ for maximization and $\lfloor V/R^i\rfloor$ for minimization. Write the relevant positive multiplier as $a/b$ in each case, taking the reciprocal for minimization. [Scale.constants](FccHP/ScaleRound.lean) proves the integer form
$$Z=\left\lfloor (aV+c)/b\right\rfloor,\qquad b>0,$$
where $c=b-1$ for the ceiling and $c=0$ for the floor.

For a requested bit k, with $0\le k\le m$, let $V_k$ be the value of the lowest k bits. From the low end, start at $C_0=c$ and compute
$$C_{j+1}=\lfloor(C_j+a v_j)/2\rfloor.$$
By [Scale.up](FccHP/ScaleCarry.lean), $C_j=\lfloor(aV_j+c)/2^j\rfloor\le a+c$. From the high end start at zero and read bits m−1 down through k, replacing U by $(2U+v_j)\bmod(2b)$. The resulting U is $\lfloor V/2^k\rfloor\bmod(2b)$.

Since $V=V_k+2^k\lfloor V/2^k\rfloor$, dividing $aV+c$ first by $2^k$ and then by b with integer quotients gives $\lfloor Z/2^k\rfloor$. Its parity is
$$\left\lfloor\frac{(C_k+aU)\bmod(2b)}{b}\right\rfloor.$$
Also $Z<2^m$ exactly when $C_m<b$. [Scale.bit_eq and Scale.fits](FccHP/ScaleQuotient.lean) prove both identities, including width zero. [Scale.bitCost and fitsCost](FccHP/ScaleCost.lean) implement the two bounded passes. Only the comparison width and counters grow with the input. The mode bit selects the correct fixed computation.

## Gate list and choice of system

[CompareCost.table](FccHP/CompareCostRows.lean) proves the full list of appended gates. Earlier wires retain their numbers. Start with a constant true gate and process the m digits in increasing order. Gate j compares the objective bit with bit j of Z, keeping the previous result when equal. Its left operand is wire $t+n+j$. The final gate requires feasibility and tests for overflow. If the threshold exceeds the representable range the comparison fails for maximization and succeeds for minimization. Its output wire is $t+n+1+m$.

[CompareCost.packet](FccHP/CompareCostProgram.lean) builds the actual circuit with $n+1+m+1$ gates, concatenating the blocks within each of the left, right and truth columns. [GateTape.machine](PROTECTED_TIME_PROOF.md) then generates the amplified system. Because K is fixed, [CompareCost.select](FccHP/CompareCostSelect.lean) can select the length and individual output bits from a fixed finite collection of machines. Composing with Keep.source gives the stated result, with the same plan and scale used by Verifier.compile.

## Checks and boundary

Run `python3 -B protected_time_check.py`. Python compares 11,045 carry, remainder and quotient-bit records, including widths 64 and 129. It independently constructs 1,016 complete circuit packets for both modes at four powers of 3/2 on every baseline through width six. The test circuit contains a repeated operand, a feasibility output and little-endian objective wires. The transducer proofs cover arbitrary ordered circuits. Later stages must still turn the amplified systems into a single word and compute a source witness from an arbitrary solution string.

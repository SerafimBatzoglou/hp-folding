# Binary input and output of the finite reduction

[Format.transfer](FccHP/FormatTransfer.lean) proves the approximation statement on lists of bits. [Format.sizes](FccHP/FormatProgram.lean) bounds the lengths of both maps on all bit strings, including malformed inputs. The two maps are total functions of the input and the fixed reduction parameters. The source algorithm must establish its own baseline approximation guarantee. The maps never decide this global property.

## Encoding

Each natural number $j$ is $j$ ones and a zero. Store the input width $t$, number of gates $n$, and value width $m$ in this format. A direction bit denotes maximization for one and minimization for zero. Write all left references in order, then all right references, then the truth table of each gate, in the order 00, 01, 10, 11. Write the feasibility output, then the value outputs from least significant to most significant, then the $t$ baseline bits.

Every reference uses the same unary format. Inputs have numbers $0,\ldots,t-1$ and gate $j$ has number $t+j$. [Reading a circuit](FccHP/FormatCircuit.lean) checks the range of every reference and requires both inputs of gate $j$ to be strictly below $t+j$. There can be no cycles. The value wires and validity wire may use any available bit. Zero gates and zero value bits require no special case.

[Fields](FccHP/FormatFields.lean) return their unconsumed suffix. Product and finite-row composition preserve this law. Thus the full [reader](FccHP/FormatInput.lean) recovers the supplied description and any suffix. The exact parser requires the suffix to be empty and the re-encoding to equal the argument. Input.parse_iff proves that each accepted string encodes precisely the returned description. [Validation](FccHP/FormatSource.lean) separately requires $t>0$ and an accepting baseline.

For $s=t+n+m+3$ the three header fields already use $s$ bits. A reference takes at most $t+n$ bits. Counting two arrays of $n$ references, $4n$ truth bits, $1+m$ outputs, one direction bit and the baseline gives
\[
 s\le |u| \le s+(2n+1+m)(t+n)+4n+1+t \le 3s^2 .
\]
In particular, declaring unused inputs or outputs cannot inflate these widths exponentially relative to the input length.

## The two maps and the score

On an invalid source string both maps return the empty list. For a valid description, the instance is the [one-word reduction](VALUE_PROOF.md) with H encoded as one and P as zero. The [target checker](FccHP/FormatTarget.lean) first requires $4\max(0,|v|-1)$ certificate bits and then uses StepCode.verify. Format.exact_score proves equivalence at **each score** with the existence of an unrestricted FCC fold of that score.

The solution map returns the baseline on a wrong-length string. At the right length it calls Objective.solve, whose fallback also returns the baseline. Every result on a validated source with the promised factor is feasible. If the checker returns score $k$ and the unrestricted optimum is at most $k$ times the transformed factor, the recovered source solution is within the requested rational factor of every feasible competitor. This follows by extracting the unique bit vector for each accepted list, applying Objective.encoded and translating its value comparison back to lists. The proof treats minimization and maximization, including zero.

For a fixed baseline bound and precision the compiled word has length at most $C|u|^d$ with the coefficient and exponent of [the circuit-level proof](VALUE_PROOF.md). The recovered solution has length at most $|u|$. Both bounds hold even if the semantic baseline promise fails. The length proof uses Verifier.verified directly and the syntactic bounds above. Polynomial running time and uniform generation of the source strings follow from [the machine proofs](TIME_PLAN.md).

[Format.factor](FccHP/FormatFactor.lean) also states the guarantee entirely in terms of comparisons against other binary strings. The proof takes an optimal encoded fold as one such competitor. Every accepted target score is at most six times the target length, even on inputs outside the image of the reduction.

## Checks

Run `python3 -B format_check.py` for an independent parser and evaluation comparison. The corpus includes all binary lists through length ten, random circuits, truncations, trailing bits, mutations and self-references. It contains 5,570 distinct strings. The two implementations agree on 4,800 malformed strings, 386 additional rejections, 192 admitted maximization inputs and 192 admitted minimization inputs. For admitted inputs the test checks the baseline objective, the word HPPH at factor two with bound two, and recovery on a wrong-length certificate. It does not execute the enormous nontrivial branch end to end.

# A single circuit and FCC word from an APX source machine

[Source.Algorithm.finite](FccHP/SourceMain.lean) starts with a binary optimization problem, its algorithms and a rational $R>1$. It constructs one word and a decoder. For a valid source instance the decoder always returns a feasible solution. If a fold is within the transformed factor of optimum, the solution is within $R$ of every source competitor. This holds for minimization and maximization. The theorem includes polynomial bounds on both output lengths. [The machine proof](TIME_PLAN.md) establishes polynomial generation time.

## Source assumptions

[Problem and Algorithm](FccHP/SourceProblem.lean) require a domain in P, a polynomial length cap on feasible witnesses, a polynomial-time single-tape evaluator on paired strings and a polynomial-time constant-factor algorithm. Its integer bound $b\ge2$ may be loose. A rejected candidate has evaluator output 0. For a feasible candidate the output starts with 1 and continues with the little-endian digits of its natural objective, with one digit for zero. This encoding distinguishes infeasibility from a feasible zero. The assumptions concern only the source. No circuit family or geometric embedding is provided by the source.

## One input width

Let $k$ be the cap at input $u$. Use $k+1$ bits, even if $k=0$. Append a 1 to the candidate and pad on the right by zeros. On any input read the prefix strictly before the last 1, reading the empty string when there is no 1. This recovers every feasible candidate, including those ending in zeros. Position $i$ is present exactly when some strictly later position is a 1. An OR of these tests determines whether to load its bit or a blank. The prefix of the pair encoding depends only on $u$ and has length $2|u|+1$. See [padding](FccHP/SourcePadding.lean) and [symbol selection](FccHP/SourceSymbol.lean).

## A moving window with a shrinking region of accuracy

Put $L=2|u|+1+k$, let $T$ be the evaluator time polynomial at $L$, and take radius $r=L+2T$. Monotonicity gives the same time budget for every shorter pair. A row is indexed relative to the current head. A cell label consists of the state in the machine's finite support and a symbol in $\{\text{blank},0,1\}$. The state is repeated across the row. Halt leaves the configuration unchanged.

The [motion identity](FccHP/SourceMotion.lean) computes the label at offset $j$ after a tick from the old center label and the label at $j+s$, where $s$ is the head displacement. For a write, only the center symbol changes. For a move, the head displacement changes the indexing. The machine support contains every reached state. At time $n$ the row is correct at every $|j|\le r-n$. Indeed the initial row is correct, and every index needed at the next step lies in the previous interval since $|s|\le1$. Even an arbitrary boundary lookup outside the window cannot spoil this invariant. [Source.run_ok](FccHP/SourceWindow.lean) formalizes the induction.

At time $T$ the radius of accuracy is $L+T$. The halting tape is fixed from the actual stopping time onward, with output length at most input length plus time. Thus the readout at offsets $0,\ldots,L+T$ contains every digit. Blanks read as zero. The flag is exact and the remaining bits recover the full binary value by the [residue computation](FccHP/SourceBinary.lean). [Compiler.output](FccHP/SourceEvaluator.lean) proves equality with the evaluator on **every** setting of the witness bits.

## Shared gates and size

For each position and label use a separate Boolean indicator. Each new indicator is the disjunction over pairs of labels at the head and the selected neighbor. A pair contributes when both indicators hold and the transition yields the requested label. The selected neighbor may depend on the head label. Exactly one head and its corresponding neighbor are selected on a represented row. The [table proof](FccHP/SourceUpdate.lean) verifies the resulting value.

Each binary gate is appended to a single bank, preserving all earlier wire values. [Form.emit](FccHP/SourceFormula.lean) and [Bus.grow](FccHP/SourceBatch.lean) count newly appended gates. Leaves reference the previous layer's output wires. Taking $d$ to be the number of possible labels and $w=(2r+1)d$, the [size proof](FccHP/SourceSize.lean) gives

| Stage | Gate bound |
|---|---|
| Initialization | $w(2(k+1)+2)$ |
| All transitions | $Tw(1+d((1+2d)+1))$ |
| Output | $(L+T+1)(1+2d)$ |

Their sum $G$ is a polynomial in $|u|$. The packed description has length at most $3(k+1+G+L+T+3)^2$. Composing with the [binary reduction](FORMAT_PROOF.md) gives a polynomial bound on the FCC word for each fixed ratio. The decoder's output has length at most $k$ on every bit string.

## Recovery and scope

The padded baseline is accepted and preserves its factor. Every accepted input unpacks to a feasible solution of exactly the encoded value. Conversely every feasible competitor has a padded input of the same value. Apply [Format.transfer](FccHP/FormatTransfer.lean) to this circuit and baseline, use the first implication on the decoded witness, and use the converse on each competitor. [Algorithm.transfer](FccHP/SourceReduction.lean) carries out this argument including the fallback for malformed certificates. Every unrestricted fold has a step code with its exact score, giving the last clause of the main theorem.

The finite numbering of labels uses a classical equivalence fixed once for a source device. This makes the corresponding Lean definitions noncomputable. [Keep.source](KEEP_PROOF.md) uses this fixed table to generate the actual gates, baseline and serialization within polynomial time.

## Independent execution

The first gate tests exposed an evaluation hazard. In a strict interpreter, using finite-index induction to read an array may evaluate unused recursive branches. For nested arrays this leads to repeated evaluation of old lookups. [Valuation.selectGate_eq](FccHP/ValuationPush.lean) and [Source.Bus.prepend_eq](FccHP/SourceBatch.lean) prove the direct tests against the original selectors for every index. This change keeps the formal construction and its semantics intact.

Run `python3 -B source_check.py` to export gate references, full truth tables and output indices from Lean. Python validates the reference order and evaluates the circuit forward. The comparisons use direct tape dynamics on every ternary row of length three for six machines, every padded input of width six for initialization, and all eight inputs of a small one-step readout. The suite covers 2,603 gates across eight circuits and 234 inputs.

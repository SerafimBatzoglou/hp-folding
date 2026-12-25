# The source circuit writer

[Net.machine and Net.correct](FccHP/NetWriter.lean) certify a polynomial-time
single-tape TM0 taking a paired input (u,a). It writes the complete binary
description produced by [Flat.generate](FccHP/FlatProgram.lean). Substituting
the source baseline for a gives precisely `(A.input u).pack` for every u.
The proof uses the [variable-length compiler](SERIES_PROOF.md) for each
column of the [ordered gate list](FLAT_PROOF.md).

## Wire addresses

Fix the source machine and a numbering of its d state-symbol labels. With
k the witness length bound, L = 2|u| + 1 + k, T the evaluator's time bound
at L and R = L + 2T, there are (2R + 1)d positions in each layer. All four
dimensions are polynomials in |u|.

* A wire at tape coordinate x and label number y has row index dx + y.
  [Division](FccHP/SeriesDivide.lean) counts the positive multiples of d
  through the queried index, and subtraction gives the remainder. The
  initial state paired with a blank witnesses d > 0.
* [The initial formula size](FccHP/NetInitial.lean) is one gate plus
  1 + 2(k+1) for each candidate slot at the coordinate. A slot j matches
  exactly when x = R + 2|u| + 1 + j. All k+1 slots are in the window.
  Sum the sizes for smaller row indices to obtain the start. Since each
  formula emits a gate, its final gate supplies the output wire.
* Every later formula has the common size c = 1 + d(2 + 2d). If B is
  the initial gate count and W the number of row indices, the last gate
  for index i in transition j (numbered from zero) has wire number
  k + 1 + B + jWc + (i+1)c − 1. [Net.pins](FccHP/NetPins.lean)
  selects the initial case at time zero and this formula at time j+1.
  This query never follows an earlier wire recursively.

## Three lists of gates

[Initialization](FccHP/NetBoot.lean) branches on the signed offset.
Negative offsets give a blank. The paired prefix consists of a true
marker and one data bit per input bit, followed by false. Division by
two identifies the data bit, including the separator case at offset
2|u|. For candidate position i ≤ k, the presence test is the OR of
candidate bits at indices strictly greater than i. A final binary gate
combines that result with bit i. An out-of-range position gives a blank.
[Restricted contexts](FccHP/SeriesBranch.lean) let each branch assume
its own bounds while compiling a single total expression.

[Transitions](FccHP/NetRun.lean) loop over T time steps, then the row
indices. For each output label there is one disjunction over head labels
and an inner disjunction over neighbor labels. Each alternative reads
the old head and the coordinate shifted according to the head label.
[Net.near](FccHP/NetLocate.lean) computes the positive and negative parts
of the shift, then applies the same clipping convention as the finite
circuit. [Net.rule](FccHP/NetRule.lean) uses the head-position test and
finite tables to generate each truth-table bit. The tables are fixed
once the source algorithm is fixed.

[Readout](FccHP/NetReadout.lean) takes all L + T + 1 positions, including
the acceptance bit. Every alternative reads a single wire twice, just as
the binary gate list requires. T = 0 reads directly from initialization.

## Polynomial cost and scope

The certified widths below are upper bounds on scratch registers for a
length expression and a zero-extended bit expression. They are independent
of u, a and d.

| Piece | Length | Bit |
| --- | ---: | ---: |
| Initial gate columns | 27 | 62 |
| All transition columns | 25 | 63 |
| Readout columns | 21 | 59 |
| [Complete columns](FccHP/NetSchedule.lean) | 27 | 64 |
| Complete bit string | 29 | 66 |

Joining the three columns with the header, output addresses and baseline
gives 6 + 29 < 100 and 9 + 66 < 100. The streaming compiler therefore
applies. Every sum has a polynomial bound on its value and work. This
argument gives a machine for the circuit description on paired input.
[Keep.source](KEEP_PROOF.md) computes the baseline and supplies the pair. The FCC word construction and fold recovery require additional algorithms.

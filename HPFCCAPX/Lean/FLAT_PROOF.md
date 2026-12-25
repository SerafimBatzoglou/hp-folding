# Gate generation without replaying earlier circuit layers

[Flat.exact](FccHP/FlatProgram.lean) identifies the entire binary source input with an ordered list construction. The inputs to the construction are the fixed machine table and its label numbering, the original bit string, the witness cap, the paired-input length bound, the time allowance, the optimization direction and the baseline. [Flat.program](FccHP/FlatMain.lean) proves the replacement preserves both reduction maps on their required domains. This is an identity of bit strings. Even unused gate references are accounted for.

## From formulas to records

A record consists of the natural numbers of two earlier wires and a binary Boolean operation. Use the same numbering as the [serialized input](FORMAT_PROOF.md), with $t$ input bits numbered starting at zero and all gates following them. For $n$ existing gates the previous circuit output is zero if $n=0$ and $t+n-1$ otherwise. The initial circuit chooses input zero and every new gate becomes the output.

[Flat.add](FccHP/FlatNode.lean) proves that a single append adds the requested record after all old records. Earlier wire numbers survive every subsequent append. For a formula $f$ of cost $c(f)$ starting after $n$ gates, the following list and output rules are exact.

* A leaf emits the empty list and selects its supplied pin.
* A literal emits one constant gate. Its two references both select the previous output, even though its Boolean value ignores them.
* A binary operation on $l,r$ emits the left block starting after $n$ gates, then the right block after $n+c(l)$ gates, then a record referring to both block outputs.

Every non-leaf points to $t+n+c(f)-1$. [Flat.postorder](FccHP/FlatPostorder.lean) proves the list identity by structural induction. In the binary case, appending the left block leaves the original input pin numbers unchanged, and appending the right block leaves the left result's number unchanged.

## Independent blocks and time layers

For a row of formulas $f_j$ use the start offset

$$n+\sum_{i<j} c(f_i).$$

[Flat.row](FccHP/FlatRow.lean) and [Flat.row_tip](FccHP/FlatPins.lean) show that concatenating the resulting lists and retaining their output numbers gives exactly the original shared bank. For a constant cost $c$ the sum simplifies to $jc$.

The [initial row](FccHP/FlatStart.lean) uses the input bits as pins. Its unequal block sizes reflect the delimiter tests. Let $G_0$ be its exact gate count and $W$ the number of indicators per row. Write $c=1+d(2+2d)$ for the size of a transition block with $d$ labels. Before step $j$ there are $G_0+jWc$ gates. At step zero the pins are those of the initial row. At step $j+1$ the pin at address $a$ is

$$t+G_0+jWc+(a+1)c-1.$$

[Flat.stage_pins](FccHP/FlatStage.lean) proves this formula including the jump from initialization. The generator can calculate the input pins for any step without evaluating the contents of the previous tape. The conjunction and disjunction gates still compute the actual transition when evaluated on a witness.

[Flat.exact_schedule](FccHP/FlatSchedule.lean) concatenates the initial records, a list of time layers and the final readout blocks. It holds for any time allowance, including zero, and every legal length bound. [Flat.ordered](FccHP/FlatMain.lean) proves strict reference order at every gate and the polynomial count and quadratic column-size bound.

## Binary identity and checks

[Flat.circuit](FccHP/FlatFields.lean) writes all left references in unary, then all right references, then four truth bits per gate in order $00,01,10,11$. The acceptance and value pins use the [arithmetic formulas](LAYOUT_PROOF.md). The dimension prefix, mode bit and baseline complete the equality.

Run `python3 -B flat_check.py` and `python3 -B source_check.py`. The first script checks 72 tables, 145,680 gates and 360 evaluations against a direct sparse tape, including three successive state updates, left and right moves, writes, a blank and early halting. It independently packs two small instances and compares all 641,734 bits. The second script reads the original dependent gate arrays and tests 234 inputs. The kernel proof covers arbitrary supported machines and arbitrary lengths.

The [uniformity work](TIME_PLAN.md) must still translate the list construction to a polynomial-time machine. A formula with a polynomial number of gates need not be produced quickly by every implementation. The separation of layers removes a source of repeated work and leaves bounded indexing, concatenation and basic arithmetic to implement.

# Exact layout of the source circuit

[Layout.ends](FccHP/LayoutMain.lean) proves a decomposition of each source input description. The serialized fields, in order, are the unary dimension prefix, the direction and circuit data, and the padded baseline. A polynomial-time TM0 produces the prefix from the raw source input. The supplied source algorithm produces the baseline. A second verified transformation produces the exact suffix given the pair of the source input and this baseline. To finish the compiler one must still produce the middle part and combine these computations on the same input.

## Counting gates exactly

Use the notation of the [source proof](SOURCE_PROOF.md). Set $k$ to the witness cap, $L=2|u|+1+k$, $T$ to the evaluator's time polynomial at $L$, $r=L+2T$, $d$ to the number of state-symbol labels, and $w=(2r+1)d$.

A disjunction of $n$ formulas of cost $c$ uses exactly $1+n(c+1)$ gates. The initial false literal costs one gate, and each input contributes its own gates and one OR. Each appended output uses the old bank's wire numbers. No formula's cost depends on the bit it computes.

The initial table has $w$ entries, each normally a one-gate literal. Exactly $k+1$ positions need the delimiter test. The position for slot $j$ is at offset $2|u|+1+j$, inside the initial radius even when $T=0$. Its cost per label is $1+2(k+1)$ for the disjunction checking the existence of a later one, plus one binary selector. Thus the cost above the ordinary literal is $1+2(k+1)$. [Layout.first_cost](FccHP/LayoutSlot.lean) writes this as a sum over slots. Summing by slot first counts each of the $d$ labels once per slot.

[Layout.gates_eq](FccHP/LayoutTotal.lean) combines this count with the exact costs of the transition and output layers. The resulting dimensions are

$$
\begin{aligned}
t &= k+1,\\
m &= L+T,\\
n &= w+(k+1)d(1+2(k+1))\\
  &\quad +Tw(1+d(2+2d))+(m+1)(1+2d).
\end{aligned}
$$

The [polynomial identity](FccHP/LayoutPolynomial.lean) proves all three formulas as evaluations of natural-coefficient polynomials in the original instance length. The constants depend only on the source algorithms.

## Emitting both ends

Every fixed natural-coefficient polynomial has a bounded-sum expression with scratch width at most two. Start a monomial with its coefficient and multiply successively by the length using a left-associated product. Its width is at most one. Append each monomial on the right of the running sum. The same two-register bound survives every addition, regardless of degree or coefficient.

The prefix has length $t+n+m+3$. Its only zero positions, using indices starting at zero, are $t$, $t+n+1$, and $t+n+m+2$. The [header machine](FccHP/LayoutHeadMachine.lean) compares the current index with these three polynomial expressions and uses the [raw string compiler](STREAM_PROOF.md).

The [padding machine](FccHP/LayoutTail.lean) emits $k+1$ bits. It copies the second input, treating absence as zero, and turns on the bit at its length. This agrees with the formal padding operation on arbitrary pairs, including a second component longer than the cap. Feasibility guarantees that the actual baseline fits. Induction on the row length identifies the encoder's sequence of Boolean fields with this exact output.

## Wire numbers at the output

Number the inputs first, starting at zero, and follow them by all gates in emission order. [Layout.emit_keeps and grow_keeps](FccHP/LayoutRank.lean) prove that appending an arbitrary formula or collection of rows preserves these numbers. A non-leaf formula exposes its last gate. Thus when all formulas in a row add $c>0$ gates each, output $j$ lies at the end of block $j$.

The readout is the very last layer. It has $m+1$ outputs of constant block size $1+2d$. Exactly $m-j$ such blocks follow output $j$. Its [wire number](FccHP/LayoutPin.lean) is

$t+n-1-(m-j)(1+2d).$

[Layout.accept and Layout.value](FccHP/LayoutOutput.lean) identify the serialized unary fields of the acceptance pin and each digit pin with this formula at $j=0$ and $j=i+1$ respectively.

## Connecting the components

The middle part comprises the mode bit, the two source-wire lists, the binary truth tables, the acceptance pin and all value pins. [Net.machine](NET_PROOF.md) generates the wire references and their unary encodings. [Keep.source](KEEP_PROOF.md) retains the instance while the baseline solver runs.

## Independent checks

Run `python3 -B source_check.py` and `python3 -B stream_check.py`. The former checks the predicted gate counts, transition pins and readout positions against actual emitted circuits, along with the semantic tests. The latter exercises the marker expressions on dimensions $t=l$, $n=2l^2$, $m=7$ for second-input length $l$, and the suffix writer with cap equal to the square of the first-input length. Cases include truncation, all-zero inputs, and an empty witness. The 970 pairs exercise each of the two additional register programs.

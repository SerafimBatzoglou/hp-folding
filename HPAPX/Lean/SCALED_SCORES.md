# Scaled thresholds without expanding the source score

[Scale.setup](CubicHP/StackSetup.lean) supplies the arithmetic inputs to
the actual threshold circuit compiler. For any valid source, APX
approximation and valid threshold index it computes the candidate
length limit, threshold count, two source machine time limits, score
width, gate budget, binary cutoff and final Boolean test. All programs
are uniform in the approximation request and polynomial time at each
fixed request. [The layout proof](LAYOUT.md) specifies the exact gate list and
wire indices. The [assembly proof](THRESHOLD_MACHINES.md) gives the running time bound.

## The two integer cutoffs

Let $a$ be the value of the source approximation, $v$ the precision,
and $j$ the requested threshold index. Write
$N=(v+1)^j$, $D=v^j$. The [comparison circuit](CubicHP/WireThreshold.lean)
uses the following nonnegative integer limits.

| Direction | Limit | Interpretation of the comparison bit $b=[x\le L]$ |
| --- | --- | --- |
| Maximize | $L=\lfloor\max(0,Na-1)/D\rfloor$ | accept if $Na=0$ or $b$ is false |
| Minimize | $L=\lfloor Da/N\rfloor$ | accept if $b$ is true |

For fixed request the index $j$ is bounded by the threshold count,
so [StackSeedLimit](CubicHP/StackSeedLimit.lean) can generate $N,D$ in
unary by a counted product loop. The binary encoding of $a$ has a
polynomial length bound because the seed and objective machines are
polynomial-time programs. Its value can be exponential in that length.

## One high-bit-first scan

Let $m,d$ be the multiplier and positive divisor in the appropriate
row and $c$ be one for maximization and zero for minimization. For a
processed prefix of numeric value $p$, put $z=mp$ and define

$$q(z)=\left\lfloor\frac{\max(0,z-c)}d\right\rfloor,
\qquad r(z)=z-dq(z).$$

[StackCarry](CubicHP/StackCarry.lean) proves $0\le r(z)\le d$. The
upper endpoint is necessary when $c=1$ and $z$ is a positive multiple
of $d$. For all $z$ the equality $z=dq(z)+r(z)$ is exact.

Reading bit $b$ makes the next scaled value $2z+mb$. Form
$w=2r(z)+mb$. Then

$$q(2z+mb)=2q(z)+q(w),\qquad r(2z+mb)=r(w).$$

Indeed, $2z+mb=d(2q(z))+w$. If $z>0$, the remainder is at least
$c$, so subtracting $c$ from $w$ suffices. If $z=0$, then $q(z)=0$
and the truncated subtraction is identical on both sides. Divide by
$d$ and use the exact remainder identity. The added carry $q(w)$ is
at most $2d+m$.

Store $q$ in canonical little-endian binary and $r$ in unary. Doubling
a nonzero quotient prepends a zero bit. Doubling zero returns the
empty word. Add the carry by repeated binary increment. Every
increment grows the encoding by at most one. After $i$ bits the
quotient consequently has length at most $i(1+2d+m)$. For the
$L$-bit input, the stack loop reads index $L-(i+1)$ while $i<L$.
Thus the high-bit-first scan processes the original little-endian
representation in the required order. The proof uses exactly
$m\,\mathrm{value}(\mathrm{drop}_{L-i}(a))$ as the prefix invariant.
Zero uses the empty binary input and gives zero quotient and remainder.
See [StackDouble](CubicHP/StackDouble.lean),
[StackLongDivision](CubicHP/StackLongDivision.lean) and
[StackScale](CubicHP/StackScale.lean).

Every accumulator has polynomial length in the input length when
$m,d$ are available in unary with polynomial bounds. All intermediate
unary arithmetic is on the small carry, remainder and scales. The
program never needs the whole score or quotient in unary. The
[bounded loop rule](STACKS.md#pairing-conditional-calls-and-iteration)
therefore gives the required time bound.

## Generating gate constants

Dropping $i$ low bits of a binary cutoff yields the value
$\lfloor L/2^i\rfloor$. The first remaining bit gives its parity,
using zero when no bit remains. A comparison to the empty word
decides whether the remaining value is zero. This supplies the
truth table of every [scan operation](CubicHP/StackGateBits.lean)
and its terminal test. The interpretation gate only needs the source
direction, a Boolean input and whether the seed value is zero, since
$N>0$. The other arithmetic inputs involve evaluating fixed natural
polynomials at the source length and the padded query length.
[StackIndex](CubicHP/StackIndex.lean) implements this by structural
induction on polynomials, using sums, products and fixed powers.

## Checks

[EmitScale](EmitScale.lean) emits each final quotient and remainder
record using the Lean update on a high-bit-first input.
[check_scale.py](check_scale.py) compares the full paired bit string
with direct Python integer arithmetic. Tests include 8,288 cases,
32 zero scores, 1,784 full remainders and 96 scores with at least
129 bits. The original [circuit tests](check_comparison.py) separately
exercise the interpretation of these cutoffs on four-bit inputs.

# Machines for the approximation request and its inverse

[StackRatio](CubicHP/StackRatio.lean) proves uniform computability, in
both directions, of the exact order isomorphism used in the HP reduction.
The target specifies computability here. No polynomial in the bit length
of a varying request is claimed. The constants below would be enormous
even for small inputs.

## Bounded arithmetic

We use the [timed stack program rules](STACKS.md) and a string of $n$
ones as an auxiliary representation of a natural number $n$. A
[Count](CubicHP/StackUnary.lean) proof computes that string with a
polynomial budget for each value of the chosen parameter. Its length
bound gives a polynomial bound on the *value* $n$. This restriction
matters later for source objectives supplied in binary.

**Counted iteration.** Suppose a program computes a unary number $n$
and another computes a starting accumulator $a_0$ from input $x$.
At step $i$ hold the original $x$, the index $i$, the remaining
count $n-i$ and $a_i$, using nested binary pairs. With $d=|x|$ the
exact length is $2d+2n+|a_i|+3$. A step program on $x,i,a_i$ produces
$a_{i+1}$. If the remaining count is positive, return the updated
record with a continue bit. Otherwise return a stop bit with $a_i$.
The step program is required to work even at index $n$, where its
answer is immaterial. A polynomial bound on all accumulator lengths up
to $n$ now yields the running time by the [stopping loop](CubicHP/StackIterate.lean).
See [StackClock](CubicHP/StackClock.lean) and [StackFold](CubicHP/StackFold.lean).

Concatenation adds unary counts. Repeated removal of one bit gives
truncated subtraction, which also decides comparison. Repeated
addition computes a product with every intermediate value bounded by
that product. Repeated doubling starting at one computes $2^n$ when
given a bound on the result. To find the greatest witness up to $n$,
start with zero and at step $i$ replace the current value by $i+1$
exactly if the predicate holds there. Induction using the defining
recurrence for `Nat.findGreatest` gives the desired value even if no
positive test succeeds. See [arithmetic](CubicHP/StackArithmetic.lean),
[powers](CubicHP/StackPower.lean) and [search](CubicHP/StackSearch.lean).

For $b>0$, searching $i\le a$ for the greatest $i$ with $ib\le a$
computes $a/b$ rounded down. The remainder follows by subtraction.
Searching positive $i\le b$ with both remainders zero gives
$\gcd(a,b)$, since the gcd qualifies and every common divisor divides
it. [StackFraction](CubicHP/StackFraction.lean) identifies the canonical
numerator and denominator of the rational $a/b$ with the two integers
divided by the gcd. It also identifies the rational floor with natural
division.

## Converting binary words

Mathlib's natural encoding places the least significant bit first,
with zero represented by the empty word. To increment, pop each
initial one onto scratch as a zero. At the first zero or the empty
stack, put a one onto data and transfer the saved zeros back. In
particular a string of all ones grows by one bit. [StackIncrement](CubicHP/StackIncrement.lean)
proves the exact successor equation by induction on the positive
binary representation. Repeating from zero converts a unary count to
the canonical binary encoding. The intermediate length at $i$ is at
most $i$.

For the opposite direction, keep the unread suffix $s$, a total $a$
and a weight $w$, initially the whole word, zero and one. At each
step add $w$ to $a$ if the next bit is one, double $w$ and remove
the bit. The quantity $a+w\,\mathrm{value}(s)$ is invariant since
the low bit contributes its own value and the remaining suffix has
weight two. At the end $a$ is exactly the original value. See
[StackBinary](CubicHP/StackBinary.lean) and [StackRequest](CubicHP/StackRequest.lean).
Here the request itself is the parameter, so the finite set of states
of each trace has a constant maximum size. We do not use this argument
to bound conversion of arbitrary source scores as a function of their
bit length.

## Computing the two maps

[StackRational](CubicHP/StackRational.lean) carries any nonnegative
rational as two computed counts with positive denominator. Addition,
multiplication, subtraction under the proved order condition and
division by a positive rational use the usual common-denominator and
reciprocal identities. The denominator remains positive. Normalization
is needed only when writing a canonical request.

For an APX factor $A>0$ and a rational request $x>1$, set
$u=A/(x-1)$. Compute $v=\lfloor u\rfloor+1$, $J=Av+1$ and the
geometric parameter $2^{4096+8q(10^{50}+192\Delta)+100J}$. Here
$q,\Delta$ are fixed by the reduction. The [ordinate function](CubicHP/Precision.lean)
has $h(0)=0$ and, for $i>0$, $h(i)$ is two raised to the geometric
parameter with $J=A(i+1)+1$. [StackLevels](CubicHP/StackLevels.lean)
forms these exact integers by repeated doubling. Each finite bound
depends only on the parameter under consideration. The stack programs
are uniform.

For the forward direction take $i=\lfloor u\rfloor$ and compute

$$s=h(i)+(u-i)(h(i+1)-h(i)),\qquad y=1+1/s.$$

For the inverse take $z=1/(y-1)$. The required $i$ is the greatest
index at most $\lfloor z\rfloor$ with $h(i)\le\lfloor z\rfloor$.
The [bucket program](CubicHP/StackBucket.lean) uses the bounded search
above. For each request there are finitely many visits. The proof
takes a maximum of the per-visit costs for the bound, while one program
handles all visits. The [interpolation proof](CubicHP/Interpolate.lean)
gives $h(i)\le z<h(i+1)$. Compute

$$u=i+\frac{z-h(i)}{h(i+1)-h(i)},\qquad x=1+A/u.$$

The same interpolation proof supplies every strict positivity
condition, including at the first interval and exactly at knots.
Finally normalize and emit the paired binary integers. The previous
order-isomorphism proof gives inverse identities on the entire rational
domain.

[StackPrograms](CubicHP/StackPrograms.lean) combines both machines with
the previous approximation and length theorems. It also proves that
the request-dependent values $v,J$ and the geometric parameter can be
obtained inside a fixed-ratio polynomial program. The remaining
`Programs` hypothesis asks for two such uniform programs, one producing
the word and one decoding the proposed solution.

## Independent checks

[EmitRequests](EmitRequests.lean) and [check_requests.py](check_requests.py)
cover 4,096 requests $1+p/q$ with $1\le p,q\le64$, parsing the
actual paired word and checking both scanned integers, normalization
and precision against integer arithmetic and Python fractions. The
[stack interpreter](check_stack.py) also checks every increment on
words of length up to 12. The earlier [ratio check](check_ratios.py)
tests 576 cases in each direction on a smaller ordinate function,
including knots. The actual doubly exponential ordinates are handled
by the symbolic proof.

# One invertible function of the requested ratio

[The conditional reduction](CubicHP/RatioReduction.lean) uses a single
order isomorphism of $\mathbb Q\cap(1,\infty)$, fixed before the ratio
and the instance are given. Here is a variant of the interpolation in
[TRANSFER](../TRANSFER.md). Using reciprocals makes the breakpoints
integers, and avoids a separate doubled target error estimate.

## Choosing the threshold denominator

Let $A$ be the positive integer approximation guarantee of the source
algorithm. For requested source factor $x>1$ define
$$
t=A/(x-1),\qquad n=\lfloor t\rfloor,\qquad v=n+1.
$$
Run the [pointwise construction](CubicHP/WitnessReduction.lean) with
$u=v+1$. Since $t<v$ and $A\ge1$, the source guarantee
$u/v=1+1/v$ suffices. With extraction denominator $Q$, degree $36$ and
$J=Av+1$ tests the pointwise theorem permits a target factor
$1+2^{-r}$ where $r=\mathrm{parameter}(Q,36,J)$. The parameter is
defined in [Calibrate](CubicHP/Calibrate.lean).

## Defining and inverting the map

Take $h(0)=0$. At each integer $i\ge1$ set
$$
h(i)=2^{\mathrm{parameter}(Q,36,A(i+1)+1)}.
$$
This integer sequence is strictly increasing. Write $L$ for its linear
interpolation on the nonnegative rationals. The required function is
$$
g(x)=1+\frac{1}{L(A/(x-1))}.
$$
It is strictly increasing by two order reversals. Given $y>1$, set
$s=1/(y-1)$. Find the largest integer $i$ with $h(i)\le s$.
The search is nonempty and bounded by $\lfloor s\rfloor$ because
$h(i)\ge i$. Then
$$
t'=i+\frac{s-h(i)}{h(i+1)-h(i)},\qquad
g^{-1}(y)=1+\frac{A}{t'}.
$$
Indeed $i\le t'<i+1$, so the interpolation gives $L(t')=s$, and
$t'>0$ since $s>0$. Strict increase gives uniqueness. This includes
all knots exactly. See [interpolation](CubicHP/Interpolate.lean) and
[the rational order isomorphism](CubicHP/RatioIso.lean). The formulas
are executable with unbounded integers. Their literal evaluation at
the theorem's constants would be impractical.

## Why the target guarantee suffices

* If $n\ge1$, then $L(t)\ge h(n)=2^r$, so $g(x)\le1+2^{-r}$.
  [Precision](CubicHP/Precision.lean) proves this inequality.
* If $n=0$, then $x>A+1$. The source approximation itself suffices.
  The decoder always starts with that solution and only adopts feasible
  improvements, even for an arbitrary fold. The same word construction
  and decoder therefore work without a special input branch.

[RationalLoss](CubicHP/RationalLoss.lean) uses the inequality
$\mathrm{OPT}\le g(x)\,\mathrm{score}$ and compares the returned
source value with every feasible source value in the appropriate
direction. No division by a score or source value is needed.
[Ratios.guarantee](CubicHP/RatioReduction.lean) proves feasibility for
all folds and source approximation for every fold meeting this ratio.
The source representation, tester and expansion hypotheses remain
explicit. This proves the ratio property. The fixed-ratio polynomial
running time of the reduction remains a separate obligation.

## Independent arithmetic checks

[EmitRatios](EmitRatios.lean) uses a small test sequence
$h(i)=3i+\lfloor i/2\rfloor$ and the same forward and inverse code.
[check_ratios.py](check_ratios.py) locates each segment by scanning
upward from its target ordinate and verifies the line equation by
cross multiplication. For four values of $A$ and 144 rational requests
per value, the test checks both directions, monotonicity, repeated
representations, the denominator and the factor bounds. The cases
include 170 knots and 105 requests in the initial interval.
[Sanity](Sanity.lean) also checks a quadratic sequence by kernel
reduction. The symbolic theorem covers the actual much larger sequence.

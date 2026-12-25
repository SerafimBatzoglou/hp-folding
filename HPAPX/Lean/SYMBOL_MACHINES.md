# Computing the exact packet symbol

[BinaryTower.symbols](CubicHP/StackTowerSymbolProgram.lean) proves
[Coding.SymbolProgram](CubicHP/StackCodeDigit.lean) for every source bound.
Given the scale, a numbered port and the parent bits, one program returns
the actual child bits of [Tower.family](CubicHP/TowerFamily.lean). This
discharges the last premise of [Coding.of_symbols](CubicHP/StackSymbolBridge.lean).

## Homogeneous evaluation

Let $t=2^i$ be the ground field width and $n=2^j$ the degree of the
extension over it. A call has $tn$ coefficient bits $z$ and two $t$-bit
ground elements $r,s$. The result is one ground element. For $n=1$
return $z$. For $n=2h$, let $x$ be the outer generator. Use the
[inverse generator program](FIELD_MACHINES.md) exactly $h-1$ times
on $z$ and split its result into halves $a,b$, so
$z/x^{h-1}=a+bx$. Set $R=r^2+s^2$ and $S=rs$. Return

$$
s\,F_h(a,R,S)+r\,F_h(b,R,S).
$$

[The tape definition](CubicHP/StackFormBits.lean) uses precisely these
operations. [evalStep](CubicHP/StackFormLaw.lean) identifies both halves
by the doubled chart law, then substitutes the two smaller evaluations.
Induction from the one-coordinate chart and transport along the degree
equalities give **evalBits** for every tower depth. There is no division
by a port or by either homogeneous argument. In particular it is valid
to set the port to zero.

[Call](CubicHP/StackFormNode.lean) records the ground depth in unary
and the three tapes as nested pairs. Its input length is
$2i+1+2tn+1+2t+1+t$. The recursion depth $j$ is carried by the
evaluation procedure. Number the four children $0,1,2,3$. The first
two receive the low half and the last two receive the high half,
all with arguments $R,S$. The parent combines answers 0 and 2.
Every child input is at most as long as the parent input and every
answer has length $t$. The local [split and combine programs](CubicHP/StackFormSteps.lean)
use only the proved field operations. Thus the four-child
[recursion theorem](CubicHP/StackQuadCompute.lean) applies. In particular
$2^j=n\le tn$ is bounded by the available coefficient tape and the
largest layer has $4^j=n^2$ entries. This proves
[formFast](CubicHP/StackFormMachine.lean) uniformly in both depths.
[Evaluation](CubicHP/StackFormEvaluate.lean) sets the second argument
to the representation of one, a single one followed by $t-1$ zeros.

## Exact bit and port order

* [point_order](CubicHP/StackPortEncoding.lean) unfolds the inverse
  finite-function numbering and the ground labeling. Ground bit $a$
  is bit $a$ of the port number, starting with the least significant
  bit. Generating those $t$ bits needs only the requested port.
* [initialFast and valueFast](CubicHP/StackParentBits.lean) read each
  parent bit and append a whole ground zero or one block. This is the
  extension chart's initial vector by the coordinate inverse law.
  For evaluation number $m$, square the extension tape $m$ times and
  evaluate the resulting vector at the port. These steps give the
  exact value of the corresponding chart power.
* [flatAt and flatOrder](CubicHP/StackFlattenOrder.lean) track the
  product equivalence used by [Tower.flatten](CubicHP/TowerSymbol.lean).
  Block $b$, bit $a$ goes to index $bt+a$. Block zero holds the port,
  then come the evaluations in increasing order. Checking indices
  below and above the padding boundary proves **padOrder**.
* [symbol_order and levelFast](CubicHP/StackSymbolBits.lean) concatenate
  these blocks, append the prescribed zeros and transport along the two
  width identities. Tabulating the evaluation blocks costs polynomial
  time in the available lengths and unary counts.

## Instantiation at every scale

At a used level write $u$ for the current scale. The cascade already
supplies $u$ in unary, the port index in unary and the parent tape.
By [scale_eq](CubicHP/TowerFamily.lean), $u$ is a power of two.
Compute $\ell=\log_2 u$ from this tape. Then the ground depth is
$\ell+1$ and the extension depth is $8\ell$, giving $t=2u$ and
$n=u^8$. The latter is the exact parent bit count, since the next
scale is $u^2$. Use $20u$ evaluations and output width $u^4$.
For $u\ge4096$ the [width inequality](CubicHP/Exponential.lean) gives
$2u(20u+1)\le u^4$. All these counts are polynomial in the already
supplied data. The calculation requires no enumeration of the field.
The [cascade proof](CASCADE_MACHINES.md) bounds the dimensions and
selects one port at each descent. This completes the machine proof for
the exact labels used by the mathematical word and decoder.

## Independent checks

[EmitForms](EmitForms.lean) runs the binary recursions and emits the
blocks. [check_forms.py](check_forms.py) changes basis by binary
elimination using [the power-basis checker](check_tower_codes.py).
It evaluates the homogeneous sum directly on the recovered coefficients,
including the cases $s=0$, and compares all bits. The test is exhaustive
for $t=1,2,4$ and $tn\le8$, with further degree-eight cases up to 64
coefficient bits. All 75,448 evaluations agree, including 6,084 at
$s=0$. The 336 symbol examples also agree with the independently
enumerated [path computation](check_tower_path.py) and the output
of [the original tower encoder](EmitTower.lean). Six deliberate bit
changes covering port, evaluation, padding and form results were rejected.

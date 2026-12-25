# From packet labels to one field calculation

[**Coding.of_symbols**](CubicHP/StackSymbolBridge.lean) reduces the
APX-hardness proof to [**SymbolProgram**](CubicHP/StackCodeDigit.lean)
for each source approximation bound. This is a runtime obligation
for one step of the explicit tower code, now discharged by
[the symbol programs](SYMBOL_MACHINES.md). The choice of level, packet
count, root label and recursive packet indexing are now proved on
the same [machine model](MACHINES.md) as the word and decoder.

## Bounding the dimensions as they are computed

Write $r$ for the parameter of the current request, $g$ for the number
of edges per part, $s_0=r$, $s_{i+1}=s_i^2$, $b_i=s_i^4$ and
$q_i=2^{2s_i}$. Let $L_0=1$ and $L_{i+1}=q_i L_i$. All counts in
the following programs are unary. For each fixed request, the
[parameter program](CubicHP/StackPrograms.lean) supplies $r$ uniformly,
and repeated doubling gives $2^{2r}$ with a bound depending only
on the request. The computed graph record count gives $g$.

Use $b=\lfloor\log_2(6g)\rfloor$, with value zero at zero. The binary
length of $6g$ minus one, truncated at zero, gives $b$ by the two
defining power inequalities for log base two. Start an index at 1.
Repeat $b$ times, incrementing the index if its bit width is at most
$b$. This is the [original height search](CubicHP/Height.lean), with
final index $h$. The index after $j$ steps is at most $j+1$ and is
nondecreasing. In particular every index queried is at most $h$.
[The root bound](CubicHP/CodeSize.lean) gives

$$s_i\le s_h\le b_h\le r^8+b^2\qquad(0\le i\le h).$$

Thus [an inner fold](CubicHP/StackCodeHeight.lean) can compute $s_i$
by $i$ successive squarings. The bound comes from the mathematical
search and uses only quantities already available to the machine.
The program need not know the answer to the search before starting it.

For a requested index $i\le h$, [compute the span](CubicHP/StackCodeCounts.lean)
$L_i$ by multiplying by $q_0,\ldots,q_{i-1}$. Specifically, the reverse
fold has state $L_{i-j}$ at index $j$ and starts at $j=i$. A step from
$j+1$ to $j$ needs $q_{i-j-1}$. Its exponentiation is licensed by

$$q_a \le L_{a+1}\le L_h = M \le 2^{2r}+6g \qquad(0\le a<h).$$

The first inequality uses $L_a\ge1$. The last is the packet bound
for $r\ge4096$, which holds for the [actual requests](CubicHP/StackCodeCounts.lean).
Only levels strictly below $h$ need a port count. In particular this
loop never computes $q_h$. All states and all intermediate doublings
have a polynomial bound at each fixed request. This proves
**Coding.dimensions** for $M=L_h$ packets and $w=r^4$ bits.

## The root symbol

[Enumerate endpoints](CubicHP/StackVertexIndex.lean) by edge number,
and within each row visit AC, AB, BC, first endpoint then second.
Use $3v$, $3v+1$, $3v+2$ as the internal codes for vertex $v$ of
parts A, B and C. Their injectivity means equality is exact even
when numbers are reused across parts. For the requested endpoint,
a [reverse fold](CubicHP/StackFirstVertex.lean) maintains the index
of the first match in the current suffix. Prepending an equal vertex
sets the number to zero, otherwise increment it. The empty list
starts at zero. The same recurrence gives the length on an absent
vertex. Its unary state is bounded by $6g$.

To obtain bit $i$ of this number $z$, divide by two $i$ times and
check for odd remainder modulo two. The quotients never exceed $z$.
[Tabulate these bits](CubicHP/StackRootBits.lean) in increasing order
through width $b_h$, including all high zero bits. This gives exactly
Graph.label for the requested endpoint.

## Why one path suffices

Suppose there are $n$ starting symbols at level $i$. The expanded
table has $n L_i$ leaves. For leaf $j$ the starting symbol has index
$\lfloor j/L_i\rfloor$. At a step from level $i+1$ to level $i$ its
child number is

$$d_i(j)=\lfloor j/L_i\rfloor\bmod q_i.$$

Indeed, the original grow operation appends a child as the low
digit in a product numbering. Splitting $\lfloor j/L_i\rfloor$ in
radix $q_i$ gives this remainder, while the quotient equals
$\lfloor j/L_{i+1}\rfloor$ by successive division. At level zero,
$L_0=1$ and the starting index is $j$. Induction using this split
proves [Coding.same](CubicHP/StackCascadePath.lean) for arbitrary
starting symbol tables, code functions and leaf indices. With
$n=1$, the unique starting symbol is the root label above.

[At level $h$](CubicHP/StackCascadeStates.lean) store the root
symbol. At the step from $i+1$ to $i$, compute $d_i(j)$ with the
span and port programs and apply the local code to the current
symbol and this digit. The remaining descent from the new state
is the same as the remaining descent from the old one. At level
zero the state is therefore the required leaf. [The machine loop](CubicHP/StackCascadeFold.lean)
carries a single bit vector of length $b_i\le b_h$ between steps.
Each step receives the original tape, the level and this vector.
It can recompute all numerical arguments in polynomial time.

[The final bridge](CubicHP/StackSymbolBridge.lean) reads the desired
bit from this result, completing **Tags** under the symbol-program
hypothesis. The [word and address machines](WORD_MACHINES.md)
and [slice machines](SLICE_MACHINES.md) then apply.

## Remaining symbol computation

At scale $s=s_i$, read the parent of $s^8$ bits and the specified
port. Compute the [actual local symbol](CubicHP/TowerSymbol.lean) of
$s^4$ bits, with the [prescribed fields](CubicHP/TowerFamily.lean),
port order, evaluation order and padding. **SymbolProgram** supplies
the level, scale, request, port number and parent bits by programs.
It requires a uniform program for the result. It supplies no field
operations. In particular the mathematical collision bound alone
cannot discharge this hypothesis. The [homogeneous evaluation proof](HOMOGENEOUS.md)
identifies the tower arithmetic to implement.

## Independent checks

[EmitCascade](EmitCascade.lean) exports the original dimensions and
root symbols and both the original and path-based leaf calculations.
[The Python checker](check_cascade.py) checks the height against
binary length, the span against a sum of exponents and the roots
against a dictionary of first occurrences. Sixty dimension samples
include the height transition around $6g=2^{256}$ at $r=2$ and
packet counts at $r=4096$. Of 213 root queries, 78 repeat vertices
and 21 ask for absent ones.

The checker enumerates all paths by nested products for four small
trees. It uses bit fields for the boundary cases in a larger tree
with three roots and $2^{44}$ leaves per root. It checks 9,197
leaves and 19,719 child digits. These tests use a small function
that selects alternating bits and combines them with the port by
XOR. This isolates indexing and the order of calls. The path identity
in Lean holds for any family, including the tower family. Eight
deliberate corruptions are detected. The small-parameter tests do
not assert the quantitative packet bound outside its hypotheses.

# Exact sizes and random access to simulation wire numbers

The threshold circuit simulates two fixed source machines on many
different input strings. Its gate count has an exact formula. The
input values affect gate contents but most counts depend only on
input lengths and clocks. The single cutoff test at the end of the
score comparison can remove all score simulations. This matters for
computing the addresses of subsequent gates.

[Layout.family_count](CubicHP/LayoutFamilySize.lean) proves the
formula for the actual threshold circuit. [StackFamilySize](CubicHP/StackFamilySize.lean)
implements both its count and its output number by uniform stack
programs with polynomial time at each fixed ratio. The [complete generator](THRESHOLD_MACHINES.md)
supplies the gate contents. [StackFamilyRows](CubicHP/StackFamilyRows.lean)
proves that an indexed gate program suffices to produce the whole
family of unamplified ternary systems.

## The price of each pin

Use the [stable numbering](LAYOUT.md) of wires. The machine window
of radius $n$ contains state pins followed by the cells
$0,\ldots,2n$. Each cell has three pins in the order blank, false,
true. The head is at cell $n$. Let $S$ be the length of the state
list, $K=3S$ the number of state-symbol pairs, and $W$ the number of
these pairs whose transition is a write. Counts use multiplicities,
since the original construction permits repeated states.

Every initial pin emits exactly one gate, including a test of a
variable source bit. At an update each pin computes the disjunction
over the $K$ pairs. The empty disjunction costs one gate. Each pair
requires a state-and-symbol test, a conjunction with the output and
a disjunction, for three gates. A literal output costs one further
gate. State outputs always use a literal. Cell outputs use one only
for a write at the head. Halts, moves and non-head writes reuse
an input wire. Therefore the three prices are

| Layer | State pin $q$ | Ordinary symbol pin $b$ | Extra per head symbol pin $e$ |
| --- | --- | --- | --- |
| Initial | $1$ | $1$ | $0$ |
| Update | $1+4K$ | $1+3K$ | $W$ |

[LayoutPrice](CubicHP/LayoutPrice.lean) proves these prices by
induction over the key list. [LayoutRates](CubicHP/LayoutRates.lean)
sums them to the exact layer length
$$L(n)=Sq+3\big((2n+1)b+e\big).$$

## Where the output of a pin is stored

A positive-cost expression creates its root gate last. Starting with
$m$ wires, the final number of its output is $m$ plus its cost minus
one. Emitting a list splits at any chosen prefix into the prefix
and the remainder starting at the advanced count. A name absent from
the remainder keeps its previous value. Thus the number for any
positive-cost output comes from the last occurrence of its name.
[LayoutPosition](CubicHP/LayoutPosition.lean) proves all three facts.

For a state pin let $d$ be the one-based index of the **last**
occurrence of its state in the list. Its number is $m+dq-1$.
[LayoutStates](CubicHP/LayoutStates.lean) computes $d$ from the
first occurrence in the reversed list. The list is fixed by the
source machine.

At cell $i$ the preceding full cells contain the head exactly when
$n<i$. For the symbol of one-based rank $h\in\{1,2,3\}$ the stable
output number is
$$m+Sq+3\big(ib+[n<i]e\big)+h\big(b+[n=i]e\big)-1.$$
[LayoutCells](CubicHP/LayoutCells.lean) splits the increasing cell
list before $i$, proves the head condition for that prefix and uses
the three successive writes in the selected column. The later cells
cannot overwrite any of its names. These formulas are independent
of the incoming wire values and of the default address of the table.

## Shrinking windows

Write $I$ for the initial layer length function and $L$ for the update
length. For final radius $n$ and time $t$, the simulation first emits
the initial layer of radius $n+t$, then the update layers of radii
$n+t-1,\ldots,n$. Hence its size is

$$B(n,t)=I(n+t)+tL(n)+3bt(t-1),$$

where $b$ is the update price for an ordinary symbol pin. Indeed,
$L(n+i)=L(n)+6bi$. Induction on $t$ sums the progression exactly,
including zero updates. For $t=0$ the selected pin is an initial
output. Otherwise its final layer starts at $m+B(n,t)-L(n)$.
[LayoutWindowSize](CubicHP/LayoutWindowSize.lean) proves the
statement on the actual flat simulation and
[LayoutQuadratic](CubicHP/LayoutQuadratic.lean) proves the closed
sum. [StackPinSize](CubicHP/StackPinSize.lean) and
[StackPinNumber](CubicHP/StackPinNumber.lean) realize the formulas
by unary counts, comparisons and products. All constants depending
on the enumerated machine are fixed for the given APX witness.

## Threshold family

Let $n$ now denote the candidate length bound, $t,s$ the test and
score clocks, $w$ the score width, and $c$ the binary cutoff. Let
$F=B_{\rm test}(0,t)$ and $V=B_{\rm score}(w,s)$. Put

$$D=\begin{cases}
w(V+1),&\lfloor c/2^w\rfloor=0,\\
0,&\text{otherwise}.
\end{cases}$$

The comparison starts with a one-gate constant. Each retained score
digit contributes its simulation and one join. The shortcut also
has one gate, giving $1+D$ in both cases. Add one false constant and
one interpretation gate, then a feasibility simulation and the final
conjunction. The branch size is $P=F+4+D$. Every candidate prefix
has that size. The selector has a fallback of size $P$, then one
branch and three joins per flag. The flags themselves are input
wires. The resulting gate count and final stable slot are

$$G=P+(n+1)(P+3),\qquad s_{\rm out}=(2n+1)+G-1.$$

There is always at least one flag, so the selector root creates the
last gate. [LayoutCounts](CubicHP/LayoutCounts.lean) proves the join
and scan formulas. The [cutoff machine](SCALED_SCORES.md) already
computes the binary suffix test without expanding $c$ in unary.

## From one gate to a family of systems

**Pins.GateReader** receives the request, source bits, valid threshold
index and valid gate index, using unary indices. It must output the
two stable addresses and four truth bits in the [specified binary
record format](TABLES.md). **Pins.reader_iff** proves equivalence
with computing the complete block because the count and output slot
are available. **Pins.all_thresholds** then constructs the entire
table of unamplified constraint systems by valid-index tabulation.
[Pins.reader](CubicHP/StackThresholds.lean) supplies the gate reader. The downstream
amplification, HP word and solution program proofs also remain open.

## Independent checks

[EmitPins](EmitPins.lean) runs the original layer construction and
the new formulas on a two-state machine with moves in both directions,
a halt, erasure and symbol writes. It repeats the tests with the
first state duplicated. [check_pins.py](check_pins.py) counts
individual gates and overwrites a directory of output addresses
using the explicit transition cases. It checks 84 layers, 1,974
pin lookups including 42 repeated names, 30 complete windows and
64 selectors. The selectors include zero width and cutoffs below,
at and above the point where the compiler drops the scan.

The independent parser also predicts the exact control rows around
the simulation subblocks. It steps over the subblocks using a count
from explicit transition cases. It checks both stable addresses and
all four truth bits on 1,296 control gates and verifies all 64 final
output numbers. This is a finite check on the emission order below.

## Construction order

Steps 1 and 2 are proved in [the simulation generator](SIMULATION_GATES.md).
Steps 3 through 5 are proved in [the threshold machines](THRESHOLD_MACHINES.md).
Each list construction must agree with the original order, even
when some gates could be removed without changing a Boolean result.

1. For a pin in the initial layer, read the corresponding position of
   the source prefix paired with the variable candidate prefix. There
   are separate blank, constant and variable cases. For a transition
   pin, the supported key list is fixed. Emit the finite expression
   for the selected state or symbol, using the preceding layer's
   address formulas for the reused inputs. The pair of left and right
   shifts, the head write and the halted branch follow
   [HeadWindow](CubicHP/HeadWindow.lean).
2. Concatenate the state blocks in enumeration order, including all
   occurrences. At zero-based state list index $j$, the block starts at the
   layer base plus $jq$. Use the last occurrence only when reading
   an output. For the tape, concatenate the three symbol blocks per
   cell in increasing cell order. The start of a transition layer can be
   obtained from the full window length by subtracting the layers
   still to run. For an update of radius $r$, subtract the sum of
   update sizes over radii from the final radius through $r$ inclusive.
   The quadratic formula gives this sum.
3. In a retained score scan, emit the digit simulations from the
   highest digit to the lowest. Then emit the true constant and the
   comparison joins from the lowest digit to the highest. For a
   discarded scan emit only the true constant. Follow it by the false
   constant, the interpretation gate and the feasibility conjunction.
   The feasibility simulation precedes the scan.
4. For the selector first emit each branch and its positive flag
   conjunction in increasing length order. Then emit the length-zero
   fallback. Process the flags in reverse order, emitting the
   conjunction of the negated flag with the current answer and then
   the disjunction with the saved positive branch. In particular, the
   two final joins for an early flag occur after the fallback.
5. Use [binary tabulation](TABLES.md) for these variable lists. The
   existing equivalence permits generating the full block first and
   deriving valid-index lookup by projection, or implementing lookup
   directly and deriving the full block.

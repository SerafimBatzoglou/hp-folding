# Writing variable-length circuit descriptions

The machine takes the raw paired input `(u,a)`. Here `u` is the source
instance and `a` is a candidate baseline. The [circuit layout](FLAT_PROOF.md)
places three variable-length columns between a header and a list of
output addresses followed by the padded baseline. We need both the length
and the value of each output bit, with polynomial cost in the **bit**
length of the input.

## Composing bit queries

A [context](FccHP/SeriesContext.lean) specifies the two inputs and the
occupied loop registers. A proof of `Num C b f` supplies a scan expression
of width at most b computing f in *every* environment that agrees on
those registers. Thus a calculation remains correct inside another loop.
[Binding](FccHP/SeriesBind.lean) assigns a fresh register to an index.
Rebinding that same register over the indices strictly below its old
value gives a prefix sum. The loop bound reads the old register before
the assignment. The sum costs two more scratch registers than the larger
of its two subexpressions.

A [word](FccHP/SeriesAppend.lean) supplies expressions for the length and
for the zero-extended bit at any queried position. Write E(w,p) for this
bit and Sᵢ for the sum of the lengths of the components before i. Then

    E(w₀ ⋯ wₙ₋₁,p) = Σᵢ E(wᵢ,p ∸ Sᵢ) [Sᵢ ≤ p].

Subtraction truncates at zero. The guard prevents a component that has
yet to start from contributing its first bit. A component that has ended
contributes zero by extension. [Series.query](FccHP/SeriesJoin.lean)
proves the identity by induction, including empty words and queries past
the end. [Word.each](FccHP/SeriesEach.lean) compiles it using one sum over
components and prefix sums for their starts. Query expressions have
width at most 50, so subtracting a prefix of width below 50 stays within
the same allowance.

At the outermost level the only occupied register is the position.
`Series.compile` specializes the length calculation at position zero
and the query at the actual position. With length width l and query width
b, the conditions 6 + l < 100 and 9 + b < 100 give a `Stream.Spec`.
`Series.machine` then gives a polynomial-time TM0 transducer by the
already verified [streaming construction](FccHP/SeriesEach.lean).

## Gates and formulas

[Columns](FccHP/SeriesColumns.lean) handles each of the left references,
right references and truth tables separately. Appending two gate lists
joins the corresponding columns. Only after all the rows have been joined
do we write the three columns consecutively. A [single gate](FccHP/SeriesGate.lean)
needs two scalar addresses and four Boolean values. Each address uses
its unary representation including the terminator.

For m alternatives each using k > 0 gates, with t inputs and n gates
already present, [Net.alternatives](FccHP/NetAny.lean) proves that the
postorder list consists of the alternatives in order, one false gate,
and m OR gates. Alternative j starts after n + jk gates and has output
wire t + n + (j+1)k − 1. The OR gate at zero-based index i has inputs

    t + n + (m−i)k − 1      and      t + n + mk + i.

Thus the first OR uses the last alternative and the false gate. Each
subsequent OR uses the preceding OR output. Induction on m shifts the
remaining alternatives by k and appends exactly the first alternative's
OR at the end. For m = 0 only the false gate remains, with its two unused
references still serialized. [Net.choices](FccHP/NetChoice.lean)
compiles this list from one indexed alternative. A
[finite table](FccHP/NetLookup.lean) uses a left-associated sum of
equality-gated entries, so increasing the fixed alphabet changes the
expression size without increasing its scratch width.

## Exact boundary

[Series.ends and Series.factor](FccHP/SeriesEnds.lean) certify the two
outer pieces as polynomial-time machines and prove the exact decomposition
of the source description when a is the source solution. These lemmas
do not compute a from u. The [circuit writer](NET_PROOF.md) instantiates the compiler for the middle piece.

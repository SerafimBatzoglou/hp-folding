# Kernel replay of the circular segment certificates

The proof in [FRONTIER](FRONTIER.md) assigns a debt to each history
and its four lists of unfinished rules. This note describes how to
close that finite induction in Lean. The batch checker uses ordinary
kernel reduction. C++ and Python supply data and do not decide the
truth of any Lean premise.

## Checking a block on one reading

Take a block of one or two letters, written uv where v is the last
letter. A source can use either an unfinished rule or any rule in the
grammar. The proof tracks alternatives for earning an amount h on the
block while leaving a certain suffix of masks to match on the following
letters. More precisely, if the suffix consumes the start of the
continuation and the rest earns t, the source must earn at least h+t
on the entire input. This is the predicate in
[FrontierGrant](CubicHP/FrontierGrant.lean).

Slot 0 is special and always asks for an empty suffix on u alone.
Slot 1 denotes a completion on uv. Slots 2 through 87 correspond to
nonempty suffixes. Slots 88 through 172 supply the 85 initial rules.
The table stores a byte per source slot, either zero to ignore it or
one plus a destination. Every nonzero transfer must match the actual
input letters and leave **exactly** the destination masks. The checker
accepts ignoring a possible transfer, which can only reduce the
available tilings. Unused entries outside the supplied ranges cannot
become extra rules.

First collect all completions on u and all continuations across uv.
Let M be a certified completion on u. Independently collect the offers
starting fresh on v, including the option to skip v. Add M to their
credits. Concatenating the completion and the fresh offer proves each
new credit. [FrontierBlock](CubicHP/FrontierBlock.lean) checks the
resulting move for the proposed gain G and loss L.

## Why bit packing is sound

Each suffix has a 256-bit field of a natural number. Bit \(256i+j\)
records slot i at height j. An offer of value h sets the bits from
0 through h in its field. Combining alternatives is bitwise OR.
The original offers and M are below 128, so shifting the fresh mask
by M cannot carry a valid bit into an adjacent slot. A pending target
of value v asks for a single bit at height v in its field. The test
requires completion G, and for every requested height \(v>L\) it
requires support at \(v+G-L\). It implements this with two shifts
and a repeated mask granting heights through L. A smaller request can
discard the suffix and rely on G alone. All target heights and G are
below 128. [FrontierBits](CubicHP/FrontierBits.lean) proves the
field bounds, the effect of the shifts and the mask implication,
including possible truncation at zero. The transfer is worth G−L.

## From blocks to segments

[FrontierProgram](CubicHP/FrontierProgram.lean) checks the tables and
fresh masks on all four readings for both direct bits and all 36 run
pairs. The [rule book](CubicHP/Frontiers/Keys.lean) uses the physical
price function directly, including the special return and the two
rules that always take the low price.

[FrontierCheck](CubicHP/FrontierCheck.lean) checks both blank roots,
all debt ceilings, all successor indices and flags, the weighted debt
inequality and the four block transfers. A restart explicitly targets
the blank state with the required direct bit. The index is ten bits,
followed by four triples of seven-bit amounts M,G,L. Consequently 94
bits suffice per edge. Each state supplies 36 such records in one
integer. [FrontierBatch](CubicHP/FrontierBatch.lean) checks consecutive
states in groups of four and proves that appending two adjacent
verified ranges leaves no gap. A finished graph gives the price
inequality on **arbitrary finite segments** of the compressed streams.

## Reproduction

Build the checked-in modules with Lake. To reconstruct the inputs
run the two commands in [FRONTIER](FRONTIER.md) followed by
`python3 -B frontier_rows.py`. This compares all 44 generated sources
byte for byte. The optional `--write` flag regenerates them.
The generated modules import their predecessors for serial builds,
with at most 128 states per proof module. No search or generation
step is required to check the Lean proof itself.

Run `lake env lean -j2 CheckPacked.lean` for negative controls on a
real 36-edge row. The original witness passes and ten corruptions
fail, including a bad index at the final edge, an extra unit of
credit, an unearned pending suffix and a truncated batch. These
checks use the Lean kernel too. [SEGMENTS](SEGMENTS.md) explains
how the graphs enter the main theorem.

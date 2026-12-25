# Constructing the word and its packet addresses

For any [plan](CubicHP/StackPacketAccess.lean), suppose one has
programs for the graph, the unary dimensions $M,w$ and individual bits
of the two endpoint names of any edge at any packet. This is the
**Tags** hypothesis. The dimensions and graph may vary. The programs
are uniform and run in polynomial time at a fixed approximation request.

* [Weave.generate](CubicHP/StackWordCompiler.lean) produces every binary
  letter of the graph's single HP word in the order of the original compiler.
* [Weave.layout](CubicHP/StackPhysicalLayout.lean) produces both kinds
  of absolute addresses used by the [geometric decoder](SLICE_MACHINES.md).

There is no input packing, prescribed fold, or assumed regularity of
the names. The machine proofs use the [binary stack model](MACHINES.md).
All auxiliary tapes below are internal to the programs. The instance
passed to the HP problem consists only of the word.

## Logical gates

[A table](CubicHP/StackRecords.lean) stores its row count and a
sequence of length-delimited binary records. We can
[map any row program over a table](CubicHP/StackRowLists.lean).
Enumerate the indices from zero through length minus one, look up
the original row and run the program. In this representation
[prefix, suffix and reversal](CubicHP/StackRowParts.lean) are immediate
by computing the resulting length and the original index of each
resulting row. Reversal reverses row order, preserving the bits
inside every record.

[The logical schedule](CubicHP/StackGateRows.lean) is a table of hit
bits paired with unary widths. For each packet start with four misses
of widths $0,0,2,0$. For each bit read the two endpoint bits $x,y$
and append the following six slots of width two. The hit positions,
numbered from zero, are

| Strand | Hit positions |
|---|---|
| AB | $x,2+y$ |
| BC | $3-x,4+y$ |
| AC | $x,2,3,4+y$ |
| Idle | none |

A fixed truth table produces each group of six. Concatenate first
over bits, then over packets. These are exactly the two nested lists
of the original [schedule](CubicHP/Slots.lean). A data strand replaces
hits by four dimers and retains the width on misses. An idle strand
simply takes the widths.

## Supply strands

The original AC compiler scans left to right, keeping an accumulator
of unprocessed widths in reverse order. For a list $p$ write

$$D(p)=p\mathbin{+\!\!+}[1]\mathbin{+\!\!+}\operatorname{rev}(p)
       \mathbin{+\!\!+}[1]\mathbin{+\!\!+}p.$$

The [machine recurrence](CubicHP/StackSupplySuffix.lean) instead
scans the suffix from right to left. Its state $(p,t)$ consists of
the initial run of misses in forward order and the already compiled
remainder. Starting with two empty lists, prepend a logical gate to
the suffix.

* On a miss of width $q$ the new state is $(q::p,t)$.
* On a hit it is $([],\,2::(D(p)\mathbin{+\!\!+}t))$.

For every original accumulator $a$ and suffix $l$ the invariant is

$$\operatorname{supplyAux}(a,l)
  =D(\operatorname{rev}(a)\mathbin{+\!\!+}p)\mathbin{+\!\!+}t.$$

It holds at the empty suffix. A miss prepended to the suffix pushes
its width onto $a$ in the original recursion, which puts that width
after the reversed accumulator. A hit emits the three passes for
the reversed accumulator and a two, then restarts with empty
accumulator. These are exactly the two updates. Setting $a=[]$
gives the required output $D(p)$ followed by $t$. The empty run at
either end and a run between consecutive hits still contribute the
two turns.

For $n$ gates in the suffix the original length formula gives
$3|p|+|t|=3n$. Its range theorem bounds every entry of both lists
by two. The unary table encoding of a list of $k$ such entries
costs at most $7k+1$ bits. Pairing two binary tapes of lengths
$b,c$ costs $2b+c+1$, so the state takes at most
$14|p|+7|t|+4\le21n+4$ bits. [The binary updates](CubicHP/StackSupplyFeed.lean)
use table reversal and concatenation. The bound just proved
licenses the [polynomial reverse fold](CubicHP/StackSupplyPasses.lean).
[The strand table](CubicHP/StackStrandRows.lean) now contains the $g$
AB strands, $g$ BC strands, $g$ AC strands and $3g$ idle strands,
with their original colors and widths.

## The single word

[Each row](CubicHP/StackThroughRows.lean) of width $q$ produces
PHHHPP followed by $q$ copies of PHHPP. Concatenation has the
continuation property of Spell.through for every suffix. In particular
its length with empty suffix is the original span, the sum of $6+5q$.

For a nonterminal strand, read the color of the next strand. Put
$m=(4+6w)M$ and let $s=10000(g+m+10)$ plus one if the colors differ.
[The separator](CubicHP/StackStrandCaps.lean) is PHHHPP followed by
$s-4$ copies of P. The final strand ends with PHHHP.
[Induction on the remaining strands](CubicHP/StackWordPieces.lean)
identifies concatenation of these pieces with Spell.emit. The empty
strand list yields the single letter P. This proves Weave.generate
even when $g=0$ or $M=0$.

## Absolute packet positions

For strand $j$ in a list $L$, subtract the length of the word
generated from the suffix beginning at $j$ from the length of the
full word. [The suffix identity](CubicHP/StackWordCompiler.lean)
proves this gives its origin. In detail, Spell.word_drop identifies
the suffix after dropping the programmed offset, and the leading
PHHH there ensures that the offset did not exceed the word length.

Packet $i$ starts at logical level $z=(4+6w)i$. On data strands use
physical row $z$. On the supply strand compute $a$, the number of
initial misses of the reversed prefix ending just before $z$, and
$b$, the number of initial misses of the suffix starting at $z$.
[The recurrence](CubicHP/StackIdleScan.lean) starts at zero, resetting
on a hit and incrementing on a miss as it works backwards. Its unary
state is bounded by the length of the input list. The return row
is $3z-2a+2b+1$ by [the original visit definition](CubicHP/Indices.lean).
[Take the widths](CubicHP/StackPacketOffsets.lean) strictly before the
chosen physical row. Add their span and two to the strand origin.
These are the exact zero-based indices of the middle H in the
corresponding triples. All calls use unary counts already proved
computable and table lengths already bounded.

## Consequence and validation

[**Coded.programs_of_tags**](CubicHP/StackTagBridge.lean) gives both
the word and checked recovery machines for the actual reduction
once the request-dependent **Coded.TagProgram** has been proved.
**Coded.of_tags** applies the resulting machines to APX-hardness.
[The cascade machines](CASCADE_MACHINES.md) now prove the packet
count and reduce the endpoint bits to one local tower symbol. The
mathematical image and flag bounds for these labels are separate
from the runtime proof.

[The Lean emitter](EmitWoven.lean) exports the reverse-fold states,
completed width tables, return indices, strand records and binary
pieces. [The Python checker](check_woven.py) moves from left to right
and records the physical position on each reverse visit. It checks
all 21,845 logical lists of lengths zero through seven with either
hit bit and either width at each gate, covering 167,481 reverse visits.
For eight graph inputs it independently assembles 20,990,830 letters
including 13,752 H and checks 48 absolute positions. The inputs include
zero edges, zero packets, different widths, and distinct endpoints in
different parts. Six deliberate corruptions are detected. The tests
use small explicit names. They check the functions and serializations
covered by the machine proofs, independently of the tower computation.

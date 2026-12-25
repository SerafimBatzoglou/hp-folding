# Deterministic amplification on finite-support machines

[Rounds.amplification](CubicHP/StackCertifiedAmplifier.lean) proves
the following for the actual fixed amplifier of [the mathematical
proof](AMPLIFICATION.md). Take any nonempty ternary Boolean problem
$P$. There are polynomial-time Turing machines to produce its
amplification $Q$ and, given $P$ and **any** assignment $y$ of
$Q$, to return the specified assignment of $P$. If $P$ is
satisfiable then $Q$ is satisfiable. In this case whenever
$$R\operatorname{errors}_Q(y)<\operatorname{rows}(Q)$$
the returned assignment satisfies $P$. Here $R$ is
[Amplify.threshold](CubicHP/AmplifyConstants.lean).
Satisfiability and the strict inequality are needed for this last
conclusion only. Neither machine takes a satisfying assignment or a
proof of the error bound as input.

[Pins.source_machines](CubicHP/StackAmplifiedFamily.lean) then gives
the source algorithms for every APX witness in the [machine model](MACHINES.md).
Given the request and source instance, one program generates the
complete table of amplified ternary problems, in original threshold
order. At every fixed request the time is polynomial in the source
input size. The reverse program takes a valid threshold index and
any assignment of that amplified problem along with the original
request and input. Its output is exactly [Amplify.candidate](CubicHP/CircuitSource.lean).
It too is uniform and polynomial time at each fixed request. A poor
assignment can yield an infeasible candidate, which the later
selection procedure checks.

This closes the [one-round machine obligation](ROUND_MACHINES.md).
There is no assumed lookup, amplification, expander, tester or PCP
theorem in these statements. [The next compilation step](BOUNDED_MACHINES.md)
supplies bounded-occurrence clauses and the reverse assignment
decoder. The [complete machine proof](MACHINES.md#effectiveness-proof)
continues from those clauses to the HP word and from a walk back to
the assignments.

## Reproduce the permutation tables

Use the [original expander](EXPANDERS.md) with $D=257^8$. Write
$B$ for the fixed set of $D$ labels and $\nu:B\to\{0,\ldots,D-1\}$
for its numbering. At level $j$ we have $N=D^j$ vertices and a
permutation $G_{j,c}$ for every $c\in B$. The record with number
$Dv+\nu(c)$ contains the unary image of $v$ under $G_{j,c}$.
[StackMoveTable](CubicHP/StackMoveTable.lean) reads a supplied table
and constructs a table from a vertex and label evaluator. The
record count divided by $D$ gives the number of vertices.

The initial level consists of the identity on one vertex.
To compute one entry at level $j+1$, write the vertex as
$Dv+\nu(c)$ and split the chosen port label into four seed moves
$h_1,h_2,h_3,h_4$. Perform the following calculations in order.

1. Set $c_1=h_1(c)$ and read $v_1=G_{j,c_1}(v)$.
2. Set $c_2=h_3(h_2(c_1))$ and read $v_2=G_{j,c_2}(v_1)$.
3. Return $Dv_2+\nu(h_4(c_2))$.

[StackGrowTable](CubicHP/StackGrowTable.lean) identifies these
operations with the two consecutive zig-zag moves in the original
recursive definition. Operations on the fixed label type use
[finite selection](GAME_MACHINES.md#fixed-data-and-varying-indices).
The two reads are from the preceding table. They do not recursively
recompute its entries.

For a positive target size $q$, let $J=\lceil\log_D q\rceil$ and
$M=D^J$. The [radix calculation](ROUND_MACHINES.md#count-the-rounds-and-compute-padding)
gives both numbers and $M\le Dq$. For every level through $J$ there
are at most $MD$ entries, each of unary length at most $M$. The
encoded table therefore uses at most
$$2MD+1+MD(2M+1)$$
bits. [StackExpanderTable](CubicHP/StackExpanderTable.lean) uses this
common bound in the loop that builds successive tables. This yields
polynomial time despite the recursion depth varying with the input.
The constants are too large for practical materialization on
ordinary hardware. The theorem concerns polynomial time for a
fixed family.

For the inverse of any numbered permutation, enumerate the input
positions. At each position return its unary index if the image
equals the target and the empty word otherwise. Exactly one index
qualifies. Concatenation gives the required unary string, including
the empty string for index zero. [Count.locate](CubicHP/StackLocate.lean)
proves this general search rule. [StackExpanderMove](CubicHP/StackExpanderMove.lean)
applies it to the same permutation tables.

## Project to every size

For $q>0$ split a port number in $\{0,\ldots,D^2-1\}$ as
$Ds+c$. The pair of vertex $i$ and slot $s$ represents $x=sq+i$.
If $x<M$, apply the covering permutation with port $c$. Otherwise
keep $x$ unchanged. For the result $x'$ return vertex $x'\bmod q$
and port $D\lfloor x'/q\rfloor+c$. All slots are in range since
$M\le Dq$. [StackExpanderPort](CubicHP/StackExpanderPort.lean)
proves this computes both components of the original routing map.
An input vertex of type $\mathrm{Fin}(q)$ already guarantees $q>0$.

## Number and route the occurrences

An occurrence is a pair of a row $i$ and a position $k<3$. Its
serial number is $3i+k$. For a variable $v$ count the positions
owned by $v$ with serial number less than that of $o$. Call this
count its rank relative to $v$.

[StackRank](CubicHP/StackRank.lean) proves that position $i$ in
the original ordered enumeration of the occurrences of $v$ has
rank $i$. Indeed the order was transported from serial numbers.
The enumeration restricted to indices below $i$ is an injection
into the set being counted. Every counted occurrence is in the
enumeration and its smaller serial number forces its index to be
below $i$, giving surjectivity. Thus testing ownership and rank
simultaneously identifies a unique occurrence.
[StackFindPoint](CubicHP/StackFindPoint.lean) implements the count
and its inverse using the original row addresses. Equal variables
in different positions of one row are still distinct occurrences.

At a real occurrence compute its owner, the size $q$ of that
owner's occurrence set, and its rank. Use the projected routing
map to obtain a new rank and a new port. Invert the new rank in
the same set. [StackOccurrencePort](CubicHP/StackOccurrencePort.lean)
shows that the resulting row, literal position and port agree
with the original occurrence permutation.

## Finish the normalized graph

For $r$ original rows there are $D^{\lceil\log_D r\rceil}$ vertices
after padding. A socket consists of a literal position and one of
the $D^2$ ports. At a padding vertex the forward permutation is
the identity and the relation always accepts. At a real vertex
the relation requires the source triple to pass its row and the
source bit and destination bit at the routed positions to agree.
[StackPadMove](CubicHP/StackPadMove.lean) and
[StackPadRelation](CubicHP/StackPadRelation.lean) separate the two
cases before reading a test. The inverse uses unique search over
the numbered vertex and socket pairs.

The [orientation proof](CubicHP/StackUndirected.lean) uses the
forward permutation on one orientation and its inverse on the
other. Both flip the orientation. The reverse relation is the
forward relation at the preimage with the two label arguments
swapped. The [mixing proof](CubicHP/StackMixedPorts.lean) either
takes this constraint move or applies a covering permutation
followed by the inverse of another. The latter case exchanges
the two expander port indices and always accepts. These give the
required next vertex, incoming port and relation for every
normalized vertex and fixed port.

Substitution into the [walk and long-code machines](GAME_MACHINES.md)
and [iteration theorem](ROUND_MACHINES.md) proves both polynomial
machines for amplification. Applying them to the [original source
thresholds](THRESHOLD_MACHINES.md) gives the stated forward and
reverse source programs.

## Independent tests

[EmitPorts](EmitPorts.lean) and [check_ports.py](check_ports.py)
cross-check 4,368 entries of complete tables on a small degree-16
example at levels zero through two. They separately compare 60
forward and inverse samples at levels zero through three of the
actual prime-field family. The Python inverse reverses and negates
the seed moves. On a seven-row fixture the checker independently
sorts 21 real positions by owner and compares ranks, then checks
243 actual forward sockets, including padding, and 15,552 relation
bits. Ninety sampled sockets change row or position. A separate
[permutation check](check_recursive.py) covers 1,108 live slots
and 1,232 padding slots around power boundaries. The full inverse
search on the astronomical fixed port set is covered by the
general proof and exercised on a [small reversible fixture](check_normalize.py).

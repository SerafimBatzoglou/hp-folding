# Bounded-occurrence formulas on the machine model

[Forms.reduction](CubicHP/StackBoundedProblem.lean) proves a
polynomial-time transformation of any nonempty ternary problem
$P$ into a bounded-occurrence three-literal formula $G$, together
with a polynomial-time decoder for **any** assignment $y$ of $G$.
Write $D=257^8$, $p=D^2$. Then

* Each variable occurs at most $1+12p$ times.
* If $P$ is satisfiable, so is $G$.
* At most $2f$ original tests fail on the decoded assignment when
  $f$ clauses of $G$ fail on $y$.

The last assertion needs no satisfiability or accuracy promise.
The bound counts failures, with no division by the different row
counts. [Pins.bounded_source](CubicHP/StackBoundedFamily.lean) composes
this conversion with the [actual amplifier and threshold programs](AMPLIFIER_MACHINES.md).
The result covers every APX witness in the [machine model](MACHINES.md).
The forward program generates all bounded-occurrence problems in
threshold order. For one valid threshold index and any assignment,
the reverse program gives the exact candidate in the mathematical
reduction. Both programs are uniform over requests and polynomial
time at each fixed request. Candidate feasibility is checked in a
later stage.

## From one test to forty clauses

A signed literal is specified by its address and the bit satisfying
it. In the serialized problem a clause is a ternary test with its
three ordered addresses and the truth table of the disjunction.
[Forms.Ready](CubicHP/StackForms.lean) gives the stronger ability to
generate the three addresses and all signs directly from the input.
The [matching programs](MATCHING_MACHINES.md) use these signs and
distinguish positions, even when two addresses agree.

Let $P$ have $r$ rows and $m$ variables. For each row $i$ and each
three-bit pattern $w$, introduce four auxiliary bits $a_0,\ldots,a_3$.
Their numbers are $m+4(8i+\nu(w))+j$ for $a_j$, where
$\nu(w)=w_0+2w_1+4w_2$. Use five consecutive clauses.

1. Require $a_0=1$.
2. Repeat this requirement if $i$ accepts $w$. Otherwise require $a_3=0$.
3. For $j=0,1,2$, use $(a_j=0)\lor(x_{i,j}\ne w_j)\lor(a_{j+1}=1)$,
   where $x_{i,j}$ denotes the bit at the indicated test address.

A unit requirement occupies three identical literals. This gives a
formula $F$ with $L=40r$ rows and $m+32r$ variables. [The index
calculation](CubicHP/StackTestIndex.lean) recovers $i,w$ and the
position in the five-clause block by division and remainder. It uses
the same literal generator as the long-code compiler, here with arity
three. It needs only the original addresses and the predicate at $w$.

For completeness set $a_j$ to one exactly when the actual triple
agrees with $w$ through its first $j$ positions. Conversely, a failed
test forces an unsatisfied clause in its actual pattern block. The
first unit and the three transitions would otherwise force $a_3=1$
against the second unit. Different tests use disjoint blocks, so
[projection to the original variables](CubicHP/PredicateLoss.lean)
does not increase the absolute number of failures.

## Generate the consistency clauses

Number each occurrence of $F$ as $s=3i+j$. The new variable at $s$
belongs to this one position. The first $L$ clauses of $G$ retain
the signs of $F$ and use these new addresses. Each occurrence has
$p$ directed ports. For port $a$ at $s$, let $t$ be its routed
destination within the occurrences of the same original variable.
The two rows with indices
$$L+2(ps+a)+b,\qquad b\in\{0,1\},$$
have addresses $(s,t,t)$ and signs $(b,1-b,1-b)$. Thus they impose
equality and a disagreement fails exactly one of the two rows. A loop
is retained. There are $3L$ variables and $(1+6p)L$ rows.

[StackSumIndex](CubicHP/StackSumIndex.lean) separates the initial
and appended blocks by testing the index against $L$. In the second
block subtract $L$, split off the low bit, then divide the edge
number by $p$. [StackSplitEdge](CubicHP/StackSplitEdge.lean)
computes the endpoint using the previously verified
[occurrence permutation](AMPLIFIER_MACHINES.md#number-and-route-the-occurrences).
The routing uses only addresses. Reinterpreting $F$ as ternary
tests for this subroutine therefore preserves the owner, sorted rank
and exact destination. [StackSplitAddress](CubicHP/StackSplitAddress.lean)
and [StackSplitFormula](CubicHP/StackSplitFormula.lean) prove these
addresses and signs agree with the original split formula. Tabulating
the rows gives the full binary problem. The port count is fixed and
enormous. Only selected entries can be exercised in practical tests.

The [local expansion theorem](CubicHP/PortBounds.lean) gives incident
degree at most $2p$ and expansion factor one. A copy occurs once in
the initial block and at most six times per incident edge, hence the
stated degree bound. Consistent copies of a satisfying assignment
satisfy every clause, including the equality rows.

## Decode arbitrary copies

Count zero votes for each original variable of $F$. Return one if
twice the count is at most the number of occurrences, including
ties and empty groups. [StackSplitVote](CubicHP/StackSplitVote.lean)
groups copies into consecutive triples, proves the inverse indexing
recovers every bit, and applies the amplification voting machine with
no padding. The sign field does not enter the vote.

The minority positions are at most half of each group. Expansion
bounds their total by the number of cut edges. Each such edge has
unequal endpoints and witnesses its own failed appended clause.
A newly failed original clause has at least one changed position,
and each position is in just one original clause. Thus the number
of failures after voting is at most the original-block failures plus
the number of minority positions. [The formal estimate](CubicHP/SplitLoss.lean)
uses the total failure count as an upper bound for each summand,
giving the certified $2f$. Projection to the first $m$ bits then
gives the bound for $P$.

[StackStateInput](CubicHP/StackStateInput.lean) preserves the source
payload while running a decoder. It passes the decoded assignment
to the next program with that same payload. [Pins.agree and
Pins.compose](CubicHP/StackBoundedFamily.lean) identify this composition
with the original `Clause.unsplit` and `Constraint.decode` applied to the actual
source candidate function. No matching or packing assumption is
needed to run this decoder.

## Independent checks

[EmitBounded](EmitBounded.lean) uses a ternary predicate with repeated
and unused addresses. [The Python checker](check_bounded.py) rebuilds
all forty original and forty copied rows. It separately computes the
prime-field permutation at seven ports for each of 120 occurrences.
The 840 sampled arcs include 384 changes and 456 loops, giving 1,680
checked consistency clauses. The decoder comparison uses 128 distinct
copy assignments with 2,527 conflicting groups, 1,344 nonempty ties
and 256 empty votes. Seven deliberate changes to signs, addresses,
row indices, votes or projected bits are all rejected. The experiment
checks the emitted mathematical maps. The time bounds and their
implementation on the machine model are proved generally in Lean.

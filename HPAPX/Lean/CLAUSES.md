# From three-literal clauses to a single HP word

[Clause.guarantee](CubicHP/FormulaReduction.lean) discharges the matching
and graph constructions in [the threshold theorem](THRESHOLDS.md).
The remaining [FormulaSource](CubicHP/FormulaSource.lean) assumption is
a family of bounded-occurrence three-literal formulas with witness
recovery. No occurrence order, graph, packing or folding witness is
supplied to the word compiler. [The bounded-occurrence programs](BOUNDED_MACHINES.md)
generate these signed formulas and recover source candidates from
arbitrary assignments on the deterministic amplification route. The
[matching programs](MATCHING_MACHINES.md) implement the occurrence
order, all triples and recovery from a selection.

## Hypotheses and loss

Each instance has $l>0$ clauses and three indexed occurrence positions
per clause. Repetition is allowed. Position $i$ has a variable $v_i$
and a sign $s_i\in\{0,1\}$, the value that makes it true.
Each variable occurs at most $B$ times, with $B\ge1$.

For each satisfiable threshold test we require a satisfying formula
assignment and the ability to recover an accepting threshold witness
from any assignment failing $f$ clauses with $qf<l$. The formulas need
not distinguish the unsatisfiable tests because the final selector
checks feasibility and chooses the best value. The construction and
recovery functions must still be supplied on all inputs.

The [matching system](CubicHP/Tokens.lean) has $n=6l$ elements in each
part, and $21l$ indexed triples. From a matching missing $a$ triples
the decoder returns an assignment with $f\le Ba$. Thus $6qBa<n$
suffices for recovery. Composing with [the graph step](MATCHING.md)
requires $4032qB\,j<g$ for a packing missing $j$ triangles. This is
the exact constant used in the Lean instantiation of the threshold
bound. The improvement over $(2B+1)a$ in the manuscript uses only
first-part losses and charges both kinds of bad clause to the same
pool of missing rows.

## Occurrences and triples

[OccurrenceCycle](CubicHP/OccurrenceCycle.lean) enumerates the
positions of each variable in clause order. At an occurrence, take
the next position on this list with wraparound, and the previous
position for the inverse. The list is nonempty at any queried
occurrence. Singletons map to themselves. The $k$-fold successor
of position $a$ in a list of length $d$ has index $(a+k)\bmod d$,
so $d+b-a$ steps reach position $b$. This proves
[the orbit property](CubicHP/OccurrenceOrbit.lean) for every pair of
occurrences of the same variable. Unused variables need no cycle.

Each first and second part has a row for each occurrence and three
additional rows per clause. The third part has alternatives $(i,b)$,
one for each occurrence and bit.

* For occurrence $i$, choosing value one uses the first and second
  rows at $i$ and the alternative $(i,0)$. Choosing zero uses the
  first row at $i$, the second row at its successor and $(i,1)$.
* The special row pair of a clause may use any $(i,s_i)$ of that
  clause. The other two row pairs are fillers. Each has a choice of
  any of the six alternatives of the clause.

Every element has an [explicit incident triple](CubicHP/ClauseOwners.lean).
Use the one choice on variable rows, either sign on a filler, and a
prescribed occurrence on a special row. An alternative always occurs
in a variable choice. The [degree proof](CubicHP/ClauseDegree.lean)
assigns distinct indices in a six-element set to triples at each row.
A variable row has at most two choices because the successor is a
permutation. A special row has three, a filler six. An alternative
belongs to one variable choice, at most one special and two fillers.

## Completeness

Given a satisfying assignment, use it for every variable choice.
On each variable the first-to-second map is either the identity or
the successor permutation. Its remaining alternative at each occurrence
is the assigned bit. In each clause pick one satisfied occurrence.
[Rotate](CubicHP/AssignRows.lean) the three occurrence positions so
that the special pair uses this occurrence, and use the other two
available alternatives on the two fillers. The three part projections
are injective. [Clause.complete](CubicHP/ClauseComplete.lean) therefore
gives a matching with $6l$ triples, one per first row.

## Rounding

Set a variable to one if some occurrence has a matched one choice.
Otherwise set it to zero. Suppose all first-part occurrence rows of
this variable are covered. If one choice is zero, it occupies the
second row of its successor. The successor is covered, so it must
also choose zero. Traversing the cycle gives zero everywhere. In the
remaining case every occurrence chooses one. Hence the
[decoded value](CubicHP/Truth.lean) agrees with every choice of that
variable. This proof requires no separate coverage condition on its
second rows.

If a special row is covered by $(i,s_i)$ and the variable of $i$
has all first rows covered, its choice uses the opposite of its
decoded value. These two triples cannot take the same alternative.
Thus the decoded value equals $s_i$ and [the clause is true](CubicHP/Satisfied.lean).

There are exactly $a$ uncovered first rows. A missing special row can
charge its own clause. A missing variable row can charge all clauses
touching that variable, at most $B$. Filler rows require no charges.
The preceding paragraph proves that the union of these sets contains
every failed clause. Bounding the union by the sum of the individual
sizes proves [Clause.loss](CubicHP/ClauseLoss.lean).

## Independent checks

[EmitClauses](EmitClauses.lean) exports the actual three projections of
every triple. [The checker](check_clauses.py) tests all five variable
equality patterns on one clause with every sign pattern, plus three
four-clause examples with longer cycles. It checks element coverage,
degrees, cycle order and perfect matching construction for each
satisfying assignment. On the 40 one-clause cases it enumerates every
partial matching, including empty and perfect ones, checking rounding
and uniformity on each completely covered variable. Larger formulas
are covered by the universal Lean proofs.

The result is conditional on the family of formulas with witness
recovery. The mathematical code family still uses finite field choices.
Polynomial-time implementation, the external tester and the remaining
complexity requirements are tracked in [the handoff](../STATUS.md).

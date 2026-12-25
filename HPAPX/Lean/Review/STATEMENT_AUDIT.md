# Reading the independent challenge

The two [questions](Challenge.lean) are **targetVerified** and **hard**
in the [standalone statement](Statement.lean). The following checklist
compares that file with the [problem and proof guide](../../CAMPAIGN.md)
and the [reduction convention](../../TRANSFER.md). It can be used without
reading the solution modules. This is a specification audit by the
author of this validation, with no claim of a separate expert referee.

## Physical target

* **Instance.** Bits is a list of elements of Fin 2. Each position
  contributes exactly one letter. A 1 means H. Every word is admitted.
  The reduction returns one such list. It supplies no layout, advice
  bits, graph, boundary condition or auxiliary string to the folder.
* **Feasibility.** Walk n assigns an integer triple to every one of
  the n indices. The two conditions are injectivity of this assignment
  and Manhattan distance one for consecutive indices. Thus P sites
  participate in self-avoidance. No origin, boundary box, first step,
  turning rule or endpoint is specified.
* **Objective.** contacts sums over i with letter 1, counting j with
  letter 1, distance one and i+1 strictly less than j. The order counts
  each pair once. For example, a four-H unit square has just the one
  end-to-end contact. The same square with P at either end has none.
  A line has zero. No score is subtracted for any other adjacency.
* **Interface.** A walk description lists signed directions using
  three bits per step. There are six valid triples. The final default
  of direction is reached only for negative z on a legal walk after
  excluding the other five vectors. Two walks with the same steps
  differ by translation on nonempty words. The length condition
  gives an empty description for both zero and one letter.
  Quantification over physical walks prevents loss of legal placements.
  The equivalence in targetVerified also prevents the verifier from
  accepting any extra solution strings. The score must be correct on
  every walk, including distinct representatives of one description.

## Computational model

1. **Encodings.** Each bit maps to one nonblank Boolean tape symbol.
   Pairing prefixes each first-component bit with true and follows
   that component with false. The other component is unchanged.
   The length is exactly twice the first length plus the second
   length plus one. The rational input encodes its positive numerator
   and denominator separately. Scores use Mathlib's binary natural
   encoding. The tape alphabet has a separate blank, so a trailing
   zero bit is observable.
2. **Machine.** In computesWithin, Q, its start state, a deterministic
   transition function and a finite support are chosen before the
   input. Mathlib's Supports includes the start state and is closed
   under transitions. Each run starts with the given tape. It reaches
   the exact output tape after t iterations and halts. For poly the
   same natural-coefficient polynomial bounds t at the input bit
   length for every run. A proposition saying merely that the machine
   halts would be too weak.
3. **Source.** Validity is a promise on binary input strings. The
   theorem therefore covers polynomially recognizable valid sets.
   The feasible answers have polynomial length, the decision
   algorithm works for all candidate strings on valid inputs, and
   scoring is required on feasible ones. A single polynomial-time
   seed must be feasible everywhere on that promise and within one
   fixed integer factor A greater than zero. Any constant bound can
   be rounded up. The objective takes nonnegative integer values.
   The comparison inequalities include the zero case.
4. **Quantifiers.** For every such source, one ordered bijection of
   rational factors above one and one pair of algorithms are fixed
   before the request. Both ratio directions and both reduction maps
   are uniformly computable. The word and answer algorithms have
   polynomial bounds for each fixed factor. The answer machine receives
   the instance and the walk description. The polynomial bound is in
   their paired length, including arbitrary candidate strings.
5. **Guarantee.** Every walk must yield a feasible answer. If every
   competitor scores at most c(r) times the walk's score, then every
   feasible source answer has value at most r times the returned
   value in maximization. For minimization the returned value is at
   most r times each feasible value. No division by an objective
   occurs. These are the four requirements of [PTAS reducibility and
   the universal quantifier for APX-hardness](https://www.csc.kth.se/~viggo/wwwcompendium/node5.html).

## Independence and limits

The proof project represents the same geometry by a six-vector set,
a list of H/P letters and an optimum chosen by existence. The challenge
uses coordinate distances on binary indices and compares against
every competing walk. It defines the machine run directly in Mathlib.
The [solution](Solution.lean) has to prove the correspondence. The
[trace](Check.lean) requires the original two certificate roots.
The challenge and solution import separate builds of the same
reviewable statement file. The proof author had access to this file.
Comparator checks the formal constants and definitions. The reader
still judges this statement against the intended problem.

The result makes no assertion of APX membership, a concrete fixed
inapproximability factor, a polynomial dependence on variable precision,
or hardness for another lattice. The manuscript's separate NP-hard
score gap is outside the comparison.

# Three-literal formulas to a single FCC word

This formalizes Section 2 of [SOURCE](../../HPAPX/SOURCE.md) and composes it with [matching recovery](TORUS_RECOVERY.md). A formula has $v$ Boolean variables and $\ell$ ordered clauses, with three occurrence slots per clause. A sign is the Boolean value that satisfies its literal. Repeated variables, repeated clauses, tautologies, contradictory signs, singleton occurrences and unused variables are allowed.

## The indexed construction

[Clause.scheme](FccHP/ClauseRows.lean) numbers $6\ell$ elements per part and $21\ell$ triples. In the first two parts allocate one element each per occurrence and three private pairs per clause. In the last part give each occurrence $x$ two alternatives $(x,b)$. Cycle the occurrences of every variable in input order. Write $x'$ for the successor.

* The true choice for $x$ uses $x$ in both of the first two parts and $(x,0)$ in the third. The false choice uses $x,x'$ and $(x,1)$.
* For the first private pair of a clause, there are three triples, one for each occurrence and its satisfying alternative. Each remaining private pair has six filler triples using either alternative at any of the three occurrences.

Every element occurs. The first two parts have degree two on variable slots, three on special slots and six on fillers. An alternative occurs in one choice, at most one special row and two fillers. [Clause.bounded](FccHP/ClauseDegree.lean) proves the required degree bound of six on the numbered instance.

## Perfect completeness

Use the chosen truth value of each variable at all its occurrences. This permutes the second-part variable slots and leaves exactly the alternative carrying that truth value at each occurrence. For a satisfied clause, swap its first position with the first satisfied position. Use the resulting permutation to assign the three spare alternatives to its three private pairs. This supplies the required satisfying sign on the special pair. [Clause.perfect](FccHP/ClausePerfect.lean) proves that these $6\ell$ choices are a matching.

## Recovery by charging one part

Let $L$ be any matching and $a=6\ell-|L|$. There are exactly $a$ holes in the **first** part. [Clause.decode](FccHP/ClauseDecode.lean) assigns false to a variable if any of its false choices occurs in $L$, and true otherwise. A variable is clean when none of its first-part slots is a hole. For such a variable a false choice at $x$ precludes a true choice at $x'$ since both would use the same second-part slot. Thus falsity propagates through the [entire cycle](FccHP/ClauseCycle.lean). If there is no false choice, all slots are true. This argument also works for a cycle of length one.

A covered special pair uses a satisfying alternative of some occurrence $x$. If its variable is clean, the opposite of its decoded value is already used by the variable choice. The special alternative must therefore agree with the decoded value. Consequently each failed clause has either a hole on its special pair or a variable with a first-part hole. Charge each missing private slot for its own clause, and each missing variable slot for all clauses containing its variable. For a positive occurrence bound $B$, the union of these sets has size at most $Ba$. [Clause.recovery](FccHP/ClauseRecovery.lean) proves this for arbitrary matchings, improving the manuscript's $(2B+1)a$ bound by avoiding a charge for the second part and paying for both kinds of holes from the same budget.

## One word for a family

[Clause.formula_family](FccHP/ClauseFamily.lean) applies to a nonempty indexed family of nonempty formulas with occurrence bound $B\ge1$. For desired accuracy $K$ it uses matching parameter $6BK$ and hence graph parameter $5688\cdot6BK$. The code and word are fixed before the fold. For each formula the algorithm [scans the decoded assignments](FccHP/ClauseBest.lean), retaining one with the fewest failed clauses among all copies and the all-false fallback. For every fold within ratio $1+2/2^r$ and every index $i$ through which all formulas are satisfiable, the returned assignment has
\[
  K\,\#\text{failed clauses at }i < \ell_i .
\]
Neither the good copy nor the end of the satisfiable prefix is supplied to the algorithm. The theorem has a word-length bound. [The machine proof](TIME_PLAN.md) incorporates the [deterministic encoder](TOWER_PROOF.md).

## Independent checks

After building, run `python3 -B clause_check.py`. Python builds the tables directly and checks Lean's numbered triples, failure counts, forward matchings for all satisfying assignments, reverse assignments and deficit inequality. The 27 inputs include an empty formula and an inconsistent formula. Across 2,394 rows and 432 assignments, 224 assignments gave perfect constructions. The decoder passed 5,078 tests, including every matching of the empty instance and three one-clause instances (3,698 in total). The larger cases use a fixed seed to generate greedy matchings. These tests are separate from the general theorems.

# Rational source thresholds and selection

[SourceRatio](TriAPX/SourceRatio.lean), [SourceChoice](TriAPX/SourceChoice.lean) and [SourceTransfer](TriAPX/SourceTransfer.lean) prove the final comparison in Section 10 for both directions of optimization. The formula construction and witness decoder are still explicit hypotheses of Source.Task.transfer.

Let the ratio sought be $H/D$ with $H>D>0$ integral. Suppose a known feasible seed has value $a$ and satisfies the coarse approximation bound with integer factor $R\ge1$. Use $T=DR$ tests, indexed $0,\ldots,T-1$. For $i$ in this range test for a feasible solution of value $z$ with
\[
 a H^i\le z D^i \quad\text{for maximization},\qquad
 z H^i\le a D^i \quad\text{for minimization}.
\]
The last, implicit threshold $T$ cannot be reached for positive $a$. Indeed, induction using $H\ge D+1$ gives $(D+i)D^i\le D H^i$, so $R D^T<H^T$. At threshold $T$ one would have $z>Ra$ or $a>Rz$ respectively. The explicit bound on $T$ replaces the least-exponent search and depends only on the requested ratio and the coarse factor.

For each inhabited test, suppose the associated bounded-occurrence formula is satisfiable and every assignment below the prescribed failure fraction recovers a successful witness. Satisfying any threshold implies satisfying all earlier ones. Hence [the weighted theorem](WEIGHTS.md) gives at least one successful candidate on each inhabited test. The conversion enumerates all tests and copies, skipping failed decodes and infeasible candidates, and selecting the best objective together with the seed. Selection preserves feasibility even on folds outside the approximation guarantee. It also preserves every threshold met by any feasible candidate.

Suppose the selected value $y$ missed the ratio against a feasible competitor $z$. Whenever $y$ meets threshold $i$, the strict ratio failure forces $z$ to meet threshold $i+1$ by cross multiplication. At each inhabited explicit threshold the selection also meets it. Starting at zero, this reaches the impossible threshold $T$. If $a=0$, maximization forces every feasible value to vanish by the coarse bound, while minimization retains a zero solution by comparison with the seed. This case uses no division.

The conclusion compares against every feasible competitor. No optimization oracle, last inhabited index, or certificate of unsatisfiability is used by the selection algorithm.

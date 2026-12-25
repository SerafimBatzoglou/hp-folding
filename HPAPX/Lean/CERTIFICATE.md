# Lean certificate for unrestricted simple-cubic HP folding

**Theorem.** Maximizing the number of unordered, nonconsecutive HH
contacts of a single binary word on the simple cubic lattice is APX-hard
under deterministic PTAS reductions. Both ends are free.

The [Comparator check](Review/README.md) validates this certificate
against a separate [Mathlib specification](Review/Statement.lean).
The [statement audit](Review/STATEMENT_AUDIT.md) explains how the two
questions encode this claim and what a reader still needs to judge.

Start with [APXHardness.lean](CubicHP/APXHardness.lean). Its three
statements are in the namespace `CubicHP.Machine`.

| Theorem | What it gives |
| --- | --- |
| `unrestricted_cubic_hp_apx_hard` | The closed proposition [APXHard](CubicHP/MachineMaps.lean) |
| `unrestricted_cubic_hp_certificate` | The same theorem together with a polynomial verifier and score machine for HP |
| `unrestricted_walk_transfer` | The same reduction with the guarantee displayed on arbitrary physical folds |

## What is quantified

Fix **any** [binary task](CubicHP/MachineTask.lean) with a polynomial
bound on feasible candidate lengths, polynomial algorithms for feasibility
and for the binary natural objective on feasible pairs, and a polynomial
algorithm returning a feasible answer within a positive integer factor
$A$. A constant approximation bound can always be rounded up to an
integer. Source validity is a promise. The quantifier includes sources
with polynomial-time validity tests. The source direction may be
maximization or minimization. These are the data of an APX source.
There is no assumption about access to its optimum or to a hard problem.

There exists one [reduction](CubicHP/MachineMaps.lean) for this source.
For any rational $x>1$ and valid input $a$, it returns one binary word
$w$. For **every** unrestricted fold $f$ of $w$, its answer $y$ on
the encoded directions is feasible. If

$$
\operatorname{OPT}_{HP}(w)\le c(x)\operatorname{score}(f),
$$

then for **every** feasible source answer $z$ we have
$V(a,z)\le x V(a,y)$ for maximization, or $V(a,y)\le x V(a,z)$ for
minimization. This includes zero values. The same maps work for every
request and every input.

[Model](CubicHP/Model.lean) defines a fold solely by injective positions
in integer triples and differences from the six signed unit vectors at
successive indices. Both indices of a score contribution must be H, and
$i+1<j$ counts the pair once. [Direction.decode](CubicHP/DecodeWalk.lean)
tests the length and walk conditions. Encoding any fold and decoding it
recovers a translated copy with exactly its score. [Direction.performance](CubicHP/HPInstance.lean)
identifies the binary performance test with comparison to the unrestricted
optimum. The empty word is allowed. Every binary input is valid and a line
is always feasible. The [HP verifier](WALK_VERIFIER.md) bounds candidate
length by three times the word length and implements feasibility and score.

## Reduction convention and machine obligations

The following is the correspondence to [Definitions 8 and 10 in the
approximation compendium](https://www.csc.kth.se/~viggo/wwwcompendium/node5.html)
used by [the manuscript](../TRANSFER.md). The proof works on rational
requests greater than one throughout.

| Requirement | Checked fields |
| --- | --- |
| Produce a valid instance in polynomial time at fixed request | All binary words are valid. **Effective.target** and **target_time** compute the word. |
| Convert each feasible solution in polynomial time at fixed request | **Correct.feasible**, **Effective.solution** and **solution_time** cover the paired input. |
| Give a computable invertible ratio map | **Maps.ratio** is an order isomorphism. **Effective.ratio** and **inverse** compute both directions. |
| Transfer the approximation guarantee | **Correct.close** uses [meets](CubicHP/RationalLoss.lean), which compares with all feasible answers. |
| Quantify over APX sources | **APXHard** quantifies over all tasks and all **Task.Approximation** witnesses. |

The formal model uses finite-support deterministic single-tape machines
with two data symbols and a separate blank. Time is measured in machine
steps as a function of the actual input bit length. The paired length is
linear in the two lengths. [Fast](CubicHP/StackFast.lean) provides a
single program before choosing the request-dependent polynomial.
[Stack.effective](CubicHP/StackReduction.lean) gives both uniform
computability with the request present and the polynomial bounds after
fixing it. The constants are enormous. No polynomial dependence on the
precision or practical size bound is claimed.

## Proof path and differences from the manuscript

1. [Source simulation](MACHINES.md) and [threshold machines](THRESHOLD_MACHINES.md)
   compile the given algorithms into exact tests of padded candidates.
   Use $v=\lfloor A/(x-1)\rfloor+1$ and $J=Av+1$ tests with multiplier
   $(v+1)/v$. The last feasible test suffices. Selection includes the
   seed and compares all feasible answers. The [ratio map](RATIOS.md)
   uses reciprocal interpolation with [both algorithms proved](RATIO_MACHINES.md).
2. [Direct amplification](AMPLIFICATION.md) and its [machine proof](AMPLIFIER_MACHINES.md)
   replace the assignment tester cited in the manuscript. A sufficiently
   good assignment to an amplified satisfiable system decodes through
   the rounds to an accepting circuit input. The construction includes
   [explicit expanders](EXPANDERS.md). The final proof needs neither an
   assignment-testing hypothesis nor an external PCP theorem.
3. [Bounded occurrences](BOUNDED_MACHINES.md), [matching](CLAUSES.md)
   and the [smaller punctured torus](MATCHING.md) give degree at most 36,
   perfect completeness and quantitative recovery. The torus has side
   six. Its actual tables and their finite checks are in the proof.
   [Amplify.threshold_source](CubicHP/CircuitReduction.lean) supplies the
   source contract with extraction denominator $q$ given by **Amplify.Q**
   at **Amplify.threshold**.
4. [Weighted copies](THRESHOLDS.md) put all tests in one graph. Integer
   copy counts use floor plus one, including on exact division.
   [The union machines](UNION_MACHINES.md) generate the graph and
   recover candidates in order. The last feasible index is used only
   in the proof.
5. [Forward geometry](FORWARD.md), [local rigidity](PHYSICAL.md),
   [packet comparisons](PACKETS.md) and [extraction](EXTRACTION.md)
   prove the two directions on the actual word. [The code proof](CODING.md)
   controls collisions for neighborhoods chosen by the fold.
   For $g$ edges per type, $\Delta$ the degree bound and $j$ missing
   triangles in a comparison packing, [Graph.transfer](CubicHP/GraphTransfer.lean)
   bounds the number $d$ missing after decoding a fold of factor at most
   $1+2/2^r$ by
   $$
   2^r d\le(10^{50}+192\Delta)r^{28}(g+2^r j)
   $$
   when $r\ge4096$ and $g\ge 2^{2r}$. The [parameter proof](CubicHP/Calibrate.lean)
   supplies the two strict loss inequalities for the weighted recovery.
6. [Word generation](WORD_MACHINES.md) and [fold extraction](SLICE_MACHINES.md)
   compute all letters and packet comparisons from the actual dimensions
   and labels. [Cascade](CASCADE_MACHINES.md), [field arithmetic](FIELD_MACHINES.md)
   and [symbol computation](SYMBOL_MACHINES.md) prove these inputs
   computable. **BinaryTower.symbols** now supplies the last premise of
   [Coding.of_symbols](CubicHP/StackSymbolBridge.lean). The resulting
   machine fields apply to the very maps proved correct by
   [Hardware.correct](CubicHP/SourceTransfer.lean).

## Reproduction and limits

Use the [replay commands](README.md#replay) and the committed Lake
manifest. Direct dependencies are Lean 4.36.0,
[Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and [lean-np-complete at 72a959ca](https://github.com/starpos/lean-np-complete/tree/72a959ca6179763ede06f869588fc400b659fc32).
The latter supplies the machine interfaces, encodings and simulation
infrastructure. No NP-completeness assertion is an assumption here.

[Audit.lean](Audit.lean) checks the transitive axioms of all 10,236 local
declarations across 719 modules. Only **propext**, **Classical.choice**
and **Quot.sound** occur. [Trace.lean](Trace.lean) follows local type
and proof references from the bundled certificate and physical corollary.
It reaches 7,412 declarations in 679 modules, checks named dependencies
along the proof path, and rejects dependencies on the optional tester
contract, its conditional transfer theorem and the earlier abstract
code-family existence proof. [Sanity.lean](Sanity.lean) checks small
examples and the public signatures. Fresh replay uses Lean's own kernel.
Finite comparisons and the dependency trace supplement the kernel checks.

**Scope.** There are no remaining premises to discharge for **APXHard**.
The formal claim uses the binary machine model above. Equivalence to
other computational formalisms is outside the certificate. The separate
[fixed NP-hard score gap](../GAP.md) in the research manuscript invokes
a PCP gap theorem and has no end-to-end Lean certificate here. The
[alternative tester route](HOMOGENEOUS.md) retains its stated hypotheses.
Independent expert review of the theorem statement and manuscript is pending.

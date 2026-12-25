# Lean verification of square-lattice HP approximation hardness

**Proved in Lean 4.** [SquareHP.square_hp_apx_hard](SquareHP/SquareHardness.lean) proves deterministic APX-hardness of one unrestricted square-lattice HP word. **SquareHP.square_hp_reduction** expands the quantifiers, includes the target verifier, and gives the approximation guarantee on every physical walk. See the [verification record](STATUS.md) and [mathematical statement](../APX.md).

The geometry follows the square proof. The source reduction uses the [verified weighted graph route](SOURCE.md) in place of the paper's external results and its particular matching construction. The statement covers deterministic PTAS-reductions for natural-valued maximization and minimization problems with polynomially bounded witnesses, polynomial-time feasibility and objective machines, and a polynomial-time constant-factor algorithm. The maps work uniformly for rational factors greater than one. Their time bound is polynomial for each fixed request. This is a hardness theorem. Neither the paper's explicit degree estimate nor its P versus NP corollary is an endpoint here.

A [standalone Comparator challenge](Validation/README.md) states the theorem with no HP imports. The [multi-kernel validation record](Validation/RESULTS.md) covers the proof export, independent checks on the statement, rejection controls and the macOS trust boundary.

## Replay

Use Lean 4.36.0 and the committed Lake manifest. In a new checkout, run `lake exe cache get` in HPSquare/Lean to obtain the pinned packages and Mathlib cache. From that directory run

    LEAN_NUM_THREADS=2 lake build
    LEAN_NUM_THREADS=1 lake env lean -M4096 -DautoImplicit=false -DwarningAsError=true Sanity.lean
    LEAN_NUM_THREADS=1 lake env lean -M4096 -DautoImplicit=false -DwarningAsError=true Audit.lean
    LEAN_NUM_THREADS=1 lake env leanchecker --fresh SquareHP
    LEAN_NUM_THREADS=1 lake env lean -M4096 -DautoImplicit=false -DwarningAsError=true -o .lake/build/lib/lean/Scope.olean Scope.lean
    LEAN_NUM_THREADS=1 lake env leanchecker Scope

Lake treats warnings as errors and turns off implicit variables for the library. The audit checks the transitive dependencies of all local declarations and all imported CubicHP declarations including generated and private helpers, allowing only propext, Classical.choice and Quot.sound. It rejects omitted source modules. Keep the library flat in SquareHP. The command with `--fresh` replays the whole imported environment in an initially empty Lean kernel. The last two commands check the downstream statement and replay its declarations against the imports.

For a clean local rebuild with cached dependencies, `lake clean square_hp` removes the build outputs of this package alone. Re-run the commands above. The recorded clean build used an empty separate build directory with the same pinned dependencies.

## What the statement check verifies

[Scope.lean](Scope.lean) imports only the endpoint module. It redefines legal walks as injections into integer pairs with successive Manhattan distances one. It counts contacts as the cardinality of a set of index pairs, using the smaller index first. It proves the ratio condition by comparing against **every** such walk, without assuming an oracle for the optimum. [Scope.explicit](Scope.lean) derives the resulting reduction from square_hp_reduction.

The check exposes the source length polynomial, the feasibility and value machines, and a deterministic constant-factor algorithm. Its conclusion includes machines that compute the accuracy conversion in both directions, generate the one binary instance and recover the solution. It spells out polynomial time for each fixed rational request, on the original encoded instance and on the encoded instance-answer pair respectively. The tape alphabet distinguishes blank from both data bits. The state set has a finite support closed under every transition from the initial state.

Six small kernel checks cover conflicting choices of frame, deleting a candidate or a token, all frames missing, exact contact with the endpoint of a trimmed interval, and an ordered scan for which reversing traversal would delete a different pair. These tests check the definitions on deliberately awkward data. The universal proofs are in the library.

## Model

A word is a list of H and P letters. Its indices start at zero. A fold assigns an integer pair to every index injectively, with successive pairs differing by one of the four axial unit vectors. There are no endpoint, origin or orientation conditions. The score sums nonconsecutive adjacent H pairs, using the lower index first. It is invariant under translation. The binary encoding uses successive steps and preserves scores under translation. Capped, PrivateP and SplitAt are properties of certain **input words** used in the proof. They impose no conditions on the allowed folds. See [the contact proof](CONTACTS.md) and [the two-page and incidence arguments](PAGES.md).

## Complete geometric bounds

[Instance.geometry](SquareHP/Geometry.lean) takes a balanced triple list and proves both directions for the same binary word, including a feasible decoded matching for **every** unrestricted fold. [The proof](EXTERIOR.md#both-geometric-bounds) covers assembly, injectivity and the score. [Instance.approx_loss](SquareHP/DecoderLoss.lean) handles a rational approximation factor. The [threshold argument](SOURCE.md) supplies the actual source and witness conversion. [Binary.binary_transfer](SquareHP/SquareMaps.lean) proves the approximation implication on the full binary maps. [The verifier and machine composition](MACHINES.md) establish both time bounds on matching lists and close the reduction.

    LEAN_NUM_THREADS=1 lake env lean --stdin <<'LEAN'
    import SquareHP
    open SquareHP SquareHP.Rails
    #print Fold
    #print Instance
    #print Instance.Feasible
    #check Instance.completeness
    #check Instance.geometry
    #check Instance.manuscript_bounds
    #check Instance.approx_loss
    #print axioms Instance.geometry
    #print axioms Instance.approx_loss
    #check Bridge.all_tasks
    #print Binary.APXHard
    #print Binary.Correct
    #check Binary.binary_transfer
    #print axioms Binary.binary_transfer
    #check Binary.Machines.verification
    #print Binary.IO.ListPrograms
    #check Binary.IO.list_sufficient
    #check Binary.IO.list_programs
    #check square_hp_reduction
    #print axioms square_hp_apx_hard
    #print axioms square_hp_reduction
    LEAN

## Mobile straightening checkpoint

In [StraightPiece.lean](SquareHP/StraightPiece.lean), SquareHP.Rails.Size.Plan.straight_pieces quantifies over an arbitrary fold of the generated word. It assumes the scale and radius inequalities and the low-loss inequality. It provides one set of exceptional mobile indices bounded by the actual score deficit. Every interval avoiding those indices and having the specified internal movement lengths obeys a common signed direction and the accumulated position bound. [ReadAxis.lean](SquareHP/ReadAxis.lean) reads that direction for an interval of at least two origins. The [timing](TRAVEL.md) and [corner argument](CORNERS.md) explain the proof and its scope.

To inspect the checked interfaces directly, run the following from HPSquare/Lean after the build.

    LEAN_NUM_THREADS=1 lake env lean --stdin <<'LEAN'
    import SquareHP
    open SquareHP.Rails.Size
    #print Plan.Scaled
    #print Plan.internal
    #print Plan.StraightPiece
    #check Plan.straight_pieces
    #check Plan.read_piece
    #print axioms Plan.straight_pieces
    #print axioms Plan.read_piece
    LEAN

## Mobile construction checkpoint

[MobileDrawing.lean](SquareHP/MobileDrawing.lean) gives a composable port-to-port drawing for each assignment. [MobileWord.lean](SquareHP/MobileWord.lean) gives a second statement in terms of five site functions and the H indices of the original word. Inspect the statement together with the time interval, the boundary conditions and the rank existence theorem.

    LEAN_NUM_THREADS=1 lake env lean --stdin <<'LEAN'
    import SquareHP
    open SquareHP.Rails
    #print Size.Program.armClock
    #print Instance.onMobile
    #print Instance.mobileRoom
    #check Instance.mobile_rank
    #check Instance.Assignment.mobile_walks
    #print axioms Instance.Assignment.mobile_walks
    #print Instance.Assignment.Realizes
    #check Instance.drawing_bound
    LEAN

The last two lines display the intermediate drawing criterion. [Assignment.realized](SquareHP/Realization.lean) discharges it by assembling all the rows, joins and tails. See the [geometry](LAYOUT.md#final-descent-and-full-mobile-rectangle) and [literal rank argument](PASSES.md#literal-h-indices-on-the-five-mobile-lanes).

## Reuse

The project configuration, audit code and the starting points for Model, Deficit, Optimum and Parity originated in HPAPX/Lean at 33a9a8d17bdc2c998d6755888e2359e2f346c6e5. The square definitions and bounds were specialized and compiled here. For the APX source, Lake fetches the [companion project](https://github.com/SerafimBatzoglou/ai-math-papers/tree/5140fbdf392b762d4fcb748cb49126cfa2de904e/HPAPX/Lean) at a later pinned revision as a dependency. Its circuit, packing, amplification and machine proofs are part of the verified import graph. No sibling checkout is needed. The [source argument](SOURCE.md) specifies which parts of the proof are shared and how to pass from weighted triangles to one square-lattice word.

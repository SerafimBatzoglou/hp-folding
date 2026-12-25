# Independent specification of cubic HP hardness

[Statement.lean](Statement.lean) is a self-contained problem statement with
Mathlib imports only. It defines the lattice rule by Manhattan distance,
counts HH pairs directly on binary indices and compares to every competing
walk. The complexity definitions quantify over finite-support transitions,
step counts, blank-delimited output tapes and polynomials in bit length.
They import neither the proof library nor the NPComplete package. Both
maximization and minimization are covered, including zero scores.

Read the [statement audit](STATEMENT_AUDIT.md) for the relationship to the
physical model and PTAS reductions. The [solution trace](results/Solution.build.txt)
checks the dependence on the roots at commit `5140fbd`.

## Recorded result

**Accepted on 18 December 2026.** The [Comparator transcript](results/comparator.txt)
ends with `Your solution is okay!` and exit code 0. The judgment took
185.68 seconds on macOS arm64, excluding builds and controls. Lean
paranoid, Con-leche, Con-ron and Lean default all accepted the same
solution. Both Con checkers reported 27,143 declarations in verified
mode. The [receipt](results/receipt.json) pins the Lean 4.36.0 release,
executables, source files, exports and verdicts.

| Export | Bytes | Theorem records | SHA-256 |
| --- | ---: | ---: | --- |
| Challenge | 15,371,399 | 2,081 | `538075b22c53ebbaaf963a1a74802aa0590cb1465bc5676088c7d8b1a3b55188` |
| Solution | 220,060,704 | 19,100 | `2c6c659c8fa81d1554b73785953dda49172c741dbfc48510c9c7bf5a62c20eca` |

These counts include transitive dependencies such as Mathlib. An
independent scan of the solution export found all three original
theorems, exactly the three permitted axioms and no `sorryAx`. The
challenge contains the expected question stubs and no names from
CubicHP or NPComplete. All four rejection tests passed.

## Two questions for Comparator

[Challenge.lean](Challenge.lean) has exactly two intentionally unanswered
theorems, as required for a statement-only challenge. It is excluded from
the solution build. The two theorem names in [comparator.json](comparator.json)
have no definition holes. The permitted solution axioms are propext,
Classical.choice and Quot.sound.

* **HPReview.target** requires nonempty free walks on every binary word,
  exact description length, polynomial recognition of exactly the set of
  walk descriptions, and polynomial scoring with the physical score on
  every walk.
* **HPReview.reduction** requires a reduction from every constant-factor
  binary source in the independent model. It quantifies one ratio order
  isomorphism, one word function and one answer function before the
  request or input. Both ratio directions and both maps have uniform
  machines. For each fixed request, the latter two have polynomial time
  bounds. For every physical fold, the answer is feasible. A fold meeting
  the transferred factor against all competitors implies the requested
  factor against all feasible source answers.

## How the solution proves them

[Geometry](Geometry.lean) proves the equivalence of the distance test
and the six signed steps, reindexes positions, counts contacts by a
bijection, and checks the direction encoding on all six vectors.
[Encoding](Encoding.lean) proves that parsing an accepted string and
re-encoding the resulting walk gives the original string. This rules
out extra solution strings that happen to have the right score.
[Machines](Machines.lean) converts arbitrary source machines to the
certificate's interfaces and takes verified output machines back to
the independent step-count model. [Solution](Solution.lean) applies
the original [certificate and physical theorem](../CubicHP/APXHardness.lean).
Its final inequality specializes the hypothesis on all competing
walks to an optimal walk. No optimizer is given to the reduction.

[Check.lean](Check.lean) verifies the dependency on the original roots
and the transitive solution axioms. The independence here concerns the
specification and the kernel implementations. The specification was
written with access to the proof. Independent human review is pending.

## Reproduce from the proof sources

Use the pinned Lean 4.36.0 release, the committed Lake manifest, Python
3.10 or later, and the dependency setup in [the main README](../README.md).
Use a clean checkout of the validation commit on the dedicated branch.
From HPAPX/Lean run

    set -eu
    export LEAN_NUM_THREADS=2
    lake build
    work=$(mktemp -d "$PWD/.lake/hp-comparator.XXXXXXXX")
    python3 -B Review/verify.py "$work/run"
    python3 -B Review/audit_exports.py "$work/run"

The driver requires a new output directory and writes a receipt only
after all judgments and controls pass. To follow the final run, read
the file named comparator.log in the run directory. A temporary
directory for the child processes is removed on exit. The output
directory retains the exports, module builds, logs and receipt.

[verify.py](verify.py) compiles the challenge and solution in different
directories, compiling the specification twice. The challenge path
excludes both the CubicHP and NPComplete build roots. The solution
directory never receives Challenge.lean. Only the two question stubs
can issue proof-hole warnings. The compiler treats warnings as errors
for every other module. Both exports use the exact quotient, theorem,
axiom and primitive roots in
[Lake 4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean).
Comparator receives those exports, compares the theorem types and the
[constants they depend on](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Check/Compare.lean),
and checks solution axioms. Each checker receives the same solution
file. The script hashes the exports, input files and binaries before
and after the judgments.

[audit_exports.py](audit_exports.py) compares the run with the
[recorded receipt](results/receipt.json) and independently reads the
NDJSON name, axiom and theorem tables. It requires the three original
public theorems in the solution and the absence of both project
namespaces from the challenge. Its exact hash comparison detects a
changed build even if a fresh proof also passes Comparator. A mismatch
requires review of the changed inputs or export. The source digest
covers the sorted list of files directly under CubicHP, with each line
formed by the file SHA-256, two spaces, its relative path from the Lean
directory and a newline.

## What the controls test

| Input | Required result |
| --- | --- |
| Two elementary, well-typed proofs | Each kernel accepts |
| Same statements, with the proof of True replaced by the proposition True itself | Each kernel rejects |
| Change the contacts predicate to include backbone neighbors | Comparator identifies HPReview.contacts |
| Replace polynomial time by unrestricted halting | Comparator identifies HPReview.poly |
| Submit the unanswered challenge as the solution | Comparator rejects sorryAx |

The first two tests use a separate tiny export. The two changed
definitions keep the original outer theorem types and names. Those
tests would pass an inadequate check that read only the names of the
top-level propositions. The bad definitions exist only in temporary
test copies. The unanswered challenge cannot serve as the solution.

The [valid control](results/probe_acceptance.txt) and
[ill-typed control](results/BadProof.txt) record the individual verdicts.
The other transcripts identify the [contact mismatch](results/Consecutive.txt),
[time-bound mismatch](results/Unbounded.txt) and [illegal axiom](results/Unproved.txt).

## Trust boundary

The driver uses the release binaries from the pinned toolchain.
[Lean's release build](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt)
pins [Con-leche](https://github.com/leanprover/con-leche/tree/b46cb0e6138d975e657857526839a3c7d8a1df20)
and [Con-ron](https://github.com/leanprover/con-ron/tree/cb54c9a4e5f604a678b0230f96b8358b9fd73c82).
Both run with **--verified**. Lean default and Lean paranoid are
related builds. Con-ron is a Rust port of Con-leche. Four checker
executions therefore give two checker families. Common dependencies
include the formal specification, the export format, the host and
the installed toolchain.

On macOS the Linux namespace sandbox is unavailable. The driver
applies [build.sb](build.sb) to compilation of the Review modules
and export. [judge.sb](judge.sb) applies to Comparator and its child
processes. It denies networking and file writes outside a fresh
temporary directory. Under /Users it restricts file contents to the
toolchain, the two exports, the configuration and that directory.
File metadata remains visible. Lake prints its sandbox warning because
the macOS driver must disable Lake's own Linux-only sandbox. This
OS profile has different guarantees from Bubblewrap. On Linux the
driver leaves Lake's Bubblewrap checks enabled. The recorded run used
macOS. The initial project build, Lake environment resolution, source
selection and the validation scripts are trusted. Run this procedure
only on reviewed sources.

Comparator cannot decide whether the formal statement captures the
intended mathematics. In particular, inspect the promise on source
validity, the nonnegative integer objective, the fixed-request
polynomial quantifiers, the exact output tape convention, and the
use of all competing walks. The [manuscript's convention](../../TRANSFER.md)
uses rational factors greater than one. The separate
[direct NP-hard gap](../../GAP.md) is outside these questions.

## Excluded runs

The initial five-checker attempt exited 1. All but Nanoda accepted.
The bundled Nanoda hit a worker stack overflow under Comparator.
A serial run with a larger main stack also overflowed. A separate
diagnostic build from [the pinned Nanoda source](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27)
only changed the worker stack reservation from 16 MiB to 1 GiB.
That test was terminated at about 14 GiB resident memory before any
acceptance. The associated five-checker retry was stopped before
repeating the expensive run. The recorded four-checker configuration
uses only unmodified binaries. Neither Nanoda nor Lean4Lean is counted.
This is a selected-kernel run, and the full Lake **--paranoid** suite
has no successful verdict here.

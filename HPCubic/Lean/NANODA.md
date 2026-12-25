# Independent Nanoda verification of the cubic 199/500 theorem

**Passed on 21 December 2026 UTC.** Nanoda independently checked
the [Lean proof](RESULT.md) of the [optimum theorem](CubicHP/Verified.lean),
including its competing-fold version and polynomial-time guarantee.

The [acceptance record](NANODA_RESULT.json) shows 31,651 declarations
checked from scratch and exit code 0. The two-worker scheduler at
`586d5bd8` used the unmodified Nanoda 0.4.33 library. The run took
10 minutes 19 seconds and saved 140 checkpoints without a restart.
The bytes delivered to the checker had the same SHA-256 as both
exports. The final audit confirmed the statements and coverage.

## Input and coverage

The original run uses proof sources from `1efb647e` and the Lean
4.36.0 exporter. Two exports of the single optimum root matched
byte for byte. The file is 604,209,536 bytes and has SHA-256
`7d9a8791df74e9030dcadb2567f4ed64e459b79d5bd58edcf088b8c37e613cb6`.

[Expected.lean](nanoda/Expected.lean) independently traverses the Lean
environment from `CubicHP.Ratio.cubic_199_500_optimum`.
[The export audit](nanoda/audit.py) checks that all 31,077 kernel
dependency names occur and that the 574 additional names are
recursors in exported inductive declarations. Nanoda checks all
31,651 entries. The stream contains all 646 numerical trials, 406
extra paths and 971 graph batches. The audit also reconstructs the
two formulas and the machine predicate from expression records,
checking the constants 199 and 500, their order, the quantification
over all words and the single polynomial-time machine requirement.

The [configuration](nanoda/nanoda.json) permits exactly `propext`,
`Classical.choice` and `Quot.sound`. Unexpected axioms cause a hard
error. The four quotient primitives are checked separately. The
standard Nat and String kernel extensions are enabled.

## Reproduction from a clean checkout

Run from `HPCubic/Lean`. The original replay used Python 3.13,
Rust and Cargo 1.94.0 and the unmodified Nanoda 0.4.33 library at
`7aa17cf6d5aca6a298db935f5a317076db2d1e25`. The build script
checks out the pinned commit and uses its locked dependencies.

~~~sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
sh nanoda/nanoda_build.sh
python3 -B nanoda/nanoda_test.py
python3 -B nanoda/nanoda_export.py
lake env lean -j2 nanoda/Expected.lean
python3 -B nanoda/nanoda_run.py --workers 2
python3 -B nanoda/audit.py
~~~

For comparison, the stock Nanoda executable can also check the
same export from scratch in one invocation. This optional command
does not use checkpoints.

~~~sh
.lake/nanoda/lib/release/nanoda_bin nanoda/nanoda.json < .lake/nanoda/cubic.ndjson
~~~

## What is checked

The [scheduler](nanoda/nanoda_check.rs) parses the complete export
with Nanoda, checks that no axiom was skipped, checks the size and
order of the work list against the name identifiers in the export,
then calls the library's `check_declar` on the original declaration
for each outstanding slot. The stock checker uses the same function.
No declaration is replaced by a hypothesis or given different
unfolding hints. A slot receives a success record only after
`check_declar` returns normally.

The [supervisor](nanoda/nanoda_run.py) hashes the input bytes sent to
the checker and compares them with the export manifest. It requires
all slots, no repeated success, the completion message, successful
exit and unchanged input and checker hashes. The [controls](nanoda/nanoda_test.py)
exercise both the stock executable and the resumable checker on
tiny exports. They reject a proof replaced by its type and a forbidden
axiom. They also test a forced stop and restart, a changed export,
a reordered plan, a damaged checkpoint and the macOS memory guard.
The scheduler and controls adapt the HP3D replay tools to this theorem.
The checking library is built separately from the scheduler.

## Progress and restart

~~~sh
python3 -B nanoda/status.py
python3 -B nanoda/audit.py --progress
~~~

The first command reports durable counts and last starts. The second
rechecks the proof identity, coverage, formulas and controls. Neither
gives a final verdict. The checker log is `.lake/nanoda/checker.log`.
The original detached supervisor also writes `.lake/nanoda/run.log`.
Declaration counts are not an estimate of remaining time.

Keep `.lake/nanoda` intact across interruptions. On restart use
`python3 -B nanoda/nanoda_run.py --workers 2` followed by
`python3 -B nanoda/audit.py`. A lock excludes duplicate runs. The
supervisor alternates two checksummed progress files, saving every
256 successes or about 20 seconds when work has finished. It checks
the identity of the proof, configuration, binary and controller
before reusing a bitmap. Unfinished slots are checked again.
Rebuilding or editing those inputs can invalidate the checkpoint.
The macOS supervisor samples the checker footprint during declaration
checking and stops it if it exceeds 12 GiB. Reduce to one worker
if memory use is high. No input or checkpoint file is needed in Git
to rerun the proof from the beginning.

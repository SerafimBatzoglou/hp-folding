# Nanoda verification of the FCC three-quarter theorem

**Accepted on 2026-12-23 at 22:07:30 UTC.** Nanoda 0.4.33 checked
all four [public theorems](HP3D/ThreeQuarters.lean) and their complete
exported dependencies from d47acfb6. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`. This supplements
the [Lean verification](VERIFIED.md).

The [acceptance receipt](NANODA_ACCEPTED.json) records exit code 0,
zero previously checked entries and 555,567 entries checked in this
run, including all 113,974 strip links. Two workers took 71 hours,
26 minutes and 17 seconds of wall time, including sleep. All 7,749
checkpoint generations increased the saved count. The checker log
shows exactly one start for each slot. The supervisor counted each
success only after Nanoda returned from checking the declaration.

This replay used the unmodified library with a custom dispatcher.
For [twelve checks](#recovery-from-stack-overflow) it temporarily
changed the order of unfolding transparent definitions. It restored
the original priorities and checked the definitions for equality.
The proof terms, declared types, axiom list and checking rules
were unchanged. All strip links and public roots used their original
priorities.

## Checking the published result

The [full input record](NANODA_INPUT.json) identifies the export
from d47acfb6. It contains 555,567 declaration entries and all
113,974 strip links in 14,770,610,753 bytes. These counts are for
the four exported roots, including constructors and recursors.
The Lean audit also gives a distinct count from a single root.
This input record identifies the work to check and contains no
acceptance verdict.

The [final checkpoint](NANODA_PROGRESS.json) records a durable
bitmap and the SHA-256 of the ordered strip slots. To reproduce
the latter, take the third return value of `inventory(PROOF)`
in [the supervisor](tools/nanoda_run.py) and concatenate the
zero-based positions as unsigned four-byte big-endian integers.
The sum of the bitmap entries at those positions gives the
saved link count. The checkpoint retains the label `progress only`.
The separate acceptance receipt records the verdict.

An [independent recount](tools/nanoda_milestone.py) builds the
113,974 expected theorem names explicitly, finds their positions
in the full export and sums the saved bits for each family. It
also checks the declaration order, three axiom names and each
public root's type and proof references. From HP3D, run the first
command below to test the published records alone. The second
also reads the original export and compares the receipt against
the reconstructed coverage.

```sh
python3.13 -B Lean/tools/nanoda_receipt_test.py -v
python3.13 -B Lean/tools/nanoda_milestone.py --receipt Lean/NANODA_ACCEPTED.json --export .scratch/nanoda/hp3d.ndjson
```

Both checks passed. The [receipt tests](tools/nanoda_receipt_test.py)
also rejected 21 comparisons with altered data, missing coverage
or the six-link pilot. The local audit in [step 6](#checkpoint-protocol)
separately checked the executable, run plan, receipt, original proof
hash and full declaration inventory. The supervisor's final log entry
agreed with the receipt. To check proof terms again, perform a new
[replay from source](#reproduction-from-source).

The `--publish` option in the recount script was used on the original
machine to update the checkpoint after auditing progress and checking
that all previous successes were preserved.

## Recovery on the same machine

Run from HP3D. To inspect the local job, use

```sh
python3.13 -B Lean/tools/nanoda.py status
tail -n 10 .scratch/nanoda/run.log
python3.13 -B Lean/tools/nanoda_audit.py --progress
```

If the machine restarted or the process exited before acceptance,
keep the entire `.scratch/nanoda` directory and run

```sh
python3.13 -B Lean/tools/nanoda.py start --workers 2
```

This launches a separate local session, with no dependence on an
open terminal. It makes no login or power-management changes.
A reboot requires starting the job again. A lock excludes duplicate
runs. On restart the checker reads the full file and reconstructs
its environment. Completed declaration checks with matching
checkpoints are reused. Reducing the worker count to one is safe.
The progress audit applies once all twelve recovery checks are durable.
It compares the executable, proof metadata, plan order and bitmap
with the published input record for this run. See the last
`begin` lines per worker in `checker.log` for in-flight work.
Their slot numbers start at zero. A `begin` line is never a receipt.
Do not rebuild the executable, change the proof sources, edit
the checker or regenerate the export when resuming.

On macOS, while waiting for checks, the supervisor samples
`ri_phys_footprint` about every two seconds. This accounts for
compressed pages that resident size alone misses. Above 27 GiB
it stops its own checker and saves received successes. If this
guard fires, examine the last slots and retry with one worker.
If a single slot still exhausts memory, investigate its reduction
order before retrying. The threshold applies to the checker,
not the whole computer. It is sampled, so brief peaks can be higher.

During the initial export there is no Nanoda work yet. If that
phase stops before `export.json` is written, rerun the export
command below, then start the checker. The exporter writes to a
partial file. Its own export pass starts over if interrupted.

## Reproduction from source

Start with a clean source checkout and run the
[Lean build and audit](README.md#reproduction). From HP3D,
with Git, Cargo, Rust and Python available, run the commands below.
This replay used rustc and Cargo 1.94.0. On a machine with an older
default, run `export RUSTUP_HOME="$PWD/.scratch/nanoda/rustup"`,
`export RUSTUP_TOOLCHAIN=1.94.0` and
`rustup toolchain install 1.94.0 --profile minimal --no-self-update`
to keep the build toolchain local to this checkout.

```sh
sh Lean/tools/nanoda_build.sh
python3.13 -B Lean/tools/nanoda_test.py
python3.13 -B Lean/tools/nanoda_pilot.py
python3.13 -B Lean/tools/nanoda_export.py
python3.13 -B Lean/tools/nanoda.py start --workers 2
```

The pilot is optional. It uses a separate temporary directory
and terminates its own test process group. For a foreground replay
the last command can be replaced by
`python3.13 -B -u Lean/tools/nanoda_run.py --workers 2`.

The 14.77 GB export stays in the local scratch directory. A fresh
checkout records its own Git revision and binary digests. Keep
the new run's `export.json`, `inventory.json`, `controls.json`, both
checkpoints and `accepted.json` together in that directory. Compare
the new export to the published receipt using the recount above.
The local audit in step 6 is specific to the recorded run. Its
identity check will reject a different checkout revision or binary.

The [build script](tools/nanoda_build.sh) links a small
[dispatcher](tools/nanoda_check.rs) to the unmodified
[Nanoda 0.4.33 library](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).
The parser and type-checking rules come from Nanoda. The dispatcher
uses the same per-declaration call as the upstream
[serial and parallel loops](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/tc.rs#L80-L188).
It manages scheduling, a 1 GiB stack reservation per worker,
temporary unfolding priorities and receipts for successful checks.
This is a library replay with a custom dispatcher. The stock command
line is also tested on the small controls.

On 2026-12-23 we independently rebuilt the checker on the same Mac.
We unpacked `git archive` of the pinned Nanoda revision in a fresh
directory and used Cargo 1.94.0 with `--locked --offline --release`
and an empty target directory. We then linked the same dispatcher
against this fresh library with the build script's rustc flags.
The Mach-O file embeds a path to a linker input. Using a different
output directory changed the file digest. Repeating the link with
the build script's exact temporary output path produced a byte-for-byte
match to the running executable, with the SHA-256 recorded in
[`identity.binary_sha256`](NANODA_INPUT.json). The running executable
was left in place. Rerunning the small controls in a separate directory
with the rebuilt dispatcher and original stock CLI reproduced
[the control record](NANODA_CONTROLS.json) byte for byte.

## Recovery from stack overflow

The original Nanoda 0.4.17 run stopped after checkpoint 48, with
44,319 durable successes and no strip links. The old executable,
logs, input record and both snapshots remain together under
`.scratch/nanoda/attempt-256MiB`. See commit cb4cb08e for the
corresponding code and input record. A different binary changes
the checkpoint key. The second run starts at zero on the same
14,770,610,753 bytes. No old results transfer.

In the two outstanding checks, tracing showed premature reduction
of real addition down to the sum defining
[`History.freq`](HP3D/History.lean). Enumerating the ambient
`Frame × Bool` means considering 2 × 15⁷ = 341,718,750 cases
before filtering for legal edges. A separate 4 GiB stack probe
reached about 27 GB of resident memory and was stopped. Diagnostic
runs contribute no checks to the replay.

For each affected theorem, the dispatcher first matches the exact
theorem and definition names in the fully parsed export. It moves
one regular definition's unfolding height from 3 to 22, just above
the height 21 of real addition, and calls Nanoda's own
`check_declar` on the original theorem. No worker is checking any
other declaration during this call.

| Slot | Theorem under `HP3D.Profile` | Definition prioritized | Definition slot |
| ---: | --- | --- | ---: |
| 44315 | `Limit.D_eq` | `Stats.D` | 11299 |
| 44320 | `Runs.Strip.Detour.Library.Affine.represents` | `Stats.c` | 11155 |

Both before and after, these are transparent definitions. The
[height comparison](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/env.rs#L6-L33)
selects which side of a definitional equality to unfold first
in [lazy delta reduction](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/tc.rs#L1325-L1368).
No expression, type, body, declaration kind or axiom changes.
After each call the dispatcher restores the old hint and asserts
equality with a saved copy of the entire definition. The raw export
stays byte-identical.

## Polynomial identities and the memory limit

The second replay (commit 5a7899bd) passed those two checks, then
reached 54,019 durable entries. It stopped under memory pressure
with slots 54010 and 54020 running. The physical footprint had
grown to 48.3 GiB with only about 12 GiB resident. The job and
its two verified snapshots are archived under
`.scratch/nanoda/attempt-54019`. That binary's checkpoint key
differs from the current one. The third replay uses the same
export from the beginning.

The two expressions had the same problem at a different comparison.
In a product the checker could expand real multiplication and
force evaluation of `Mask.counts` before simplifying `List.prod`.
The dispatcher now runs a second small batch covering ten such
list-polynomial proofs under `HP3D.Profile.Local.Mask`.

| Slots | Theorems |
| --- | --- |
| 54010, 54020, 54028, 54031, 54043 | `Poly.initial_eq`, `Poly.repairs_eq`, `Poly.forced_eq`, `Poly.caps_eq`, `Poly.last_eq` |
| 54082, 54088 | `Pair.priced`, `Even.priced` |
| 54113, 54129, 54157 | `Relay.transfer_eq`, `Relay.bypass_eq`, `Lateral.priced` |

For this batch alone, the two private definitions of real addition
and multiplication (9978 and 10579) get regular height 0 in place
of 21. This puts the operations below the list reductions of heights
2 and 1. Both remain fully transparent. All ten calls check the
original declarations. The dispatcher matches all names, restores
both original heights and compares the complete saved definitions.
Every other call, including checks of all four definitions whose
priorities were used, runs with original heights. None of the
priority changes applies to a strip link or a public root.

The [recovery snapshot](NANODA_RECOVERY.json) records opening log
lines and a compressed checkpoint bitmap. Decode `progress_only.flags`
with `zlib.decompress(bytes.fromhex(...))` to inspect the successful
slots. Only a full, audited receipt establishes acceptance.

## Checkpoint protocol

1. [Export](tools/nanoda_export.py) the four roots with Lean 4.36.0
   and record the source trees, exporter, byte count and SHA-256.
   The [supervisor](tools/nanoda_run.py) independently checks names,
   duplicate declarations, safety, quotient primitives, axiom list,
   public roots, statement heads and every numbered strip link.
2. On every attempt, pipe the entire original file through Nanoda's
   parser. Rehash what is actually delivered. Match every declaration
   name index in Nanoda's ordered map against the independent inventory.
   There is no replacement of earlier declarations with axioms.
   The [configuration](tools/nanoda.json) treats unexpected axioms as
   hard errors. The worker argument controls the dispatcher's own
   threads. The stock command is configured for one thread.
3. For every unsaved slot, invoke `export.check_declar(d)`. Only
   its successful return produces an acknowledgement. Workers may
   finish out of order, so save individual bits, never a high-water
   mark. Every 4,096 successes or about 30 seconds, flush any new
   results to the next of two alternating files. Each write uses a
   temporary file, file synchronization, atomic replacement and
   directory synchronization. On macOS it also uses `F_FULLFSYNC`.
4. Each snapshot has a checksum and is bound to the export, declaration
   order, executable, checker sources and configuration. Read the most
   recent matching generation. An incomplete temporary write is ignored.
   A mismatched or corrupt published snapshot stops replay for inspection.
   A crash can lose in-flight checks and acknowledgements since the
   latest durable save. A single long check starts from its beginning.
   These local checks protect against interruption and accidental
   changes. They assume trusted local storage and do not protect
   against loss of the disk or deliberate fabrication of receipts.
5. Require every slot exactly once across the saved and new sets,
   a matching completion count, clean checker exit, unchanged inputs
   and the same proof hash after checking. Only then write
   `.scratch/nanoda/accepted.json`. A progress snapshot, a passing
   pilot or a completed export alone cannot establish acceptance.
6. Run `python3.13 -B Lean/tools/nanoda_audit.py` after the job exits.
   The [audit](tools/nanoda_audit.py) verifies the final receipt
   against the recorded inputs and prior plan, reads the full
   export again, checks the exact digest, reconstructs the strip
   positions and tests their saved bits. This audit binds to the
   recorded machine's executable. A rebuild on another machine
   can legitimately have a different executable digest and must
   use its own input record and fresh checkpoints.

## Controls

[Small tests](tools/nanoda_test.py) check a true equality, replace
the proof by its type, introduce an extra axiom, reorder the plan,
change the export and damage a checkpoint. They also kill the
private test group after three durable checks and a fourth
acknowledgement, then require the remaining eleven of fourteen
declarations to be checked on restart. The [real-fragment pilot](tools/nanoda_pilot.py)
uses offer 7, range zero. It kills its checker and supervisor after
the second durable checkpoint, then verifies full coverage on restart.

On 2026-12-20 the [recovery trial](NANODA_PILOT.json) reused
6,449 completed declarations and verified 2,702 after restarting.
The checker exited successfully with 9,151 declarations and all
six sample links covered. The [small controls](NANODA_CONTROLS.json)
also passed. These receipts describe the trials only.

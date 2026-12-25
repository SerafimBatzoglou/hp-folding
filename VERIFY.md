# Verifying the four-lattice results

The [paper](paper/output/pdf/hp-folding.pdf) defines the problem in Chapter 1. Appendix E describes the model, theorem names, axiom audits, statement comparisons and what each kernel checked. The [release](https://github.com/SerafimBatzoglou/hp-folding/releases/tag/v1.0.0) includes a PDF, an editable source distribution, a typesetting-only archive, the five historical supplements in one ZIP and two sets of compressed Lean modules.

## Provenance

[5b8652a8](https://github.com/SerafimBatzoglou/hp-folding/tree/5b8652a87a3c8d34a1846fe30bf9052513555cb3) is the public proof snapshot. Check out the **v1.0.0** tag to include the unified paper, figures, documentation and updated checking commands. The original project revisions in the table identify the sources used for the recorded checks. They belong to a separate history. The public distribution preserves the Lean files and the archived evidence.

| Result | Source ID | Original record |
|---|---|---|
| Square algorithm | 6b3fc7cc | [Lean](SquareFold/Lean/VERIFICATION.md) · [Nanoda at 3f09dc46](SquareFold/Lean/NANODA_RESULT.json) |
| Triangular algorithm | 6376bc05 | [Lean](HP2DTri/Lean/VERIFICATION.txt) · [Nanoda](HP2DTri/Lean/NANODA_ACCEPTED.json) |
| Simple cubic algorithm | 4bde970b | [Lean](HPCubic/Lean/RESULT.md) · [Nanoda](HPCubic/Lean/NANODA_RESULT.json) |
| FCC algorithm | d47acfb6 | [Lean](HP3D/Lean/VERIFIED.md) · [Nanoda at 3b97c595](HP3D/Lean/NANODA_ACCEPTED.json) |
| Square hardness | 8163da4e | [Statement comparison](HPSquare/Lean/Validation/RESULTS.md) |
| Triangular hardness | 1ea731e8 | [Statement comparison](HPTriAPX/Lean/COMPARISON-RESULTS.txt) |
| Simple cubic hardness | e4ea5a32 | [Statement comparison](HPAPX/Lean/Review/results/receipt.json) |
| FCC hardness | f91fc0aa | [Statement comparison](HPFCCAPX/Lean/Comparator/evidence/README.md) |

The two later records for square and FCC add the Nanoda evidence. Their Lean sources are identical to the corresponding proof revisions. The [FCC dispatcher notes](HP3D/Lean/NANODA.md) describe the twelve changes of unfolding order. The checker library was unmodified.

## Short checks

Use Python 3.13 with assertions enabled. From the repository root run the [five short checks](README.md#where-to-start). The root `checks.py` tests the nested-pair algorithm and parts of the reductions. The paper version tests the new common lemmas, seven-site examples and figure data. The FCC checker compares the combined text with the proof data. For the simple cubic approximation, use `make -C HPCubic/Paper check`. The [supplement guide](paper/SUPPLEMENT.md) describes the separate square and triangular checks.

The top-level SHA256SUMS belongs to the original hardness supplement. Run `python3 -B records.py --check` **before** building Lean to validate that supplement and recount the work in Appendix E. The [historical replay guide](REPLAY.md) retains the original paper numbering. Its Corollary 7 is Corollary 8.1 of the unified paper. To check the numerical proof with Lean 4.36.0 and test the four stronger claims, run

~~~sh
python3 -B gap_replay.py
~~~

The changed claims fail and the script checks explicit counterexamples to the altered arithmetic implications. Those counterexamples need not represent physical folds. The proofs of the geometric estimates appear in Chapter 8 and Appendices A–D.

## Restoring the large sources

The Git checkout includes the statements, library entry points, all individual files linked from the paper and the original verification records. From the repository root use one of the following commands with Python 3.10 or newer, curl, cat and zstd.

~~~sh
python3 restore.py square
python3 restore.py fcc
~~~

| Proof | Download | Restored Lean files | Unpacked size |
|---|---:|---:|---:|
| Square | 4.84 GB in 19 parts | 1,367 | 10.55 GB |
| FCC | 2.93 GB in 11 parts | 22,257 | 7.70 GB |

Allow additional space for Lake dependencies, build products and any kernel exports. The script checks every part, then streams the archive and checks every source against the [manifests](manifests). It will stop if an existing file differs. Repeating a command reuses complete parts and already restored files. If you already have the release parts, pass `--offline --cache /path/to/parts`. A fresh clone is sufficient for the other six proof projects. The triangular algorithm generates its own tables.

## Building with the public dependencies

Use elan and the checked-in Lean 4.36.0 toolchains. Run one project at a time. The external Mathlib and lean-np-complete dependencies require network access or a populated local cache. Full builds can be large.

Three original Lake manifests include a historical Git URL for the cubic library. **Use the local override on every Lake invocation** in SquareFold/Lean, HPSquare/Lean and HPTriAPX/Lean. The matching files are supplied here. This preserves the original manifests and avoids any need for the previous private checkout.

~~~sh
# Run inside one of the three directories listed above.
export LEAN_NUM_THREADS=2
lake --packages=local-cubic.json exe cache get
lake --packages=local-cubic.json build
~~~

SquareFold uses HPSquare. Both use the included HPAPX/Lean library. HPTriAPX uses the distinct [companion](companions/triangular/Lean) with the proof patch already applied. Do not rerun the historical patch script on this copy.

* [Square algorithm](SquareFold/Lean/README.md) needs `restore.py square` and the local override above. See [the audit](SquareFold/Lean/VERIFICATION.md) for extra targets.
* [Triangular algorithm](HP2DTri/Lean/README.md) uses `lake exe cache get` and `./verify.sh` in HP2DTri/Lean, with Python and a C++20 compiler. The script generates 519 modules.
* [Simple cubic algorithm](HPCubic/Lean/README.md) has a [short verification guide](HPCubic/Lean/RESULT.md). The separate [paper checks](HPCubic/Paper/README.md) describe `make formal`.
* [FCC algorithm](HP3D/Lean/README.md) needs `restore.py fcc`. Section 6.11 gives the build and the independent Python commands. Use [the data checker](HP3D/manuscript/check.py) for the unified text.
* [Four hardness reductions](REPLAY.md) have a local rebuild procedure with the two planar overrides. In HPAPX/Lean and HPFCCAPX/Lean use ordinary `lake`.

Checking the saved receipts, rebuilding the Lean proofs and running independent kernels are separate operations. The original comparison drivers can depend on the operating system, sandbox, binaries and exact Git metadata. Historical instructions may refer to the original project history or development notes outside this publication. The public files support source inspection and local dependency resolution. They do not include prebuilt libraries, the multi-gigabyte kernel exports or an environment reproducing every historical driver.

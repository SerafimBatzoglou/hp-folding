# Electronic supplement for Approximability of HP Folding on Four Lattices

Serafim Batzoglou

The five ZIP containers preserve the structure expected by the original checking programs. Extract each in its own directory. The source package of the unified paper is separate. Use the SHA256SUMS file to identify the distributed bytes. With a Unix command line, run `shasum -a 256 -c SHA256SUMS` from this directory.

| Chapter | Container | Where to start |
|---|---|---|
| 3 | square.zip | SquareFold/proof/README.md explains the interval, order and inventory certificates. The included manuscript describes the direct construction. Its archive predates the formal proof. See the later statements and receipts under records/square. |
| 4 | triangular.zip | HP2DTri/Paper/README.md and HP2DTri/Lean/README.md explain the finite checks and regeneration of proof modules. |
| 5 | cubic.zip | HPCubic/Paper/README.md describes the mixed trials, circular graph and drawing data. Run make check from HPCubic/Paper. |
| 6 | fcc.zip | README.md, example.py, windows.csv, the polynomial and the directions. The full Lean proof is in the pinned Git tree below. |
| 7–8 and Appendices A–E | hardness.zip | REPLAY.md covers all four reductions and the conditional arithmetic in GapBounds.lean. Use its instructions from the root of the extracted archive. |

The containers retain the section numbers of the constituent papers. The proof sections of the square and triangular papers keep their numbers within each chapter. Cubic Appendices A–C are §§5.8–10. FCC Appendices A–C are §§6.12–14. In the hardness archive, §10 and Corollary 7 correspond to Chapter 8 and Corollary 8.1. Appendices A–D keep their letters. See the unified Appendix E for attribution and scope.

## Public proof sources

The [public repository](https://github.com/SerafimBatzoglou/hp-folding) contains the [source snapshot](https://github.com/SerafimBatzoglou/hp-folding/tree/5b8652a87a3c8d34a1846fe30bf9052513555cb3) and [release files](https://github.com/SerafimBatzoglou/hp-folding/releases/tag/v1.0.0). The short identifiers in the paper are the original project revisions used by the auditors. The public repository preserves the proof files separately from the original history. Some historical manuscripts and manifests inside the five archives still refer to that history. Use the public links below and the local Lake overrides to work without access to the original repository.

~~~sh
git clone --branch v1.0.0 https://github.com/SerafimBatzoglou/hp-folding.git
cd hp-folding
python3 -B records.py --check
~~~

* [Square](https://github.com/SerafimBatzoglou/hp-folding/tree/v1.0.0/SquareFold/Lean) contains the formal row algorithm, proof 6b3fc7cc and receipt 3f09dc46. Run `python3 restore.py square` from the repository root. Inside SquareFold/Lean use `lake --packages=local-cubic.json` in place of `lake` for each command.
* [Triangular](https://github.com/SerafimBatzoglou/hp-folding/tree/v1.0.0/HP2DTri) contains the formal proof 6376bc05 and the mobile solver. Its verification script regenerates the 519 generated proof modules locally.
* [Simple cubic](https://github.com/SerafimBatzoglou/hp-folding/tree/v1.0.0/HPCubic) contains the formal proof 4bde970b and the separate paper assembly.
* [FCC](https://github.com/SerafimBatzoglou/hp-folding/tree/v1.0.0/HP3D/Lean) contains the formal proof d47acfb6 and the [final receipt](https://github.com/SerafimBatzoglou/hp-folding/blob/v1.0.0/HP3D/Lean/NANODA_ACCEPTED.json) at 3b97c595. Run `python3 restore.py fcc` at the root for the large proof modules.
* The [hardness replay guide](https://github.com/SerafimBatzoglou/hp-folding/blob/v1.0.0/REPLAY.md) also appears in hardness.zip. Use its local dependency instructions. Both planar reductions require `lake --packages=local-cubic.json`, each with its own included version of the cubic library. The recorded Comparator runs used the original revisions and environments.

Restoration requires Python 3.10 or newer, curl, cat and zstd. The two sets of additional sources total 18.25 GB before compression, about 7.77 GB to download. The restoration script checks the SHA-256 of every part and each extracted Lean file. To inspect the statements and receipts, no restoration is necessary. Large kernel exports and external dependencies are separate from this source distribution.

## Checking the FCC receipt

Nanoda accepted all four formulations of the 3/4 approximation on 23 December 2026. The export contains 555,567 declarations, including 113,974 strip links. Under records/fcc, NANODA_ACCEPTED.json records the verdict, NANODA_INPUT.json identifies the export and NANODA_PROGRESS.json records the final checkpoint. The checkpoint retains its original label of “progress only”. Details of the dispatcher and the twelve checks with adjusted unfolding order are in NANODA.md.

From the root of the extracted supplement, use Python 3.13 on macOS or Linux to test the receipt against the packaged records and negative controls.

    python3.13 -B records/fcc/tools/nanoda_receipt_test.py -v

The tests require neither Lean nor the original export. If you have the original 14,770,610,753-byte export, the following command also checks its digest and reconstructs coverage from the declaration order, theorem names and saved checkpoint.

    python3.13 -B records/fcc/tools/nanoda_milestone.py --receipt records/fcc/NANODA_ACCEPTED.json --export /path/to/hp3d.ndjson

Both commands inspect evidence of a completed check. To check the proof terms anew, follow the [full replay instructions](https://github.com/SerafimBatzoglou/hp-folding/blob/v1.0.0/HP3D/Lean/NANODA.md#reproduction-from-source) in the complete checkout.

## Figures

Open viewers/cubic.html or viewers/fcc.html locally. Each has its own copy of the coordinates and needs no server. Cubic JSON indices start at zero. FCC indices start at one. The separate source archive contains checks.py, which recounts all contacts from coordinates, compares with the embedded data and checks the four opening drawings against an exhaustive search.

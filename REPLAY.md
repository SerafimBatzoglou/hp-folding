# APX-completeness of HP folding on four lattices

## Verification supplement · 18 December 2026

The four directories contain the tracked contents of four separate Lean projects. The version identifiers below refer to the evidence snapshots in the [paper repository](https://github.com/SerafimBatzoglou/ai-math-papers). All paths in the table are relative to the corresponding Lean directory. The hyperlinks identify the independent statements to read first.

| Project | Git revision | Statement | Comparison instructions | Evidence |
|---|---|---|---|---|
| Square | 8163da4e5b65ce8ffab815ec5a0051ce660d4932 | [Validation/Spec.lean](HPSquare/Lean/Validation/Spec.lean) | [Guide](HPSquare/Lean/Validation/README.md) | [Results](HPSquare/Lean/Validation/RESULTS.md) |
| Triangular | 1ea731e8edccade898f07046d655a91fb4bb6a81 | [HPStatement.lean](HPTriAPX/Lean/HPStatement.lean) | [Guide](HPTriAPX/Lean/COMPARISON.md) | [Results](HPTriAPX/Lean/COMPARISON-RESULTS.txt) |
| Simple cubic | e4ea5a328c88efc0b630b76530c2d205c5da072e | [Review/Statement.lean](HPAPX/Lean/Review/Statement.lean) | [Guide](HPAPX/Lean/Review/README.md) | [Results](HPAPX/Lean/Review/results/receipt.json) |
| FCC | f91fc0aa9920fa8a7837b23f8fe7b31ff8687938 | [Comparator/FCCSpec.lean](HPFCCAPX/Lean/Comparator/FCCSpec.lean) | [Guide](HPFCCAPX/Lean/Comparator/README.md) | [Results](HPFCCAPX/Lean/Comparator/evidence/README.md) |

The archives preserve the original project documentation. Links in those documents pointing outside their Lean directory can be followed at the respective Git revision. The separate challenge files intentionally leave the questions unanswered. Their placeholders are excluded from the solution proofs.

## Offline checks in a fresh extraction

Use Python 3.10 or newer, with its standard library.

~~~sh
python3 -B records.py --check
python3 -B checks.py
python3 -B gaps.py
~~~

The first command checks every file listed in SHA256SUMS, recalculates the source and timing totals, and tests selected archived verdicts and input hashes against the included evidence. It verifies the square and cubic library digests, the FCC comparison inputs and logs, and the triangular comparison sources, patch and manifest. The FCC Git tree identity is checked during packaging. These are consistency checks. The cryptographic file digests here identify the distributed files, without authenticating their publisher. The second command exercises the additional paper arguments on finite inputs. The third command uses exact fractions to recompute the constants of Corollary 7. It also tests the one-page estimate on 2,621 noncrossing graphs, checks 26,569 incidence graphs with two centers, and enumerates adjacent bit groups and FCC step directions. It also checks 6,329 square skip patterns, two- and three-literal timing choices, cubic gate traversals and neighboring windows, all 72 possible FCC orientation changes and the special width at a packet boundary. These three commands require no Lean installation.

## Arithmetic for the numerical hardness gaps

[GapBounds.lean](GapBounds.lean) uses only the Lean standard distribution. With elan and Lean 4.36.0 installed, run the proof directly or replay it with four additional controls.

~~~sh
lean +leanprover/lean4:v4.36.0 -j2 GapBounds.lean
python3 -B gap_replay.py
~~~

The replay runs the unchanged file first. A temporary copy multiplies the four gaps by ten, decreasing the exponents from 12 to 11 for square, 11 to 10 for triangular, 22 to 21 for simple cubic and 87 to 86 for FCC. All four modified proofs must fail at their arithmetic goals. In a separate clean build, Lean then refutes each altered implication using explicit integer counts. These examples satisfy the hypotheses of the respective arithmetic theorems. They make no assertion of geometric realizability or of optimality for any ratio.

| Lattice | Gap η | Additional arithmetic checked | Mathematical input in Section 10 |
|---|---:|---|---|
| Square | 2 × 10⁻¹² | `squareSize`, `brackets`, `omissions`, `markOrder`, `groupLoss`, `freeArea` | Arm forest, spacer synchronization and surviving pieces in §10.2 |
| Triangular | 10⁻¹¹ | `delayObstruction`, `syncAlphabet`, `syncLoss`, `diskCounts`, `markers`, `triangularCharges` | Delay geometry, component equality and protection of disks by anchor contacts in §§10.3–4 |
| Simple cubic | 10⁻²² | `cubicCounts`, `widthOneConflict`, `returns` | Gate locality and ownership along one packet in §10.6 |
| FCC | 10⁻⁸⁷ | `spacingCount`, `clockOffset`, `flatChecks`, `fccCounts`, `seedBound`, `axial` | Local phase, local alignment and counting on maximal axial intervals in §§10.7–9 |

The shared facts `clauseCounts`, `clauses`, `matching` and `packing` check the estimates for the mixed formula, direct matching and graph. Lean's `torusBalances` verifies the four weight rows of §10.1 by kernel reduction. The base-100 digits give the balances at V faces after adding six per incident edge. Python independently enumerates the faces, checks the symmetries and the printed weights, and solves all 60 flow problems. When a manuscript is available it also compares the four rows and the order of the U faces with the TeX file.

In space use `n = gP` and `x = jP`. The terminal code uses 736 bits. The union bound establishes existence and a constant exhaustive search supplies uniformity. The replay checks the numerical inequalities in that argument and does not run this search. Simple cubic uses three boxes with radii 8192, 96 and 96. In FCC use `A = 10^6 M`, `T = 10^4 M A` and `C = 6 × 10^6`. The reference discard radius is `2 C T`. The axial length varies with the line. The theorem `axial` converts bounds on the number of intervals and failures per interval to a bound on the total number of failed middles `E`.

The main arithmetic theorems are `HPFour.square`, `HPFour.triangular`, `HPFour.cubic` and `HPFour.fcc`. They take the corresponding loss estimates as assumptions. In the planar cases the conclusion bounds the deficit from the ceiling. In the spatial cases it bounds the deficit by twice the allowance used for a yes instance. The lemma `HPFour.threshold` translates the latter result into a ratio after clearing denominators. All arithmetic inputs are natural numbers. For a half-integral triangular ceiling, double the counts, score and deficit in the triangular implication. For FCC, multiply the counts, score and deficit by four, including the numbers of defects, excluded middles, graph edges and missed packets. The estimates are homogeneous in these inputs. Code parameters and radii stay fixed. The score ceiling, the external SAT and spectral theorems, the new counting arguments and the applicability of the loss estimates are established by the paper and its references. The arithmetic file is separate from the archived Comparator runs. The four original proof library counts and the timing window exclude this addition.

## Building without access to the paper repository

The original manifests name specific commits of the paper repository. The ZIP also supplies the exact cubic proof libraries needed by the planar developments, along with Lake path overrides. Extract the whole archive and keep its directory structure. No login to the paper repository is necessary for these library builds. Lean 4.36.0 and the external dependencies (Mathlib, lean-np-complete and their dependencies) are still needed. The first build can require substantial network, memory, time and disk space. Run projects sequentially.

From inside HPSquare/Lean or HPTriAPX/Lean, use these commands.

~~~sh
export LEAN_NUM_THREADS=2
lake --packages=local-cubic.json exe cache get
lake --packages=local-cubic.json build
lake --packages=local-cubic.json env lean Audit.lean
~~~

For the square library, follow with `LEAN_NUM_THREADS=1 lake --packages=local-cubic.json env leanchecker --fresh SquareHP`. For the triangular comparison source, run `lake --packages=local-cubic.json build HPSolution` then `LEAN_NUM_THREADS=1 lake --packages=local-cubic.json env leanchecker --fresh HPSolution`.

For HPAPX/Lean and HPFCCAPX/Lean, use the same sequence without the packages option and with replay roots CubicHP and FccHP. No copy of a companion repository is needed for these projects.

The two override files change the source location of cubic_hp for the invocation. They leave the archived original manifests intact.

* Square uses the HPAPX/Lean folder. At packaging time its main library, entry point, toolchain, Lake configuration and manifest were checked to be identical to those at 5140fbdf392b762d4fcb748cb49126cfa2de904e.
* Triangular uses companions/triangular/Lean at 42f60441904eb694d8ff1333297d51cdd4f435d7 with the supplied expander-proof.patch applied. Its modified file matches the recorded SHA-256 for the comparison run. Do not run prepare-comparison.sh on this bundled copy. That script is for the original Git-based setup.

The path overrides were checked with Lake against installed external dependencies. Complete rebuilds in this alternative layout were not performed. Some archival comparison drivers require Git metadata or a specific operating system. Use the original configurations below to reproduce these exactly if you have repository access.

## Original Lean and Comparator replay with repository access

Use the committed Lean 4.36.0 toolchain and lake-manifest.json in each project. The toolchain, caches, third-party libraries, build products and large generated exports are external. The planar projects use distinct pinned versions of the cubic library. Keep these Lake dependencies as specified even though this supplement also contains the complete cubic theorem.

For full replay, the most faithful environment is a clean checkout at the indicated revision. Some scripts inspect Git metadata or use platform-specific isolation. The archive alone contains no Git history. For example, in a new working directory one can retrieve the square revision as follows.

~~~sh
git clone --no-checkout https://github.com/SerafimBatzoglou/ai-math-papers.git square-proof
cd square-proof
git checkout --detach 8163da4e5b65ce8ffab815ec5a0051ce660d4932
cd HPSquare/Lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --fresh SquareHP
python3 -B -u Validation/replay.py all
python3 -B Validation/record.py
~~~

For the other three revisions follow the same checkout pattern in separate directories. For each project begin with its own README and use the table above for the precise comparison procedure. The short commands below identify the key entry points after dependency setup.

* **Triangular** — In HPTriAPX/Lean run `sh prepare-comparison.sh` before the comparison build. This applies the supplied proof-only change to the pinned cubic dependency after checking the source. Use the [complete instructions](HPTriAPX/Lean/COMPARISON.md) for the fresh proof replay, the sandboxed Linux command `lake comparator --paranoid` and the rejection controls.
* **Simple cubic** — In HPAPX/Lean run `lake build` followed by `LEAN_NUM_THREADS=1 lake env leanchecker --fresh CubicHP`. Use a new output directory for `python3 -B Review/verify.py` and `python3 -B Review/audit_exports.py` as specified in [Review/README.md](HPAPX/Lean/Review/README.md).
* **FCC** — In HPFCCAPX/Lean run `lake build`, `LEAN_NUM_THREADS=1 lake env leanchecker --fresh FccHP`, then `python3 -B -u Comparator/replay.py`. Use `python3 -B Comparator/check_receipt.py` to check the archived record against a Git checkout.

Review the macOS profiles in the square, simple cubic and FCC instructions. The triangular record used the Linux sandbox. The comparison reports are evidence from prior builds, and the four checker configurations differ. The paper's final appendix gives the exact scope of each.

## Source counts and timing

The files counted are under the library directories SquareHP, TriAPX, CubicHP and FccHP. The pattern in records.py counts explicit theorem lines and includes private and protected theorems. Counts include reused material and are descriptive. The count of 488 files under SquareHP excludes the additional root file SquareHP.lean.

The timing ledger contains 81 distinct project turns. Its timestamps are Unix seconds and durations are the application's own millisecond counters. For the paper, the 75 completed rows were summed by phase, excluding four failed and two interrupted turns. Copying a chat inherited part of its history. Each new line of work starts at its first task-specific request. The joint selection of the APX question is counted once with simple cubic. Triangular verification review includes the short status discussion about additional checks. The new combined manuscript turn, other folding projects, and previous chat history before the APX question are outside the window. The ledger includes no conversation text.

The four proof efforts ran concurrently. Summed completed duration is 165,963,504 ms. The elapsed interval is 69,063 seconds from first start to final completion. These measure different quantities. The program prints the exact times and counts from the input data.

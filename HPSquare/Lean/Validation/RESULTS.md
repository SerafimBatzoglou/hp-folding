# Verification record for unrestricted square HP

18 December 2026 · `codex/hp-square-apx` · Apple silicon macOS

**Passed.** Lake Comparator matched the independent formulation and both of its configured kernel checks succeeded. A separate con-leche run also succeeded on the same bytes.

| Invocation | Result | Elapsed |
| --- | --- | ---: |
| Lake Comparator, including con-ron in verified mode followed by Lean's `leanchecker --from-export` | Statement and axiom checks passed, both kernels accepted, exit 0 | 193.62 s |
| Standalone con-leche in verified mode | All 31,638 pending checks completed, 32,407 declarations accepted, exit 0 | 172.44 s |

The direct run used a single worker with a sampled peak resident size of 1,768,016 KiB. The two external implementations share a design. Lake's Linux sandbox was unavailable. See the [macOS restrictions and trust assumptions](README.md#scope-and-trust) before interpreting this as evidence about untrusted submissions.

The checked target is [SquareChallenge.squareHP](Solution.lean), deterministic APX-hardness of a single explicit HP word on the square lattice. [Read the statement](Spec.lean), [review its interpretation and trust assumptions](README.md), or inspect the [machine-readable evidence](evidence.json). No changes were made to the original proof or to its pinned dependencies.

## Identity of the proof

| Milestone | Git commit |
| --- | --- |
| Square library | `c2b7f51048983f1b69a6192029603a266985fbcb` |
| Prior standard Lean verification including Scope | `465c4ac2848b30df203ed15965e3c4f3bb4044b1` |
| Standalone question frozen before writing the adapter | `077f121cf48423c61fccad138a0c3bc645218367` |
| Adapter, Comparator policy and macOS profile | `d946c656f79574abf153c3661c23f41c59cfb030` |
| Standalone statement review and initial driver | `67c4045fff0706a142063c85ebc232c40bf7fa17` |

The two export preparations yielded byte-identical streams under `cmp`. The solution stream contains `SquareHP.square_hp_reduction`, `SquareHP.square_hp_apx_hard`, `SquareHP.Binary.IO.list_programs`, `Scope.explicit` and the final theorem. Only `propext`, `Classical.choice` and `Quot.sound` occur as axiom declarations in the solution. The challenge alone has `sorryAx`. The comparison has one named theorem and zero definition holes.

| Export | Bytes | SHA-256 |
| --- | ---: | --- |
| Question | 19,838,050 | `ea086041646826d9937c46ec74fb9a02d21aaf63dba8d956d01df390d4020c56` |
| Solution | 396,481,591 | `1485218e44493016e5a55e5cab30c4d0a14a6bc21bdd3ce1a5244b01cff980cb` |

## Toolchain

Lean 4.36.0, Lake Comparator, `leanchecker` and the bundled exporter come from Lean release commit [611c117b](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). The serialized format and exporter both report 3.1.0. All eleven [manifest](../lake-manifest.json) packages matched their pinned Git revisions and had clean tracked files at validation. The record includes hashes for the tools and shared Lean libraries and the full dependency list.

The [release build recipe](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L990-L1062) fixes [con-ron at cb54c9a4](https://github.com/leanprover/con-ron/tree/cb54c9a4e5f604a678b0230f96b8358b9fd73c82) and [con-leche at b46cb0e6](https://github.com/leanprover/con-leche/tree/b46cb0e6138d975e657857526839a3c7d8a1df20). Both executable revisions are attributed from the build recipe. Binary hashes identify the actual tools. The external checkers use a different implementation from the standard Lean kernel. They share a design with one another, with con-ron porting con-leche to Rust. Their agreement represents a check across implementations of the same approach.

## Checks

* The [separate statement review](Review.lean) passed with warnings as errors, including nonvacuity for every word and the zero-optimum cases. It is outside the kernel export.
* All six [negative controls](README.md#what-the-controls-distinguish) returned exit 1 with the expected specific diagnostics. No timeout or process failure counts as a successful rejection.
* The first con-ron launch used its hardware-dependent default, about twelve workers. It was stopped and excluded from the results. All completed con-ron runs used two workers with `--verified`. The first successful Comparator run took 213.17 seconds. The recorded run repeats the comparison using the replay script.
* con-ron reports 32,437 fold records. It models one block, `Lean.Syntax`, with 30 generated declarations checked by its fold. Eight prelude record copies were dropped. It completed all 31,638 pending checks and reported 32,407 accepted declarations. These are checker-specific counts over the exported closure, distinct from the number of declarations in the original project.

## Excluded experiment

[Nanoda 0.4.17](https://github.com/ammkrn/nanoda_lib/tree/4c544ed4099c8227f07d5de77ad1e69fb0740a27) produced **no verdict** on this proof. The distributed executable exhausted the stack in serial mode with the default and raised shell stack limit and also with two workers. A rebuild with a 256 MiB Mach-O main stack also overflowed. A separate launcher ran the unchanged pinned CLI on one thread with 2 GiB of stack address space. It rejected the placeholder with exit 1 and the specific unpermitted-axiom error for `sorryAx`. On the genuine proof its resident memory crossed 12 GiB and the run was terminated to limit the load on the Mac. This was an operational stop, with no mathematical finding. These attempts are excluded from the successful runs and from the replay command. The initial driver at 67c4045 predates this finding. Use the current driver.

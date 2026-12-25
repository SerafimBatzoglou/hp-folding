# Verification record for FCCSpec.certified

The proof and independent statement at `06a3353581b5847e043ba252f7510fe7b26f3a6a` were checked on 18 December 2026 on macOS arm64. The underlying FccHP library is unchanged from the original Lean certificate. [The specification](../FCCSpec.lean) is the text to review for the mathematical claim. [The replay instructions](../README.md#reproduce) describe how to generate the exports again.

| Test | Required behavior | Evidence |
| --- | --- | --- |
| Initial comparison | Accept with con-ron and Lean | [initial.log](initial.log) |
| Use the question as the answer | Reject the unproved placeholder, exit 1 | [placeholder.log](placeholder.log) |
| Count adjacent backbone HH pairs as well | Reject a changed definition at FCCSpec.contacts, exit 1 | [mismatch.log](mismatch.log) |
| Scripted comparison | Accept with con-ron and Lean, exit 0 | [full.log](full.log) |

The comparison target is the conjunction of the binary target verification theorem and the APX-hardness theorem. The [receipt](receipt.json) identifies the inputs, the source tree of the proof library, the pinned dependency manifest, executable hashes, three exports, exit codes and the scripted run's log hashes. The initial comparison used the same configuration and byte-identical question and solution exports. Its log has SHA-256 `21532e090567eafaf530152cd01b19ac8649ab10e3562c0a2c1353222e74131a`.

The solution export contains the original FccHP.apx_hard and FccHP.fcc_certified declarations together with the independent bridge. Direct inventory finds only propext, Classical.choice and Quot.sound as axioms. The two questions contain the expected extra sorryAx and no FccHP names. The Rust checker reported 55,854 declarations accepted in verified mode, with 54,767 checks after installation. These are counts in that checker's processing of the target export and use different conventions from the library-wide Lean audit.

**Sandbox scope.** The first warning in each log is Lake's own warning for running without its Linux-only bubblewrap layer. On this Mac the comparison command and both checker processes ran under the separate [macOS profile](../macos.sb). A local probe confirmed a write to the input directory and a read of the checkout's lean-toolchain file were denied, while scratch writes and export reads succeeded. This probe is a limited check of the profile. The source builds and exports are trusted and there has been no Linux replay here.

## Check the recorded data

From `HPFCCAPX/Lean`, run the first command to compare the archived hashes and verdicts with the checkout. For the second command, supply the run directory printed by a complete invocation of the replay script.

~~~sh
python3 -B Comparator/check_receipt.py
python3 -B Comparator/check_receipt.py .lake/fcc-comparator/REPLACE_WITH_RUN_DIRECTORY
~~~

The second command also inspects the exported names and axiom records and tests byte equality with the saved export digests. The large exports are regenerated locally. This strict digest check is additional to the logical verdict. A different platform or export ordering can change bytes. Tool hashes identify the recorded platform. The receipt is a reproducibility aid, and the proof check itself is the Comparator run.

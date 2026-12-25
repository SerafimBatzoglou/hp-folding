# Independent Nanoda replay of the square-lattice theorem

**Passed on 23 December 2026 UTC.** Nanoda 0.4.33 accepted
[SquareFold.beyond_one_third](SquareFold/FinalTheorem.lean) and its full
transitive proof dependencies. The [joint audit](NANODA_RESULT.json)
finished at 08:25:56 UTC. It verified the two successful exits, the
worker traces and the input identities. Every declaration was credited
to exactly one phase. The only axioms were `propext`, `Classical.choice`
and `Quot.sound`. The [original Lean proof](VERIFICATION.md), its
statement and the Lake pins are unchanged.

| Phase | Declarations checked | Used by the main theorem, including itself | Exit status |
|---|---:|---:|---:|
| Closed initial segment | 69,928 | 69,920 | 0 |
| Remaining declarations in the full environment | 121,585 | 121,529 | 0 |
| **Total** | **191,513** | **191,449** | |

The final declaration is slot 191,512 in zero-based order. The
[receipt](NANODA_RESULT.json) records the exact proof stream, checker
identities and coverage. Its SHA-256 is
`d72e237220dcabba46ea5003e8a5d549fe49ec5d287c7a5f841f3c03efdd53e4`.
The audit printed the following result.

```text
ACCEPTED SquareFold.beyond_one_third 191513 declarations with disjoint coverage
```

The published receipts describe the run. The [reproduction steps](#reproduction-on-macos)
regenerate the proof data and invoke the independent kernel.

## Scope

The last root is [SquareFold.beyond_one_third](SquareFold/FinalTheorem.lean)
with type [SquareFold.Public.Theorem](SquareFold/PublicStatement.lean).
The guarantee is ⌈69 OPT / 200⌉ for every binary word, with a single
polynomial-time algorithm. The original theorem and all proof terms
are preserved. The other five requested roots are `certified`,
`binary_guarantee`, `algorithm_poly`, `algorithm_correct` and
`decoded_approximation`, all in the SquareFold namespace. Lean exports the
union of their transitive closures with the main theorem's closure.

An independent [dependency traversal](tools/nanoda_closure.py) follows
constant references in types, bodies, projections and reduction rules.
It includes the primitives for literals and treats each inductive block
and the quotient primitives as whole packages. The [result](NANODA_CLOSURE.json)
counts 191,448 dependencies plus the main theorem. It reaches all 60,085
links. Of those 191,449 declarations, 69,920 fall in the initial segment
and 121,529 in the remaining segment. The union for all six requested
roots adds 64 declarations. Traversing from every declaration in the
first segment reached no declaration outside it.

The [inventory](tools/nanoda_run.py) checks the exact Lean revision,
declaration order, presence of the final segment joins and `through60`,
the type of the final theorem, the four quotient primitives and the
complete link sequences in six large tables. The [configuration](tools/nanoda.json)
admits only `propext`, `Classical.choice` and `Quot.sound`. A disallowed
axiom is a hard error. Every declaration, including the imported ones,
must pass Nanoda's own `ExportFile::check_declar` at
[7aa17cf6](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).
The [scheduler](tools/nanoda_check.rs) calls that function on the
immutable parsed environment, as Nanoda's own parallel loop does.
It checks that the parser skipped no axioms and validates each declaration
name index against the independent plan before starting the workers.

## Export and tests

The table certificates contain integers with about 158,000 decimal
digits. The [export builder](tools/nanoda_transport.sh) checks the SHA-256
digests of Lean 4.36.0's exporter sources, combines the writer and command
entry point, and changes just the storage representation for naturals
at least 2⁵¹². The [transport](tools/nanoda_nat.c) uses the Lean GMP
interface to write them in hexadecimal. Zstandard compresses the stream.
The decoder restores canonical decimal strings **before** the unmodified
Nanoda parser reads the data. The compressed file, decompressed transport
and actual decimal proof stream have distinct hashes.

* The stock Lean export of `SquareFold.Circle.Orbit.Batch28W21.link9`
  has 35,733,839 bytes. A byte comparison against the decoded transport
  passed. Stock Nanoda checked all 7,537 declarations with zero errors.
  The SHA-256 digest of this input is
  `726c3ef2227033c2cc4596bce91a19446983bd224289395bf2ebf1b02c626190`.
  Stock Nanoda also rejected an otherwise valid export with one bit
  changed in a large integer of the certificate.
* A second [pilot](tools/nanoda_pilot.py) checks all 52 links of
  `SquareFold.Circle.Orbit.Batch28W21.total0` together with their
  dependencies. The full set of 7,818 declarations passed.
* The [restart and rejection tests](tools/nanoda_test.py) kill a separate
  14-declaration trial after saving three checks. All eleven outstanding
  declarations are checked on restart. Both stock Nanoda and the
  scheduler reject an ill-typed proof and an extra axiom. Further tests
  reject an altered export, a reordered plan and a damaged checkpoint.

## Production input and statement comparison

[Input record](NANODA_INPUT.json) and [statement comparison](NANODA_STATEMENT.json)
were made using the proof tree of `7aaa1ef`. The source and proof statement
are the same as in the prior Lean check. The fresh Lake check found
11,898 jobs up to date for the final module. The export and compression
both exited successfully. The transport takes 32,337,636,716 bytes before
compression and 5,256,882,047 after compression.

The inventory found 191,513 declarations including 182,789 theorems.
The 60,085 named links are distributed as follows.

| Table | Links |
|---|---:|
| 24, score 18 | 3,938 |
| 26, score 19 | 1,341 |
| 27, score 20 | 7,947 |
| 28, score 21, first part | 14,253 |
| 28, score 21, second part | 16,188 |
| 28, score 21, last part | 16,418 |

The [statement audit](tools/nanoda_statement.py) independently invokes
the stock exporter on `SquareFold.Public.Theorem`. The 3,869 declarations
in this reference export all occur in the production export. The final
theorem's type is a direct reference to this same declaration. The audit
compares terms structurally, translating the file-local indices for
names, levels and expressions. Lean's writer uses `HashMap Expr` with
`BEq Expr` implemented by `Expr.eqv`. Expression sharing can select
different local binder labels and implicit argument annotations according
to which expression is visited first. The comparison observed 13 label
differences and one annotation difference. It preserves the de Bruijn
indices, binder domains, bodies, global names, universe levels and literals.
[Tests](tools/nanoda_statement_test.py) allowed a change of local binder
name and detected separate changes to 69, 199 and 200.

## Full proof delivery

The first full parse finished at 17:09:28 UTC on 22 December 2026.
The successful second phase loaded the identical input at 06:19:43 UTC
on 23 December. The 38,685,975,623-byte decimal input has SHA-256
`fd0a33be08be03d9e3a6ca746f8c9e23957a9734d29fb432288f46717ed64f05`.
The [independent conversion](tools/nanoda_decimal.py) uses Python's
integers to reconstruct the entire decimal stream from the compressed
transport, then compares its length and SHA-256 to the actual delivery.
This test passed on 22 December at 19:30 UTC. Python 3.14.8 rebuilt
all 273,497 hexadecimal literals. The longest had 158,703 decimal digits.
The [independent record](NANODA_DECIMAL.json) agrees with the byte
count and digest observed at the checker's standard input.

## Memory and recovery

The first two-worker check reached 25,695 saved successes. Its 27 GiB
memory guard stopped the process during two simultaneous `Twin21`
reductions. Both were still unfinished. A separate run of stock
`leanexport SquareFold.Twin21 -- SquareFold.Middle.TwinScan.case21`
produced a 5,779,005-byte input with SHA-256
`cc37e7c615fc21b21a9e2a0f922bee4046532ae94f89b83526ba2dace571acae`.
The same Nanoda driver checked all 2,013 declarations in this test using
one worker. None of these test successes were imported into the main run.
The production restart used one worker, with identical inputs and the
same limit. Its incoming flags matched the saved checkpoint exactly.
The audit counted 25,697 worker starts in the interrupted run. The only
unsaved starts were slots 25,695 and 25,696. The next invocation
successfully checked both and nine more. The 27 GiB footprint guard
stopped the process at slot 25,706. We verified the two saved run
histories against the new plan and restarted from 25,706 with
`MallocSpaceEfficient=1` and one worker. Another stop occurred at slot
25,784 in `Corner14`. The original full-environment checkpoints remain
available for diagnosis. The two-stage verification starts at zero.
It takes no credit for earlier checks.

## Two-stage verification

The large integers used by the later tables occupy memory even while
Nanoda checks earlier arithmetic proofs. We can avoid this cost for
the early proofs by choosing a declaration boundary at which the
initial segment is already closed under dependencies.

1. [Prepare the streams](tools/nanoda_stream.py). The initial segment
   ends immediately after `SquareFold.Lane.Edge.proves`. Its 3,816,374,213
   bytes have SHA-256
   `6de29ac2a4b47728b6662263b3cd03beaaced02925aded09f37d81d6b47285b6`.
2. [Check the initial segment](tools/nanoda_prefix.py) in its own
   environment. It contains declarations 0 through 69,927. The parser
   and kernel see all their dependencies, with no new assumptions.
3. [Check the rest](tools/nanoda_tail.py) with the entire proof loaded.
   The first phase must have a clean receipt and every one of its
   declaration bits set. Compare the initial bytes directly with
   those fed to the full parser. Check all name indices against
   both inventories. Verify the full decimal digest. The tail
   controller issues credit only for successful calls on slots
   69,928 through 191,512. Its bitmap keeps the prefix positions zero.
4. [Audit both phases](tools/nanoda_split_audit.py). The final test
   requires the two bitmaps to add to one at each slot, including
   every dependency of the main theorem. Check both successful exits,
   schedules, worker traces, input identities and the two independent
   checks of the statement and decimal encoding.

[Control cases](tools/nanoda_split_test.py) use a small stock export.
They reject an incomplete first phase, an overlap, a different initial
byte sequence, an ill-typed final proof and an attempt to omit the last
check.

## Production schedule

[The first stage passed](NANODA_PREFIX.json) at 05:27:03 UTC on
23 December. Its worker log and checkpoint audit cover all 69,928
declarations, with exit status zero. The separate second stage started
at 05:27:12 UTC and finished at 08:24:58 UTC. It checked all 121,585
remaining declarations, including the main theorem, in one invocation.
From the first prefix invocation to the end of the second phase,
12 hours 35 minutes 28 seconds elapsed. This includes sleep and restart
time and excludes preliminary runs and the final audit.

The prefix run started with two workers. On 23 December the run
resumed with four after saving 40,736 successes. The plan at restart
was checked against the last two-worker bitmap and the earlier worker
trace. The SHA-256 of the 69,928 uncompressed checkpoint flags was
`5a90f1996694e7c010a6c44345e75009f6779368b7ca44d9942278a01b9dc057`.
The next two checks were in flight at the time of the switch. Both
were scheduled again. The second stage used three workers.

## Reproduction on macOS

Start in this checkout's `SquareFold/Lean` after the
[Lean build](README.md#rebuild). The run used Rust 1.94.0, Python 3.14.8,
the pinned Lean toolchain, Homebrew GMP headers, the toolchain GMP
library, the system C compiler and Zstandard. Keep the build and the
ignored working area in the Developer checkout. Use a clean working area
for a fresh run. Do not rebuild the checker or overwrite an export when
resuming.

```sh
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=2
export TMPDIR="$PWD/../.scratch"
mkdir -p "$TMPDIR/nanoda"
ulimit -s 65520
tools/nanoda_build.sh
tools/nanoda_transport.sh
python3 tools/nanoda_test.py
python3 tools/nanoda_pilot.py
nice -n 10 python3 -u tools/nanoda_export.py
nice -n 15 python3 -u tools/nanoda_stream.py
nice -n 16 python3 tools/nanoda_closure.py
nice -n 12 python3 tools/nanoda_statement.py
python3 tools/nanoda_statement_test.py
nice -n 15 python3 tools/nanoda_decimal.py
python3 tools/nanoda_split_test.py
MallocSpaceEfficient=1 nice -n 11 python3 -u tools/nanoda_prefix.py 4
MallocSpaceEfficient=1 nice -n 11 python3 -u tools/nanoda_tail.py 3
python3 tools/nanoda_split_audit.py
```

Run `python3 tools/nanoda_split_audit.py --progress` to inspect live
counts. The final argument of each checker invocation is the worker
count. The workers share one parsed environment. The default physical
footprint guard is 27 GiB. Work files live under `../.scratch/nanoda`.
The exporter checks Lake freshness and the Git identities of the proof
sources, then publishes `export.json` after the writer and compressor
exit successfully.

Two alternating, checksummed checkpoints in each of `prefix` and `tail`
save the successful declaration indices every 30 seconds or 4,096
checks. After an interruption rerun only the unfinished phase with the
same files and executable. Its parser rereads the input. An unfinished
declaration is checked again. A successful phase writes `accepted.json`
in its own directory. Keep the files for the final audit, which writes
`split-audited.json` only on complete coverage. The earlier
`nanoda.py` and `nanoda_audit.py --progress` commands refer to the
superseded single-environment run.

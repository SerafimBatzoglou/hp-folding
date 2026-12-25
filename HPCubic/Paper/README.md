# A 199/500 approximation for HP folding on the simple cubic lattice

[Read the paper](output/pdf/cubic.pdf) · [LaTeX source](cubic.tex) ·
[Lean statement of the joint bound](PaperProof.lean) ·
[Formal theorem](../Lean/CubicHP/Verified.lean)

The first two pages state the result and give its deduction. Sections 2–5
construct the two candidate folds. Section 6 removes the additive error for
all word lengths. Section 7 describes the checks. Appendices A–C and the
files here form the computer-assisted part of the proof. All proof data
are included. No search service, old experiments or network access is
needed for the arithmetic and path checks.

The theorem is existential with a constructive algorithm. Constants in the
exact polynomial search are far beyond practical use. The scripts here
verify proof certificates. They are not an implementation of that search.

## Algorithm at a glance

Here positions and spacings refer to the original word. Only the list
of residues used to guarantee contacts is reduced. A discarded H remains
an H when the candidates are scored.

~~~text
Mixed
    rotate the retained list at a minimum of the parity balance
    for each possible cut, read one part forward and the other backward
        partition both readings by shortest suffix of nonnegative weight
        solve the local schedules, carrying the phase and loan bit
    choose the nearer side of the first crossing of the two marker counts
    keep equal multiples of eight by low-demand block removal
    adjust markers near the turns, resolve opposite hits simultaneously
    draw the four tracks and the connecting turns and links
    restrict the cycle to the original times

Circular
    for each parity and each direction, table size and sign
        tile the original interval row by maximum total price
        apply the chosen deletions and insertions
    for each of the 64 pairs of edited rows
        merge the rows by time and try every cyclic window of odd-row size
        maximize the certified score of the retained track interiors
        draw that cut and restrict the cycle to the original times
    return the highest scoring candidate
~~~

The paper gives the top-level solver on page 2. Its exact fallback searches
a constant number of straight runs even if the full word is arbitrarily
long. Every finite maximization may resolve remaining ties in a fixed order.

## Three cubic walks in Figure 3

[Rotate the folds offline](figures/folds.html) or see page 10.
Open the HTML file in a browser. Drag to rotate, move the slider to
trace the chain and use the contact menu to isolate the four new pairs.
[The data](figures/folds.json) give each HP word, its integer coordinates
in traversal order and every contact as a zero-based pair of indices.

The two short walks fold the same 13 letters. Rule 101 takes their
internal score from 0 to 4. The second walk occurs by translation at
positions 2 through 14 of a 62-letter circular candidate. The latter uses
the two forward rows with the small, low price table. Their maximizing
partitions use rules 101 and 117. Only rule 101 earns a bonus on the chosen
tracks. With five centers per track the cut guarantees 30 contacts and
the walk realizes 34. With 16 H's of each parity, 27 would already
suffice for the short-input acceptance test. This is one admissible
candidate, with no claim of optimality.

[folds.py](folds.py) replays those two row choices and every cut for
that pair, constructs the walks, checks the centers, unit steps and
self-avoidance, recounts the contacts and compares the JSON and viewer.
Run `make figures PYTHON=python3.13` to regenerate the data, synchronize
the standalone viewer and rerender the PNGs and TeX labels using
[render.py](render.py). Only this optional rerender needs NumPy (tested
with 2.4.0). The usual PDF build uses the included images.

## Quick reproduction

Keep the sibling directories `Paper` and `Lean` together. In the archive,
first enter `HPCubic` and optionally verify its manifest with
`shasum -a 256 -c SHA256SUMS`. Then run the following commands in `Paper`.

~~~sh
make check
make pdf
~~~

Use Python 3.11 or later without optimization, for instance
`make check PYTHON=python3.13`. The checks use only the Python
standard library. The PDF uses pdfLaTeX and latexmk with a full TeX Live
installation including newtx, microtype, cleveref and TikZ. TeX writes
temporary files to `tmp/pdfs`. The deliverable is `output/pdf/cubic.pdf`.
The paper has no author or affiliation metadata.

### What the short checks establish

* [catalogue.py](catalogue.py) regenerates Appendix C in memory.
  [Tables.lean](Tables.lean) exports [menu.txt](menu.txt). Each G record
  gives the graph rule's table and sign bits, tag, price, shared flag
  and masks. T records give the actual accepted letters of each physical
  test as bit sets and its wait flag. R records give the route name, table
  and sign bits, tag, price, anchor, payment, direct and insertion bits,
  number of tests, wait bit and deletions. All four tables must agree on
  patterns and edits. Use `python3 -B catalogue.py --write` to regenerate.
* [trials.py](trials.py) verifies the long-piece bound by residue class
  and deduces all 646 short-piece trial parameters. It reads the numerical
  certificates in [Trials](../Lean/CubicHP/Trials), translates to signed
  integer differences, propagates the exact set of open assumptions and
  checks every inference. The alphabet is base 32 with continuation bit
  32, starting at character code 48, with code 44 written as p. For a
  record the first integer is the opcode, the second the bound plus 1024,
  followed by arguments and references as specified by ARITY.
* [rows.py](rows.py) checks the physical masks, all fee endpoints,
  final arithmetic and six graphs in [Frontiers](../Lean/CubicHP/Frontiers).
  A card gives its flag, debt and four packed lists of unfinished offers.
  In each list the low six bits give its length. Each subsequent 16-bit
  field stores a suffix index plus two and a value, in low and high bytes.
  Sort distinct nonempty proper suffixes lexicographically, after reversing
  the dictionaries for the backward readers. The low ten bits of each
  94-bit transition give the successor card. Ignore the other 84 bits and
  recompute the four optimal transfers from the masks and prices.
* [routes.py](routes.py) checks every adjustable edge of all 428 mixed
  single paths by disjoint boxes in the two diagonal coordinates and
  height. It counts contacts directly from positions. It checks the seven
  turn pairs from words, compares with the formal edges and checks the
  gap partition at all thresholds.
* [paths.py](paths.py) checks [paths.txt](paths.txt), a compact list of
  456 step words including the 428 preceding paths. It also checks the
  nine narrow paths and 19 other circular skeletons. For the latter it
  derives the guaranteed H times and pins from the specified minimum gaps.
  Every adjustable gap has one stretchable edge, and any immediate H used
  remains immediate. This proves the site checks for every simultaneous
  extension. Use `python3 -B paths.py --write` to regenerate this file.
* [controls.py](controls.py) mutates data in memory. It tries an unavailable
  premise, an open assumption, a one-unit reduction of a tight successor
  debt, an inflated low-side fee, a colliding detour, an inflated contact
  count and a mismatched spacing. All seven must fail.

The step words use the order and conventions of Appendix B. Names
`rH_I` use height H and row I in the extra family. For `wideHI` the
first digit gives the height. The last digit is 0 or 1 for the two
cases with x = 3. For x at least 5 it equals 2 plus twice the long-switch
bit plus the long-exit bit. Octet rows are numbered from 0. Within each
other named family use the first fitting row, including fixed spacings.
The printed words are a convenience. The proof reads the full coordinates
directly and verifies the selection on actual input times.

## Lean reproduction

Install elan, Git and a C toolchain. On the first build allow network access
for the pinned Lean, mathlib and np-complete dependencies. Keep two Lean
threads for the memory-intensive tasks. Run the commands from `Paper`.

~~~sh
export LEAN_NUM_THREADS=2
mkdir -p tmp
export TMPDIR="$PWD/tmp"
(cd ../Lean && lake exe cache get)
make formal
~~~

The command builds the original library, compares a fresh Lean table export
byte for byte with the stored one, and runs these checks in sequence.

1. [PaperProof.lean](PaperProof.lean) assembles the circular cases and
   obtains Proposition 2. Its proof uses the same mixed plan twice, once
   for the expenditure and once for the circular price. It also derives
   Theorem 1 from the two physical solvers, without invoking the closed
   theorem as a premise.
2. [CheckStatement.lean](../Lean/CheckStatement.lean) expands the machine,
   time, step, injectivity and score predicates. The variables for the one
   machine and polynomial occur outside the universal word quantifier.
3. [CheckElastic.lean](../Lean/CheckElastic.lean) and
   [CheckPacked.lean](../Lean/CheckPacked.lean) reject malformed geometry
   and graph witnesses in Lean.
4. [Audit.lean](../Lean/Audit.lean) checks module coverage and the transitive
   dependency graph. The local audit counts 20,077 declarations in 559
   modules. The axiom list is propext, Classical.choice and Quot.sound.
   The larger independent-kernel count below includes imported dependencies.

### Paper to proof index

Names in this table are file stems under [Lean/CubicHP](../Lean/CubicHP).
Its local development notes sometimes discuss partial obligations at that
point in the import order. The final statements in Verified and the audit
are the authoritative closure checks.

| Argument | Entry points |
| --- | --- |
| Definition, score, time, ratio | Optimum, Target, Minority, Reduction, Combined, Verified |
| Joint proposition | Ledger, Assembly, ArmScore, RowTotals, Bands, PaperProof in this directory |
| Retention, pivot, meeting | RetainTime, Pivot, Meeting, PieceLedger |
| Positive and zero pieces | LocalMoves, LocalAssembly, Double, LargeDecision, LocalClosed |
| Clip, repairs, mixed solver | ClipBlocks, ClipCost, Shift, ShiftCost, ArmScore, TipMachine |
| Circular edits and cuts | RowPatterns, RowDP, RowProof, RowCalendar, CutLanes, CutAverage, CutScore |
| Price and transfers | SwitchSplit, RunHistory, RunCode, RunProof, FrontierCheck, FrontierBatch, TilePrices, Bands |
| Bounded runs and exact search | Marks, Relocate, Shell, Anchors, Turns, Combined |
| Appendix A | MarkChain, Trial, TrialFacts, TrialRect, Trials/All, LocalClosed |
| Mixed geometry | SingleMirror, GroundHook, Climb, TipBranch, ExtraPath, WideBranch, OctetBranch, DoubleTime, StripTime, TipRows |
| Circular boundaries | TrackFragment, TrackDemand, TrackCore, TrackIncoming, TrackPadTime, TrackUnderTime, TrackDelayTime, TrackJoinTime, TrackTileShape |

For complete circular blocks, prepend `Track` to each stem except Verified.
Each entry assembles its coordinate formulas, input clock proofs and score
witnesses. [TrackTileCases](../Lean/CubicHP/TrackTileCases.lean) dispatches
the list and [PaperProof](PaperProof.lean) assembles all three classes.

| Tags | Proof stem |
| --- | --- |
| 88, 89, 136, 137 | NarrowTime |
| 90, 91 | HigherTime |
| 92, 94–97, 152, 154 | RibbonRoutes |
| 93, 107 | BridgeTime |
| 98, 99, 102–105, 108, 158 | DirectTime |
| 100, 101, 161 | ExchangeTime |
| 109, 110, 140, 148–151 | AdjacentTime |
| 112–115 | HookTime |
| 116, 117, 124, 125 | ReturnTime |
| 123 | BoxTime |
| 126, 127, 132, 133 | BendTime |
| 128–131 | DoubleBendTime |
| 155, 156, 159, 160 | NotchTime |
| 7, 8, 118, 119, 134, 135, 138, 139, 143 | Verified |

## Independent Nanoda check

The [acceptance record](../Lean/NANODA_RESULT.json) belongs to the original
optimum theorem. The proof inputs at commit `1efb647e` are unchanged.
Nanoda checked all 31,651 declarations using the original 0.4.33 library,
including 574 additional recursors beyond the kernel dependency graph.
The 604,209,536-byte export has SHA-256
`7d9a8791df74e9030dcadb2567f4ed64e459b79d5bd58edcf088b8c37e613cb6`.
The new manuscript assembly is separately elaborated and checked in Lean.
Neither kernel checks natural-language prose or the independent Python
checks. These are separate ways to inspect the proof.

For a fresh replay use the pinned sources after the Lean build. The
export script uses a clean Git tree to identify the inputs. In an unpacked
archive without Git metadata, create a local snapshot once inside `Lean`
before replay. No remote is needed for the snapshot.

~~~sh
git init
git add CubicHP CubicHP.lean TrialReplay.lean lakefile.toml lake-manifest.json lean-toolchain
git -c user.name=Reproduction -c user.email=local@example.invalid commit -m 'Proof inputs'
~~~

Run the following in `Lean`. The original replay used Python 3.13,
Rust and Cargo 1.94.0, with the library pinned by the build script.

~~~sh
export LEAN_NUM_THREADS=2
sh nanoda/nanoda_build.sh
python3 -B nanoda/nanoda_test.py
python3 -B nanoda/nanoda_export.py
lake env lean -j2 nanoda/Expected.lean
python3 -B nanoda/nanoda_run.py --workers 2
python3 -B nanoda/audit.py
~~~

On an interrupted run retain `.lake/nanoda` and repeat the final two
commands. For a completed local replay use only the last command to
recheck the receipt and the current proof identity. A new local Git commit
can change the source revision in a receipt. The declaration set, checker
verdict and verified formulas are the relevant comparisons.

## Distribution

From `Paper` run `make bundle` to check the finite data, build the PDF
and create `output/cubic-proof.zip`. The archive includes the paper,
the source of the formal proof, the finite data and the verification tools.
Build caches, compiler binaries and the large Nanoda export are excluded.
Run `make formal` separately when the Lean environment is installed.

# A two-thirds approximation for HP folding on the triangular lattice

[Read the 21-page paper](output/pdf/triangular-hp.pdf) · [Edit the LaTeX](triangular-hp.tex)

Sections 2–7 prove the two inequalities for one fold, with five finite checks.
Section 8 gives the algorithms to regenerate and validate those checks.
Section 9 describes the formal solver and the two kernel checks. The proof
and solver sources used for this manuscript are those of revision
`6376bc051600267ed85fbf545baa9ecf1cd4c875`. The files in this directory
supply the manuscript, drawings, and checks of its examples and counts.

## Typeset the paper

From `HP2DTri/Paper`, use a full TeX Live installation with pdfLaTeX
(tested with TeX Live 2025).

```sh
./build.sh
```

The script makes three passes, checks the log and writes the PDF under
`output/pdf/`. The four vector figures are included in [figures](figures).
To edit the drawings, change [figures.py](figures.py) and run
`python3 -B figures.py` with ReportLab 4, then rebuild. The drawing code
checks the contact counts of both folds in Figure 3.

[Figure 4 on page 9](figures/folds.pdf) shows the three output walks
for strings of 25, 36 and 48 letters. [The plotted data](fold_examples.py)
give the input words, steps from the first site, and scores in each
direction. The diagrams use rigid rotations of the lattice. In B and C the
numbered H sites are aligned at the same scale so that the lengthened P
runs can be followed directly. To check only these drawings against the
constructor after building `../.scratch/mobile_solver`, run
`python3 -B fold_examples.py` from this directory.

## Reproduce Table 1 and the examples

From `HP2DTri`, with C++20 and Python 3.10 or newer, run

```sh
mkdir -p .scratch
./replay_mobile.sh > .scratch/paper-replay.txt
diff -u MOBILE_REPLAY.txt .scratch/paper-replay.txt
python3 -B Paper/paper_checks.py --transcript .scratch/paper-replay.txt
```

The [replay](../replay_mobile.sh) regenerates the graph and both
certificates, writes the individual bounds to `.scratch/mobile-leaves`,
and checks all individual cases. [The paper checks](paper_checks.py) read
that trace and the transcript, check the catalogue digest, and reconstruct
the table and the counts of 38,938, 2,136 and 1,518 improvements. They also
check the worked examples, including the two plans in Figure 3. For Figure 4
they compare every plotted coordinate with the winning walk up to translation
and independently recount contacts using the lattice norm. For the
layer-three and layer-six examples the script compiles the replay definitions
with [a short driver](small_layers.cpp) in place of the original main
function. It does not modify the replay files. The full proof is independent
of these additional descriptive checks.

For a quick example after the replay, run

```sh
echo HPPHPPHPPHPPHPPHPHPH | python3 -B mobile.py
```

The result begins with 11 followed by the twenty sites in chain order.

## Check the formal result

Follow the [Lean instructions](../Lean/README.md) for the pinned toolchain,
the build, and the independent Nanoda run. These are separate from the
much shorter C++ and Python replay. The formal statement is in
[Final.lean](../Lean/Ratio/Final.lean), with the bit and time interface in
[Target.lean](../Lean/Ratio/Target.lean). The supplement includes

- the [Lean build and audit report](../Lean/VERIFICATION.txt),
- the [Nanoda input inventory](../Lean/NANODA_INPUT.json) and
  [acceptance receipt](../Lean/NANODA_ACCEPTED.json),
- the sources and generators for the checked data.

Generated Lean modules, dependency caches, executables and the raw proof
stream are rebuilt locally. The Nanoda runner records `git rev-parse HEAD`.
Use a Git checkout for that run. If starting from an extracted archive,
first put the extracted sources in a local Git repository with an initial
commit. The commit recorded in that case identifies your local snapshot.

## Export the supplement

From the repository root, after committing, the following command includes
the paper, all tracked proof sources, the catalogue, replay tools and the
recorded verification results. It omits build caches and unrelated projects.

```sh
git archive --format=zip --output=HP2DTri/Paper/output/triangular-hp-source.zip HEAD HP2DTri
```

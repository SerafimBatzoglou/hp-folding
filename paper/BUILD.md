# Approximability of HP Folding on Four Lattices

**Improved Algorithms and APX-Completeness**

Serafim Batzoglou

With OpenAI Codex using GPT-6.3 Astra and formal verification in Lean 4.

## Build

Extract the complete source tree. From its top level, run

```sh
python3 -B build.py
```

Use Python 3.10 or newer, TeX Live 2025 with latexmk, pdfLaTeX, newtx, Source Sans Pro, TikZ, hyperref and cleveref, Poppler's pdftotext and qpdf 12. The source tree includes every figure and the bibliography. Building the paper and checking the examples require no network access, other repositories or Lean installation. The script uses tmp/ for intermediate files and writes [the paper](output/pdf/hp-folding.pdf). See tmp/build.log and tmp/pdfs/main.log if TeX fails. To run TeX alone from source/, use `latexmk -norc -pdf -halt-on-error main.tex`.

The authoring build suppresses PDF timestamps and IDs. Exact byte comparison is meaningful for the same fonts and toolchain. Run `python3 -B build.py --archive` to produce an editable source archive, a separate pdfLaTeX-only ZIP for Hexagon and checksums for the available deliverables. The latter ZIP has `main.tex` at the root. It contains the 60 TeX inputs and 22 figures used by pdfLaTeX. Its contents are checked against the TeX input log. The Lean projects, proof data and viewers are available separately in the [public repository](https://github.com/SerafimBatzoglou/hp-folding).

## Read and check

* [main.tex](source/main.tex) gives the chapter order. The cover, introductory example, common lemmas and discussion are in source/. Each lattice directory contains its algorithmic proof. The geometric appendices and numerical reduction are in source/hardness/.
* `python3 -B checks.py` reads the opening coordinates and the dashed pairs directly from the TeX files. It exhausts seven-site walks modulo translation and symmetry of the first step. It checks both seven-letter examples, all 97,320 local configurations in the four-lattice loss identity, every binary coloring of short walks through four sites, the two FCC panels used in the comparison and all 2,026 lists containing both types through length ten in the cyclic-cut argument. It also validates the step lists and every contact in the [simple cubic](output/viewers/cubic.html) and [FCC](output/viewers/fcc.html) viewers.
* The PDF check verifies the structure, named internal links, outline destinations, figure numbering and absence of unresolved references or overfull boxes.
* `python3 -B build.py --layout` also uses Poppler's `pdftoppm` to measure the space between the lowest body ink and the nominal one-inch bottom margin. It reports physical PDF page numbers, including the cover and contents, for pages with an extra half inch or more.
* The separate electronic supplement is described in [SUPPLEMENT.md](SUPPLEMENT.md). Appendix E distinguishes formal statements, further arithmetic conditional on the geometry, and independent kernel replays. The supporting code for the original certificates is independent of the typesetting build.

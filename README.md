# Approximability of HP Folding on Four Lattices

**Improved Algorithms and APX-Completeness**

Serafim Batzoglou

Mathematical discovery, proofs and writing with OpenAI Codex using GPT-6.3 Astra. Formal verification in Lean 4. Appendix E details the contributions and the scope of the checks.

[Read the paper](paper/output/pdf/hp-folding.pdf) · [Download the PDF](https://github.com/SerafimBatzoglou/hp-folding/releases/download/v1.0.0/hp-folding.pdf) · [TeX sources](paper/source/main.tex) · [Verification guide](VERIFY.md) · [Release checks](paper/evidence/RELEASE.md) · [Release files](https://github.com/SerafimBatzoglou/hp-folding/releases/tag/v1.0.0)

How many contacts can the five H residues in **HHPHPHH** make? The optimum is 2 on the square grid, 5 on the triangular lattice, 3 on the simple cubic grid and 6 on the face-centered cubic lattice. The cover shows four optimal walks. The two degree-six lattices already disagree on this seven-letter example.

## Results and formal statements

A fold is a self-avoiding walk with free ends. Only nonconsecutive H pairs that are lattice neighbors score. The following guarantees apply to every explicitly given word, including words whose optimum is zero. Each link opens the corresponding Lean proof or specification.

| Lattice | Approximation algorithm | APX-hardness specification | Reduction proof | Excluded fraction |
|---|---|---|---|---|
| Square | [69/200 · Ch. 3](SquareFold/Lean/SquareFold/FinalTheorem.lean) | [§7.3.1](HPSquare/Lean/Validation/Spec.lean) | [Appendix A](HPSquare/Lean/Validation/Solution.lean) | 1 − 2 × 10⁻¹² |
| Triangular | [2/3 · Ch. 4](HP2DTri/Lean/Ratio/Final.lean) | [§7.3.2](HPTriAPX/Lean/HPStatement.lean) | [Appendix B](HPTriAPX/Lean/HPSolution.lean) | 1 − 10⁻¹¹ |
| Simple cubic | [199/500 · Ch. 5](HPCubic/Lean/CubicHP/Verified.lean) | [§7.5](HPAPX/Lean/Review/Statement.lean) | [Appendix C](HPAPX/Lean/Review/Solution.lean) | 1 − 10⁻²² |
| Face-centered cubic | [3/4 · Ch. 6](HP3D/Lean/HP3D/ThreeQuarters.lean) | [§7.6](HPFCCAPX/Lean/Comparator/FCCSpec.lean) | [Appendix D](HPFCCAPX/Lean/Comparator/FCCSolution.lean) | 1 − 10⁻⁸⁷ |

The triangular algorithm also achieves 7S ≥ 5 OPT − 39 on the same fold. All four problems are APX-complete under deterministic many-one PTAS-reductions. Section 2.1 proves membership and §7.7 assembles the reductions. The excluded fractions assume P ≠ NP. Chapter 8 supplies the geometric and reduction estimates on which the [formal arithmetic](GapBounds.lean) depends.

## Where to start

* **Read or rebuild.** The [paper directory](paper) contains the unified manuscript and figures. The [build instructions](paper/BUILD.md) need no Lean installation. Download the [cubic](paper/output/viewers/cubic.html) and [FCC](paper/output/viewers/fcc.html) viewers and open them locally to rotate the folds.
* **Check the examples.** Run the commands below with Python 3.13 from the repository root. No downloads or compiled Lean libraries are needed.
* **Inspect the evidence.** Nanoda checked all four approximation proofs. The four hardness developments have separate Comparator records. Start with [verification and replay](VERIFY.md) for their exact scope, the local dependency paths and the module restoration instructions.
* **Rebuild a formal proof.** Large square and FCC proof files are stored in the [release](https://github.com/SerafimBatzoglou/hp-folding/releases/tag/v1.0.0). Only a full rebuild or the larger data checks need those files. Download just the lattice you need with `python3 restore.py square` or `python3 restore.py fcc`.

~~~sh
python3 -B paper/checks.py
python3 -B records.py --check
python3 -B checks.py
python3 -B gaps.py
python3 -B HP3D/manuscript/check.py
~~~

[Archived supplements](https://github.com/SerafimBatzoglou/hp-folding/releases/download/v1.0.0/hp-folding-supplement.zip) preserve the numbering and original files of the constituent papers. The [crosswalk](paper/SUPPLEMENT.md) maps them to this edition. The [previous paper](https://hexagonmath.org/2612.03615v1) concerns NP-completeness of the triangular and FCC threshold problems.

# Beyond one third for square-lattice HP folding

For every finite HP word the algorithm constructs a self-avoiding walk
on the four-neighbor square lattice with both ends free. Its number of
nonconsecutive H–H contacts is at least **69/200 of the optimum**.
There is no additive loss.

* Read [the paper source](paper/square-hp.tex). The distribution bundle
  also includes the compiled paper in the same directory.
* [The short reduction](DIRECT.md) gives the three ranges of the proof.
  [The verification guide](proof/README.md) maps the supporting lemmas
  and gives the commands for reproducing the computer-assisted checks.
* [S146](SQUARE_345.md) explains why the 21-contact bound resolves the
  last exception to the earlier proof. Other numbered notes and their
  programs record intermediate results. Their running estimates refer to
  the point each note was written.

## Fold the example in Figure 1

Run the following command here with Python 3.10 or later.

~~~sh
python3 direct_fold.py HHPHPHHPPHHPHPHPHHHPPH
~~~

The first number is 10. The list gives a grid point for every letter in
order. For programmatic use the same example is

~~~python
from direct_fold import fold
from strip import score

word = "HHPHPHHPPHHPHPHPHHHPPH"
walk = fold(word)
assert score(word, walk) == 10
~~~

No C++ build or offline verification is required to construct a fold.

## Build the paper

With a LaTeX installation including newtx and latexmk, run

~~~sh
cd paper
latexmk -pdf -halt-on-error square-hp.tex
~~~

Both vector figures are supplied. To regenerate them with ReportLab,
run the following command from the directory containing this README.

~~~sh
PYTHONPATH=. python3 paper/figures.py
~~~

The proof depends on explicit finite computations. The supplement
documents their scope and provides source code, reference outputs and
per-class checksums. The manuscript has not been peer reviewed or
verified by a proof assistant.

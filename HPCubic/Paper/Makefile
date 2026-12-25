# Run from this directory. Keep proof and TeX compilation sequential.
.NOTPARALLEL:
PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE = 1
export LEAN_NUM_THREADS ?= 2
export TMPDIR = $(CURDIR)/tmp
export SOURCE_DATE_EPOCH = 1797811200
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check formal audit tables bundle figures prepare
pdf: prepare
	latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=tmp/pdfs cubic.tex
	! grep -E 'Overfull|undefined references|multiply defined|^! ' tmp/pdfs/cubic.log
	cp tmp/pdfs/cubic.pdf output/pdf/cubic.pdf

prepare:
	mkdir -p tmp/pdfs output/pdf

check: prepare
	$(PYTHON) -B catalogue.py
	$(PYTHON) -B trials.py
	$(PYTHON) -B rows.py
	$(PYTHON) -B routes.py
	$(PYTHON) -B paths.py
	$(PYTHON) -B controls.py
	$(PYTHON) -B folds.py

# Only regenerating the plots needs NumPy. The checked-in plots suffice for pdf.
figures: prepare
	$(PYTHON) -B folds.py --write
	$(PYTHON) -B render.py

formal: prepare
	cd ../Lean && lake build
	$(MAKE) tables audit

tables: prepare
	cd ../Lean && lake env lean -j2 --run ../Paper/Tables.lean > ../Paper/tmp/export.txt
	cmp menu.txt tmp/export.txt
	$(PYTHON) -B catalogue.py

audit: prepare
	cd ../Lean && set -e && for f in ../Paper/PaperProof.lean CheckStatement.lean CheckElastic.lean CheckPacked.lean Audit.lean ; do lake env lean -j2 "$$f" ; done

bundle: check pdf
	$(PYTHON) -B bundle.py

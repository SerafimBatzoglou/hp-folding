#!/bin/sh
# Build from the supplied vector figures. A full TeX Live installation suffices.
set -eu
cd "$(dirname "$0")"
out=output/pdf
tmp=../.scratch/tmp/pdfs
mkdir -p "$tmp" "$out"
export SOURCE_DATE_EPOCH=1797768000 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
    log="$tmp/latex$pass.log"
    pdflatex -interaction=nonstopmode -halt-on-error -file-line-error \
        -output-directory="$tmp" triangular-hp.tex > "$log" 2>&1 || {
        tail -40 "$log" >&2
        exit 1
    }
done
if grep -E 'Warning:|Overfull|Underfull|Missing character:|undefined references' "$tmp/triangular-hp.log"
then
    echo "Review the TeX log before distributing the PDF." >&2
    exit 1
fi
cp "$tmp/triangular-hp.pdf" "$out/triangular-hp.pdf"
echo "Built $out/triangular-hp.pdf"

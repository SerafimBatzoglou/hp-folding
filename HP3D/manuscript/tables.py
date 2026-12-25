"""Export the two printed appendices and the window lookup from the pinned sources.

Run with Python 3.13 in HP3D/manuscript. No external packages are needed.
The LaTeX build uses the committed tables directly.
"""
import ast
import csv
import io
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "Lean" / "HP3D"
sys.path.insert(0, str(HERE.parent))
import window_sheet as sheet

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def write(file, text):
    dest = HERE / file
    if "--check" in sys.argv:
        assert dest.read_text() == text, file
    else:
        dest.write_text(text)
    print(file, len(text.splitlines()), "lines")


def directions():
    source = (LEAN / "CompactScanData.lean").read_text().split("def ray :")[1].split("| _")[0]
    data = []
    for j, val in re.findall(r"\| (\d+) => (0x[0-9a-f]+)", source):
        assert int(j) == len(data) and int(val, 16) < 2**110
        data.append([(int(val, 16) >> (5*i) & 31)-16 for i in range(22)])
    assert len(data) == 74
    assert all(u[0] >= 1 and min(u[15:]) >= 0 for u in data[:67])
    assert data[67:] == [[int(i == j) for i in range(22)] for j in range(15, 22)]
    assert all(2*a == b+c for a,b,c in zip(*(data[i][:15] for i in (3,39,45))))
    out = []
    for start, end in [(0, 33), (33, 67)]:
        out.append(r"\clearpage")
        if start == 0:
            out.append(r"""\section{The 67 scan directions}\label{app:directions}
In each row divide all 22 entries by the positive first entry
to obtain $(r,J_r)$ of Lemma~\ref{lem:cone}. The first block
contains the match rate and eight directional quantities, the
second the six signed differences, and the third the seven
required counts. Positions are numbered from zero. Dots are zeros.
The seven unit vectors for unused counts are omitted.""")
        else:
            out.append(r"""\noindent\textbf{Scan directions, continued.}
The six signed differences are in the order of thresholds one
through six. The last entry is the excess after six. Each displayed
integer is a five-bit digit less sixteen in \src{CompactScanData},
with the first coordinate in the least significant digit.""")
        out.append(r"""\begin{center}\small
\setlength{\tabcolsep}{3.35pt}\renewcommand{\arraystretch}{1.13}
\begin{tabular}{r@{\quad}*{9}{r}@{\qquad}*{6}{r}@{\qquad}*{7}{r}}
\toprule
 &\multicolumn{9}{c}{Common and directional}&
 \multicolumn{6}{c}{Differences}&\multicolumn{7}{c}{Required counts}\\
\midrule""")
        for i in range(start, end):
            cells = [str(v) if v > 0 else "$-1$" if v == -1 else r"\textcolor{gray}{$\cdot$}" for v in data[i]]
            assert min(data[i]) >= -1
            out.append(r"\textcolor{sea}{"+str(i)+"} & " + " & ".join(cells) + r"\\")
            if (i-start)%6 == 5 and i+1 < end:
                out.append(r"\addlinespace[3pt]")
        out.append("\\bottomrule\n\\end{tabular}\n\\end{center}\n")
    write("directions.tex", "\n".join(out))


def polynomial():
    ref = (LEAN / "SheetTable.lean").read_text().split(" := ",1)[1].split("\n\nend")[0]
    terms = [(c, tuple(xs)) for c,xs in ast.literal_eval(ref)]
    assert sorted(terms) == sorted((c,tuple(sorted(xs))) for c,xs in sheet.terms())
    swaps = {sheet.col(i,k): sheet.col(1-i,k) for i in (0,1) for k in sheet.masks()}
    assert len(swaps) == 322 and len(set(terms)) == len(terms) == 346
    def flip(xs):
        return tuple(sorted(swaps[x] for x in xs))
    cells = []
    for c,xs in terms:
        ys = flip(xs)
        assert (c,ys) in terms
        if xs <= ys:
            mark = r"^{*}" if xs == ys else ""
            cells.append("$"+str(c)+mark+"$ & "+",".join(map(str,xs)))
    assert len(cells) == 174
    out = []
    for start in (0, 87):
        out.append(r"\clearpage")
        if start == 0:
            out.append(r"""\section{The signed sheet polynomial}\label{app:sheet}
Each entry $(c,I)$ denotes $c\prod_{i\in I}z_i$ in
\eqref{eq:sheet}. Add a second copy with the two scans exchanged,
except on the two starred entries, which are invariant and occur
only once. The exchange pairs the ranges $24$--$309$ and
$310$--$595$ in order, and likewise $596$--$687$ and $688$--$779$.
Use all factors, including repeats. The complete sum is divided by
eight. Read each column from the top down.""")
        else:
            out.append(r"""\noindent\textbf{Signed sheet polynomial, continued.}
Column numbers refer to \src{WindowBook} through the numbering
of Certificate~\ref{cert:sheet}. The accompanying \texttt{windows.csv}
gives the true columns for each legal seven-symbol string in the
original orientation, before sliding or projection.""")
        out.append(r"""\begin{center}\small
\renewcommand{\arraystretch}{1.15}\setlength{\tabcolsep}{3.5pt}
\begin{tabular}{rl@{\qquad}rl@{\qquad}rl}
\toprule
$c$ & $I$ & $c$ & $I$ & $c$ & $I$\\\midrule""")
        for i in range(29):
            out.append(" & ".join(cells[start+i+29*j] for j in range(3))+r"\\")
            if i in (4, 9, 14, 19, 24):
                out.append(r"\addlinespace[3pt]")
        out.append("\\bottomrule\n\\end{tabular}\n\\end{center}\n")
    write("polynomial.tex", "\n".join(out))
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(["symbol"+str(i) for i in range(7)]+["true_columns"])
    symbols,edges = sheet.coupled_profile.edges()
    assert len(symbols) == 15 and len(edges) == 43
    paths = sheet.windows()
    assert len(set(paths)) == len(paths) == 10267
    for path in paths:
        bits = sheet.raw(path)
        writer.writerow([symbols.index(c) for c in path]+[" ".join(str(i) for i in sorted(swaps) if bits[i])])
    write("windows.csv",buf.getvalue())


if __name__ == "__main__":
    directions()
    polynomial()

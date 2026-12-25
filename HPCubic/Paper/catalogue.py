"""Typeset the complete payment and edit catalogue from the Lean export."""
from pathlib import Path
import sys
from rows import HOME, MASKS, SPECIAL, menu


def mask(m):
    if m in MASKS:
        return MASKS[m]
    assert m.bit_count() == 1
    return str(m.bit_length()-1)


def generate():
    gr, ed, prices = menu()
    out = []
    add = out.append
    add(r"""\clearpage
\section{The full row catalogue}\label{app:catalogue}
This appendix specifies the input to both the tiling algorithm and
the six graph checks. Rows carry the numerical identifiers of their
proofs. The four prices in order are small low, small high, large
low and large high. A pattern is a sequence of sets of interval codes.
A number denotes itself. The star accepts every code. All other sets
are given below.
\begin{center}\small
\begin{tabular}{@{}ll@{\qquad}ll@{\qquad}ll@{}}
\toprule""")
    subsets = [(v,','.join(str(i) for i in range(19) if m>>i&1))
               for m,v in MASKS.items() if v != '*']
    assert len(subsets) == 15
    for i in range(5):
        add(" & ".join(r"\texttt{%s}&\(\{%s\}\)" % subsets[j] for j in (i,i+5,i+10)) + r"\\")
    add(r"""\bottomrule
\end{tabular}
\end{center}
In physical rules 1--8 the codes are literal, including the distinction
between 0 and 10. Here \texttt{S} is 0 or 1, \texttt{L} is any other interval
and \texttt{R} means zero or more \texttt{L}'s followed by one \texttt{S}.
In physical rules numbered 88 or above, replace 10 by 0 before matching.
In compressed rules use the codes as printed, so \texttt{Z} denotes
either a single empty or a block of at least two empties.

\paragraph{Extra rules for the graph only.}
The 67 physical rules with numbers above 8 occur verbatim in the
compressed dictionary. The 18 below complete it. They do not edit the
word directly. Their expansion into physical rules is proved in
\cref{sec:expansion}.
\begin{center}\small
\begin{tabular}{@{}rlrrrr@{}}
\toprule
ID & Pattern & \multicolumn{4}{c}{Prices}\\
\midrule""")
    for k,(reg,m) in gr.items():
        if not reg:
            add(r"%d & \texttt{%s} & %s\\" % (k," ".join(map(mask,m))," & ".join(map(str,prices[k]))))
    add(r"""\bottomrule
\end{tabular}
\end{center}
\paragraph{Reading the physical tables.}
The deletion list contains original zero-based marker offsets.
The entry \(a/b\) assigns \(b\) contacts to offset \(a\).
A plus sign in column \(d\) adds one contact at the last interval's
start. A plus in column \(u\) inserts a dummy two steps after that
start if the last gap exceeds two. A blank means no operation.
The route column identifies the corresponding drawing family in
the electronic appendix. The zero-price ordinary option is implicit.""")
    for part in range(2):
        add(r"""\clearpage
\subsection*{Physical edits, part %d of 2}
\begin{center}
\small\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.085}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}rllrrrrcccc@{}}
\toprule
ID & Pattern & Route & \multicolumn{4}{c}{Prices} & Delete & \(a/b\)& \(d\)& \(u\)\\
\midrule""" % (part+1))
        for i,k in enumerate(sorted(ed)[part*38:(part+1)*38]):
            route,a,b,d,u,n,w,cut = ed[k]
            if k in SPECIAL:
                pat = SPECIAL[k]
                assert n + w == len(pat.split())
            else:
                pat = ' '.join(map(mask,gr[k][1]))
                assert n == len(gr[k][1]) and not w
            if i and i%5 == 0:
                add(r"\addlinespace[3pt]")
            add(" & ".join([str(k),r"\texttt{%s}"%pat,route.replace('_',' '),
                            *map(str, prices[k]),','.join(map(str,cut)),
                            f"{a}/{b}","+" if d else "","+" if u else ""])+r"\\")
        add(r"""\bottomrule
\end{tabular*}
\end{center}""")
    return '\n'.join(out)+'\n'


if __name__ == "__main__":
    data = generate()
    path = HOME/"catalogue.tex"
    if sys.argv[1:] == ["--write"]:
        path.write_text(data)
    elif data != path.read_text():
        raise SystemExit("Catalogue differs from the printed tables")
    else:
        print("All printed masks, prices and edits match menu.txt")

"""Pack all nine MIDDLE_GAP and GAP_PRODUCTS support tables."""
from compact_four_supports import DIR, general_forms, columns, make
import middle_gap as m
import gap_products as g


def inputs():
    return dict(sorted((m.read() | g.read()).items()))


def supports():
    return columns([list(general_forms(band,rows,m.auxiliary,m.ss.MORE,m.CUT,m.CAP))
                    for band,(rows,_,_) in inputs().items()])


def generate(dest=DIR):
    scale, data = supports()
    print("scale",scale)
    dep = "ClearGoal"
    for label, cols in zip("ABCDEFGHI",data,strict=True):
        print(label,len(cols),sum(max(map(abs,c)) for c in cols.values()).bit_length())
        make(label,dep,cols,family="Middle",script="compact_middle_supports",dest=dest)
        dep = "Middle"+label


if __name__ == "__main__":
    generate()

"""Pack both small-G exception support tables."""
from compact_four_supports import DIR, general_forms, columns, make
import lean_exception as m
from lean_exception import inputs


def supports():
    return columns([list(general_forms(band,rows,m.auxiliary,m.ss.MORE,m.CUT,m.CAP,m.tests_at))
                    for band,(rows,_,_) in inputs().items()])


def generate(dest=DIR):
    scale, data = supports()
    print("scale",scale)
    dep = "ClearGoal"
    for label, cols in zip("AB",data,strict=True):
        print(label,len(cols),sum(max(map(abs,c)) for c in cols.values()).bit_length())
        make(label,dep,cols,family="Except",script="compact_exception_supports",dest=dest)
        dep = "Except"+label


if __name__ == "__main__":
    generate()

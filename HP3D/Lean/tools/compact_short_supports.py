"""Pack the two SHORT_SHIFT graph support tables."""
from compact_four_supports import DIR, general_forms, columns, make
import short_shift as s
from short_shift import mg as m


def inputs():
    return m.read(s.FILE,s.BANDS)


def supports():
    return columns([list(general_forms(band,rows,s.auxiliary,m.ss.MORE,m.CUT,m.CAP))
                    for band,(rows,_,_) in inputs().items()])


def generate(dest=DIR):
    scale,data = supports()
    print("scale",scale)
    dep = "SixLower"
    for label,cols in zip("AB",data,strict=True):
        print(label,len(cols),sum(max(map(abs,c)) for c in cols.values()).bit_length())
        make(label,dep,cols,family="Short",script="compact_short_supports",dest=dest)
        dep = "Short"+label


if __name__ == "__main__":
    generate()

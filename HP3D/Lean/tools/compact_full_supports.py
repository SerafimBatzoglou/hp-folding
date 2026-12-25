"""Large-match graph supports for the pair and individual bounds.
Rows in each group are ordered by the upper-triangular pattern pair.
"""
from compact_band_cube import data, pp
from compact_outer import make

CUTS=(0,10,21,35,67)


def first(i):
    return i*(135-i)//2


def emit(k,b,t):
    rows=list(pp.payments(b,t))
    assert len(rows)==2948
    dep="VectorLane"
    for j,(i,h) in enumerate(zip(CUTS,CUTS[1:])):
        name=f"Full{k}G{j}"
        make(name,rows[first(i):first(h)],dep=dep)
        dep=name
    make(f"Full{k}B",rows[2278:],dep=dep)


if __name__=="__main__":
    tables=data()
    for k,b in zip("ACDEFG",pp.zm.BANDS,strict=True):
        if k in "ACDEFG":
            emit(k,b,tables[b][0])

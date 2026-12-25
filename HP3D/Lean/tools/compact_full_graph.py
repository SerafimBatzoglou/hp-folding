"""Emit only the graph rows associated to unordered shifted-coordinate pairs."""
from compact_band_cube import all_cases,gp
from compact_outer import make


def emit(tag,t,key,case):
    n=len(case[0])
    start=7 if n==91 else 9
    rows=list(gp.comparison(key,t,case))
    assert len(rows)==start+n
    make("Full"+tag+"Graph",rows[start:])


if __name__=="__main__":
    for args in all_cases():
        if args[0][0] in "ACDEFG":
            emit(*args)

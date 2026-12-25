"""S133. Enumerate achieved scores and replay the comparison by incident edges."""
from fractions import Fraction
from replay_lift import compare
from replay_retain_counts import load_edges
from concentration import EXTENDED_TARGETS


def verify():
    assert Fraction(9,26)-Fraction(1,529)>=Fraction(21,61)
    assert 61*182>=21*528
    table={}
    for s in range(20,182):
        if 21*(125*s//43)<=61*s:
            continue
        for u in range(61*s//21+1,529):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                assert u not in table
                table[u]=s+1
    assert table==EXTENDED_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32,coarse=load_edges(35))


if __name__=="__main__":
    verify()

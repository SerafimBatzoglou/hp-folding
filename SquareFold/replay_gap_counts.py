"""S135. Enumerate achieved scores and replay the comparison by incident edges."""
from fractions import Fraction
from replay_lift import compare
from replay_retain_counts import load_edges
from concentration import GAP_TARGETS


def verify():
    assert Fraction(9,26)-Fraction(1,619)>=Fraction(41,119)
    assert 119*213>=41*618
    table={}
    for s in range(20,213):
        if 41*(90*s//31)<=119*s:
            continue
        for u in range(119*s//41+1,619):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                assert u not in table
                table[u]=s+1
    assert table==GAP_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32,coarse=load_edges(42))


if __name__=="__main__":
    verify()

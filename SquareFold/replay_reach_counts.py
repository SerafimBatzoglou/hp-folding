"""S136. Enumerate achieved scores and replay the comparison by incident edges."""
from fractions import Fraction
from replay_lift import compare
from replay_retain_counts import load_edges
from concentration import REACH_TARGETS


def verify():
    assert Fraction(9,26)-Fraction(1,642)>=Fraction(51,148)
    assert 148*221>=51*641
    table={}
    for s in range(20,221):
        if 51*(119*s//41)<=148*s:
            continue
        for u in range(148*s//51+1,642):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                assert u not in table
                table[u]=s+1
    assert table==REACH_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32,coarse=load_edges(42))


if __name__=="__main__":
    verify()

"""S131. Enumerate possible scores, then run the independent edge comparison."""
from fractions import Fraction
from concentration import TWELVE_TARGETS
from replay_lift import compare


def verify():
    assert Fraction(9,26)-Fraction(1,416)>=Fraction(11,32)
    assert 32*143>=11*415
    table = {}
    for s in range(20,143):
        if 11*(67*s//23)<=32*s:
            continue
        for u in range(32*s//11+1,416):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                table[u]=s+1
    assert table==TWELVE_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32)


if __name__=="__main__":
    verify()

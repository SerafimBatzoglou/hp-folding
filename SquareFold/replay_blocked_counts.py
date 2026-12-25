"""S130. Enumerate possible scores, then run the independent edge comparison."""
from fractions import Fraction
from concentration import BLOCKED_TARGETS
from replay_lift import compare


def verify():
    assert Fraction(9,26)-Fraction(1,349)>=Fraction(23,67)
    assert 67*120>=23*348
    table = {}
    for s in range(20,120):
        if 23*(35*s//12)<=67*s:
            continue
        for u in range(67*s//23+1,349):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                table[u]=s+1
    assert table==BLOCKED_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32)


if __name__=="__main__":
    verify()

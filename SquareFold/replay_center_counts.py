"""S128. Edge-count verification with a separate capacity calculation."""
from fractions import Fraction
from concentration import CENTER_TARGETS
from replay_lift import compare


def verify():
    assert Fraction(9,26)-Fraction(1,272)>=Fraction(25,73)
    assert 73*94>=25*271
    table = {}
    for s in range(20,94):
        if 25*(38*s//13)<=73*s:
            continue
        for u in range(73*s//25+1,272):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                table[u]=s+1
    assert table==CENTER_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=28)


if __name__=="__main__":
    verify()

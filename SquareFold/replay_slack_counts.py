"""S129. Search by attained score and regenerate the comparison edge first."""
from fractions import Fraction
from concentration import SLACK_TARGETS
from replay_lift import compare


def verify():
    assert Fraction(9,26)-Fraction(1,304)>=Fraction(12,35)
    assert 35*104>=12*303
    table = {}
    for s in range(20,104):
        if 12*(73*s//25)<=35*s:
            continue
        for u in range(35*s//12+1,304):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                table[u]=s+1
    assert table==SLACK_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=28)


if __name__=="__main__":
    verify()

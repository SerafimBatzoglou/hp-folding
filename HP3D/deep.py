"""Stage 24. Fold a second strip with twenty additional deep rows."""
from fold import score
from paired import solve as previous
from relay import relay


def solve(s):
    best=previous(s)
    if s.count('H')>=141:
        return max([best,relay(s,True)],key=lambda w:score(s,w))
    return best


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

"""Stage 15. Use an extra target with a compressed 22-flag certificate."""
from charged import solve as stage14
from fold import score
from two_ends import two_ends

TARGET=(140,-21,40,21)


def solve(s):
    return max([stage14(s),two_ends(s,TARGET)],key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

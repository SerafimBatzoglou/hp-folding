"""Fold a relabeled word, then score the unchanged walk on the true word."""
from math import isqrt
from fold import score
from charged import parameters
from thick import thick,solve as previous


def mask(s):
    core=s.strip('P')
    if not core:
        return s
    start=s.index('H')
    letters=list(s)
    for i in range(1,len(core)-1):
        if core[i-1:i+2]=='PHP':
            letters[start+i]='P'
    return ''.join(letters)


def width(h,g,r):
    # ceil(sqrt(11*(h-g+3*r+2)/25)), with a minimum of four
    return max(4,1+isqrt((11*(h-g+3*r+2)-1)//25))


def margin(s):
    """Numerator and positive denominator of a lower bound on 4S - 3 OPT."""
    h,g,r,l=parameters(s)
    w=width(h,g,r)
    return w*(8*h-62*g+5*r+9*l-200*w-268)-88*(h-g+3*r+2),4*w


def islands(s):
    h,g,r,_=parameters(s)
    return thick(mask(s),width(h,g,r))


def solve(s):
    return max([previous(s),islands(s)],key=lambda walk:score(s,walk))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

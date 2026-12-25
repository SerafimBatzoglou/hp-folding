"""Stage 23. Four two-ended candidates and a short terminal repair."""
from fold import score
from two_ends import side,cap,two_ends
from relay import solve as previous

# (A,B,C,D), additive loss. S >= (A*h+B*g-D*r)/C - loss.
JOBS=(((330,-2,100,0),48),((335,0,100,50),53),
      ((337,-18,100,0),56),((352,-52,100,46),68))


def finish(t,z,internal):
    if t!=25 or any(internal):
        return cap(t,z)
    # No polar detour inside the final 25 H's. Use one non-bare side.
    low,_=side(3 if z%2 else 1,0,z,False)
    high,_=side(0,0,z,True)
    middle,_=cap(25-len(low)-len(high),z+1)
    return low+middle+high[::-1],[None]*24


def solve(s):
    best=previous(s)
    if s.count('H')<26:
        return best
    return max([best]+[two_ends(s,t,finish) for t,_ in JOBS],key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

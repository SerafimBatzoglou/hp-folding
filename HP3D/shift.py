"""Stage 26. Allow shifted bars and a different connector with one internal gap."""
from functools import cache
from deep import solve as previous
from fold import score,wide
from paired import JOBS,finish
from two_ends import cap,invert,reverse,side,two_ends,vertical


def bars(s,start):
    # Discarding the extra H's leaves any leading P tail in the actual walk.
    return wide('H'*start+s,lambda *_:'XYZ')[start:]


@cache
def start_index(h):
    assert 12<=h<=23
    s='H'*h
    return max(range(12),key=lambda i:score(s,bars(s,i)))


def connector(t,z,internal):
    if t!=25 or sum(m>0 for m in internal)!=1:
        return finish(t,z,internal)
    extra=3 if z%2 else 1
    # The larger side uses five sites at odd levels, four at even.
    on_right=any(internal[:4 if z%2 else 3])
    def flank(right):
        j=extra if right==on_right else 0
        flags=internal[::-1] if right else internal
        word=0 if j else int(flags[0]>0)+2*int(flags[1]>0)
        return side(j,word,z,right)
    low,a=flank(False)
    high,b=invert(*flank(True))
    middle,c=cap(t-len(low)-len(high),z+1)
    d=-1 if z%2 else 1
    return (low+middle+high,
            a+[vertical(low[-1],d)]+c+[reverse(vertical(high[0],d))]+b)


def solve(s):
    h=s.count('H')
    best=previous(s)
    if not h:
        return best
    candidates=[best,bars(s,start_index(12+h%12))]
    if h>=26:
        candidates.append(two_ends(s,JOBS[0][0],connector))
    return max(candidates,key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

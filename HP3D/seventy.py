"""Stage 34. Two-ended plans using the stage 33 switch catalogue."""
from functools import cache
from fold import score
from reserve import construct
from switches import choose,menu,solve as previous

# Stage 31 policy index (fixing the reserve and cap), new support.
SUPPORTS=((1,(336,0,52)),(2,(353,-52,50)),(3,(342,-12,34)))


@cache
def rows(x,n):
    return [(j,k) for j,k in menu(x) if j<n]


def route(j,x,internal):
    return choose(j,x,sum(1<<i for i,g in enumerate(internal) if g>=2))


def candidate(s,i,record=None):
    job,weights=SUPPORTS[i]
    return construct(s,job,record,weights,rows,route)


def solve(s):
    w=previous(s)
    h=s.count('H')
    for i in range(3):
        if h>=(30 if i==2 else 26):
            w=max([w,candidate(s,i)],key=lambda path:score(s,path))
    return w


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

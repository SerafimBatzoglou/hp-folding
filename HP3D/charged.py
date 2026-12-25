"""Stage 14. Reward separate groups of positive gaps, and shorten the last sheet."""
from fold import score,split
from special import sheet
from two_ends import solve as previous,two_ends

TARGETS=((3450,-518,1000,517),(330,0,100,50))


def parameters(s):
    _,gaps,_=split(s)
    g=sum(t>0 for t in gaps)
    r=sum(t>0 and (i==0 or gaps[i-1]==0) for i,t in enumerate(gaps))
    long=sum(t>=2 for t in gaps)
    return s.count('H'),g,r,long


def solve(s):
    candidates=[previous(s),sheet(s,balanced=True),sheet(s[::-1],balanced=True)[::-1]]
    candidates.extend(two_ends(s,t) for t in TARGETS)
    return max(candidates,key=lambda w:score(s,w))


if __name__=='__main__':
    import sys
    s=sys.argv[1]
    w=solve(s)
    print(score(s,w),w)

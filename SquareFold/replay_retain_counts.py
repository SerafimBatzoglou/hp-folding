"""S132. Enumerate possible achieved scores and check by edge types."""
from fractions import Fraction
from functools import lru_cache
from subprocess import check_output
from concentration import RETAIN_TARGETS
from replay_inner_counts import collect, profiles, count
from replay_lift import compare


def load_edges(limit=34):
    raw={}
    total=0
    for line in check_output([".scratch/coarse_edges",str(limit)],text=True).splitlines():
        q,n,*data=map(int,line.split())
        assert q==len(raw) and len(data)%3==0
        raw[q]={(data[i],data[i+1]):data[i+2] for i in range(0,len(data),3)}
        if q<=14:
            old=count["profiles"]
            collect(q,both=True)
            assert n==count["profiles"]-old and profiles[q]==raw[q]
        total+=n
    assert len(raw)==limit+1
    print("edge profiles",total,flush=True)

    @lru_cache(None)
    def available(q,x,budget):
        if 7*q*q>16*(budget+2*q):
            return -1
        if q not in raw:
            return q
        return max((p for (d,p),g in raw[q].items() if d<=x and g<=budget),default=-1)
    return available


def verify():
    assert Fraction(9,26)-Fraction(1,465)>=Fraction(43,125)
    assert 125*160>=43*464
    table = {}
    for s in range(20,160):
        if 43*(32*s//11)<=125*s:
            continue
        for u in range(125*s//43+1,465):
            if 9*u<=26*(s+1) and 34622*u<=100000*s+105332:
                assert u not in table
                table[u]=s+1
    assert table==RETAIN_TARGETS
    requests=[((u-1)//2,u//2,table[u]) for u in sorted(table,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests,limit=32,coarse=load_edges())


if __name__=="__main__":
    verify()

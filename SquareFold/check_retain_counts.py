"""S132. Generate the requests for 43/125 and check the unit comparison."""
from subprocess import check_output
from check_lift import compare
from check_inner_counts import table
from concentration import RETAIN_TARGETS


def tables(limit=34):
    rows=[]
    profiles=0
    for line in check_output([".scratch/coarse_units",str(limit)],text=True).splitlines():
        q,count,*data=map(int,line.split())
        assert q==len(rows) and len(data)==(q+1)**2
        tab=[data[i:i+q+1][::-1] for i in range(0,len(data),q+1)]
        if q<=14:
            assert (tab,count)==table(q,both=True)
        profiles+=count
        rows.append(tab)
    assert len(rows)==limit+1
    print("coarse profiles",profiles,flush=True)
    return rows


def verify():
    assert 125*(34622*480-105332)>=43*100000*480
    requests={}
    scores=set()
    for U in range(54,480):
        old=max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 125*max(old,(11*v+31)//32)<43*v:
                requests[U]=(43*v+124)//125
                scores.add(v)
    assert requests==RETAIN_TARGETS
    assert all(125*t>=43*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=32,coarse=tables())


if __name__=="__main__":
    verify()

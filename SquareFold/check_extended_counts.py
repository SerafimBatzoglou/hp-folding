"""S133. Test potential optima and check all required scores by marked units."""
from check_lift import compare
from check_retain_counts import tables
from concentration import EXTENDED_TARGETS


def verify():
    assert 61*(34622*550-105332)>=21*100000*550
    requests={}
    scores=set()
    for U in range(54,550):
        old=max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 61*max(old,(43*v+124)//125)<21*v:
                requests[U]=(21*v+60)//61
                scores.add(v)
    assert requests==EXTENDED_TARGETS
    assert all(61*t>=21*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               and 24<=(U-1)//2<320 for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=32,coarse=tables(35))


if __name__=="__main__":
    verify()

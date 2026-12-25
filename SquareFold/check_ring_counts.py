"""S134. Test potential optima and check all required scores by marked units."""
from check_lift import compare
from check_retain_counts import tables
from concentration import RING_TARGETS


def verify():
    assert 90*(34622*600-105332)>=31*100000*600
    requests={}
    scores=set()
    for U in range(54,600):
        old=max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 90*max(old,(21*v+60)//61)<31*v:
                requests[U]=(31*v+89)//90
                scores.add(v)
    assert requests==RING_TARGETS
    assert all(90*t>=31*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               and 24<=(U-1)//2<320 for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=32,coarse=tables(42))


if __name__=="__main__":
    verify()

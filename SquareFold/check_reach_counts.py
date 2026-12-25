"""S136. Test potential optima and check all required scores by marked units."""
from check_lift import compare
from check_retain_counts import tables
from concentration import REACH_TARGETS


def verify():
    assert 148*(34622*650-105332)>=51*100000*650
    requests={}
    scores=set()
    for U in range(54,650):
        old=max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 148*max(old,(41*v+118)//119)<51*v:
                requests[U]=(51*v+147)//148
                scores.add(v)
    assert requests==REACH_TARGETS
    assert all(148*t>=51*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               and 24<=(U-1)//2<320 for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=32,coarse=tables(42))


if __name__=="__main__":
    verify()

"""S140. Reduce optima of 116 or more to the requests for 69/200."""
from check_lift import compare
from check_retain_counts import tables
from concentration import EXCEPT_TARGETS


def verify():
    assert 200*(34813*512-160000)>=69*100000*512
    requests={}
    scores=set()
    for U in range(116,512):
        old=max((9*U-1)//26,(34622*U-105332+99999)//100000,
                (34813*U-160000+99999)//100000)
        for v in range(116,U+1):
            if 200*max(old,(10*v+28)//29)<69*v:
                requests[U]=(69*v+199)//200
                scores.add(v)
    assert requests==EXCEPT_TARGETS
    assert all(200*t>=69*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               and 24<=(U-1)//2<320 for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=42,coarse=tables(42),retighten=True)


if __name__=="__main__":
    verify()

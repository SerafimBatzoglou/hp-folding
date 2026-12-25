"""S137. Use possible optimal scores and the tighter incidence budget."""
from check_lift import compare
from check_retain_counts import tables
from concentration import BUDGET_TARGETS


def verify():
    assert 29*(34813*485-160000)>=10*100000*485
    requests={}
    scores=set()
    for U in range(54,485):
        old=max(20,(9*U-1)//26,(34622*U-105332+99999)//100000,
                (34813*U-160000+99999)//100000)
        for v in range(54,U+1):
            if 29*max(old,(51*v+147)//148)<10*v:
                requests[U]=(10*v+28)//29
                scores.add(v)
    assert requests==BUDGET_TARGETS
    assert all(29*t>=10*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               and 24<=(U-1)//2<320 for U,t in requests.items())
    print("possible optima",sorted(scores),"requests",requests,flush=True)
    compare(requests,limit=32,coarse=tables(42),retighten=True)


if __name__=="__main__":
    verify()

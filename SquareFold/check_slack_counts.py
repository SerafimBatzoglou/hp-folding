"""S129. Deduce the 12/35 requests from the optimum and check unit counts."""
from check_lift import compare
from concentration import SLACK_TARGETS


def verify():
    assert 35*(34622*320-105332)>=12*100000*320
    targets = {}
    scores = set()
    for U in range(54,320):
        old = max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 35*max(old,(25*v+72)//73)<12*v:
                scores.add(v)
                targets[U]=(12*v+34)//35
    assert targets==SLACK_TARGETS
    assert all(35*t>=12*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in targets.items())
    print("possible optima",sorted(scores),"requests",targets,flush=True)
    compare(targets,limit=28)


if __name__=="__main__":
    verify()

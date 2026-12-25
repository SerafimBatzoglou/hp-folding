"""S128. Unit-count comparison for the 25/73 guarantee."""
from check_lift import compare
from concentration import CENTER_TARGETS


def verify():
    assert 73*(34622*300-105332)>=25*100000*300
    targets = {}
    scores = set()
    for U in range(54,300):
        W = max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 73*max(W,(13*v+37)//38)<25*v:
                scores.add(v)
                targets[U]=(25*v+72)//73
    assert targets==CENTER_TARGETS
    assert all(73*t>=25*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in targets.items())
    print("possible optima",sorted(scores),"requests",targets,flush=True)
    compare(targets,limit=28)


if __name__=="__main__":
    verify()

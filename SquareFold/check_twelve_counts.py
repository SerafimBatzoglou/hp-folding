"""S131. Generate the requests for 11/32 and run the unit calculations."""
from check_lift import compare
from concentration import TWELVE_TARGETS


def verify():
    assert 32*(34622*430-105332)>=11*100000*430
    targets = {}
    scores = set()
    for U in range(54,430):
        old = max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 32*max(old,(23*v+66)//67)<11*v:
                scores.add(v)
                targets[U]=(11*v+31)//32
    assert targets==TWELVE_TARGETS
    assert (9*67-1)//26==23 and 32*23>=11*66
    assert all(32*t>=11*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in targets.items())
    print("possible optima",sorted(scores),"requests",targets,flush=True)
    compare(targets,limit=32)


if __name__=="__main__":
    verify()

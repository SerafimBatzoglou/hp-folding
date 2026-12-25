"""S130. Generate the requests for 23/67 and run the unit calculations."""
from check_lift import compare
from concentration import BLOCKED_TARGETS


def verify():
    assert 67*(34622*360-105332)>=23*100000*360
    targets = {}
    scores = set()
    for U in range(54,360):
        old = max(20,(9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 67*max(old,(12*v+34)//35)<23*v:
                scores.add(v)
                targets[U]=(23*v+66)//67
    assert targets==BLOCKED_TARGETS
    assert all(67*t>=23*U and 26*t>=9*U and 100000*(t-1)>=34622*U-105332
               for U,t in targets.items())
    print("possible optima",sorted(scores),"requests",targets,flush=True)
    compare(targets,limit=32)


if __name__=="__main__":
    verify()

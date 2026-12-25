"""S113. Prove the 15/44 comparison by the S107 inventory test with S108 run limits."""
from concentration import TARGETS
from check_concentration import check
from check_five import stats


def verify():
    assert 44*(34622*200-105332)>=15*100000*200
    targets = {}
    scores = set()
    for U in range(54,200):
        ordinary = max((9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 44*max(ordinary,20,(17*v+49)//50)<15*v:
                scores.add(v)
                targets[U] = (15*v+43)//44
    assert targets==TARGETS and all(44*t>=15*U for U,t in targets.items())
    print("scores",sorted(scores),"requests",targets,flush=True)
    check(targets)
    print("directional records",stats["long profiles"])


if __name__=="__main__":
    verify()

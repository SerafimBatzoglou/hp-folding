"""S127. Prove 13/38 using the S109 unit-count comparisons."""
from functools import lru_cache
from subprocess import PIPE, Popen
from check_slots import check, profiles
from concentration import LIFT


def verify():
    assert 38*(34622*260-105332)>=13*100000*260
    targets = {}
    scores = set()
    for U in range(54,260):
        ordinary = max((9*U-1)//26,(34622*U-105332+99999)//100000)
        for v in range(54,U+1):
            if 38*max(ordinary,20,(15*v+43)//44)<13*v:
                scores.add(v)
                targets[U] = (13*v+37)//38
    assert targets==LIFT and all(38*t>=13*U for U,t in targets.items())
    assert all(26*t>=9*U and 100000*(t-1)>=34622*U-105332 for U,t in targets.items())
    print("optima",sorted(scores),"requests",targets,flush=True)
    compare(targets)


def compare(targets,limit=24,*,coarse=None,retighten=False,selected=None,direct=False):
    tested = max_q = matched = 0
    with Popen([".scratch/lift_units"],stdin=PIPE,stdout=PIPE,text=True) as process:
        @lru_cache(None)
        def lookup(q,x,k,y):
            nonlocal tested,max_q,matched
            assert 0<=q<=limit
            print(q,x,k,y,file=process.stdin,flush=True)
            count,*data = map(int,process.stdout.readline().split())
            assert count>0 and data and len(data)%4==0
            result = sorted(zip(*[iter(data)]*4))
            if q<=7:
                assert result==profiles(q,x,k,y)
                matched += 1
            tested += count
            max_q = max(max_q,q)
            return result
        check(targets=targets,lookup=lookup,coarse=coarse,direct=direct,retighten=retighten,selected=selected)
        process.stdin.close()
        assert process.wait()==0
    print("keys, max q, profiles, original comparisons",lookup.cache_info().currsize,max_q,tested,matched)


if __name__=="__main__":
    verify()

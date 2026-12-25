"""S127. Recover requests from possible achieved scores and replay edge first."""
from fractions import Fraction
from subprocess import PIPE, Popen
from concentration import LIFT
from replay_slots import directions, replay


def verify():
    # For U>=247 the first ordinary lower bound suffices.
    assert Fraction(9,26)-Fraction(1,247)>=Fraction(13,38)
    assert 38*85>=13*246
    need = {}
    for v in range(20,85):
        max_opt = 44*v//15
        if 13*max_opt<=38*v:
            continue
        for U in range(38*v//13+1,247):
            if 9*U>26*(v+1) or 34622*U>100000*v+105332:
                continue
            need[U] = v+1
    assert need==LIFT
    requests = [((u-1)//2,u//2,need[u]) for u in sorted(need,reverse=True)]
    print("selected counts and requests",requests,flush=True)
    compare(requests)


def compare(requests,limit=24,*,coarse=None,retighten=False,direct=False):
    cache = {}
    checked = compared = 0
    with Popen([".scratch/lift_edges"],stdin=PIPE,stdout=PIPE,text=True) as proc:
        def lookup(*key):
            nonlocal checked,compared
            if key not in cache:
                assert 0<=key[0]<=limit
                print(*key,file=proc.stdin,flush=True)
                row = list(map(int,proc.stdout.readline().split()))
                assert len(row)>1 and len(row)%4==1 and row[0]>0
                values = sorted(tuple(row[i:i+4]) for i in range(1,len(row),4))
                if key[0]<=7:
                    assert directions(*key)==values
                    compared += 1
                cache[key] = values
                checked += row[0]
            return cache[key]
        replay(requests=requests,lookup=lookup,coarse=coarse,direct=direct,retighten=retighten)
        proc.stdin.close()
        assert proc.wait()==0
    print("keys, max q, profiles, original comparisons",len(cache),max(cache)[0],checked,compared)


if __name__=="__main__":
    verify()

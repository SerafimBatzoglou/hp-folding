"""S131. Check both replacement sizes, the cycle at 67 and solver selection."""
from random import Random
from audit_blocked import exercise
from audit_concentration import C,check_walk
from audit_open_cycle import reference,h
from audit_lift import audit
from concentration import TWELVE_TARGETS,improve
from open_cycle import candidate,units
from solve import best
from sparse import ceiling


def examples(rng):
    for w in ("XXXXXXYYYYYYYYYYYXXXXXXYYXXYY","XXXXXXXYYYYXXXXXXXYYYYYYYYYYY",
              "XXXXXXXXXXXYYYYYYYXXXYYYYYYYY"):
        for j in range(24):
            exercise(w,rng,j,12,0,28)
    assert C["need 2"] and C["need 1"]
    print("twelve pairs",dict(C),flush=True)
    for w in ("XXXXXYYYYYYYYYYYYXXXXXYXYXYXYXXY","XXXXXXYXYXYXYXYXXXXXYYYYYYYYYYYY"):
        for j in range(24):
            exercise(w,rng,j,13,4,27)
    print("including four singletons",dict(C),flush=True)


def cycles(rng):
    m=33
    full=0
    for half in (33,34,36,43,51,67,96,158):
        for _ in range(1 if half==m else 15):
            n=2*half
            even={0,*rng.sample(range(2,n,2),m-1)}
            odd={n-1,*rng.sample(range(1,n-1,2),m-1)}
            word="".join("H" if i in even|odd else "P" for i in range(n))
            assert ceiling(word)==67
            walk=candidate(word)
            v=check_walk(word,walk)
            assert sum(abs(a-b) for a,b in zip(walk[0],walk[-1]))==1
            if half==m:
                assert v==32
            else:
                sizes=[]
                for sites in (even,odd):
                    for direction in (1,-1):
                        z=reference(sites,n,direction)
                        assert set(units(sites,n,direction))==z
                    sizes.append(len(z))
                a,b=sorted(sizes,reverse=True)
                u=sum(word[i]==word[i+1]=="H" for i in range(n-1))
                p=max(0,u+1-2*(m-a))
                rhs=m*m+2*a*b-a-b-2*(u+1)+h(p//2,m-a)+h((p+1)//2,m-a)
                assert 2*(a+b)*(v-1)>=rhs
            direct=improve(word,[(i,0) for i in range(n)])
            assert check_walk(word,direct)>=24
            C["cycle inputs"]+=1
            if full<half:
                full=half
                for variant in (word,"P"+word,word+"P","P"+word+"P"):
                    assert ceiling(variant)==66+int(variant==word)
                    assert check_walk(variant,best(variant))>=23+int(variant==word)
                    C["end variants"]+=1
    print("cycle checks",dict(C),flush=True)


if __name__=="__main__":
    rng=Random(131)
    examples(rng)
    cycles(rng)
    audit(TWELVE_TARGETS,(11,32),131,tuple(TWELVE_TARGETS),(67,68,69,99,101))

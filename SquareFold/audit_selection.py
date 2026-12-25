"""Separate count checks and adverse placements of a single omitted H."""

from collections import Counter
from itertools import product
from random import Random

from audit_round_up import independent
from check_joined import recount
from check_selection import ok
from hook_pairs import fold
from selection import guaranteed, half_weight, optimize
from sparse import ceiling


def arithmetic():
    cases = 0
    for x in range(1,151):
        prev = 0
        for y in range(1,201):
            m = min(x,y)
            g = guaranteed(x,y)
            assert g>=prev and 4*g>3*m
            if x<y:
                assert 4*g>3*(x+1)
            if x==y and m>=3:
                assert g >= (6*m+13)//8
            if x!=y:
                assert g >= min(y,(6*m+13)//8)
            for s in range(y//2+1):
                if y>=2:
                    assert half_weight(x,y,s)>=half_weight(x,y-1,max(s-1,0))
                cases += 1
            prev = g
    print("count triples",cases,flush=True)
    tested = 0
    for n in range(2,11):
        for w in map("".join,product("XLS",repeat=n)):
            x, s = w.count("X"), w.count("S")
            y = 2*s+w.count("L")
            if not x*y:
                continue
            h,_ = independent(w)
            assert h>=half_weight(x,y,s)
            assert (h+1)//2 >= guaranteed(x,y)
            tested += 1
    print("independent matching optima",tested,flush=True)


def instance(m,side,kind,rng):
    # X at 0, Y at n-1. For kind 0 remove X at 0, with a Y at 1.
    # For kind 1 remove final Y, with a penultimate X.
    # Otherwise drop a randomly added H of parity side inside the word.
    if kind<2:
        side=kind
    x,y=m-(side==0),m-(side==1)
    start,end=("YX"[kind] if kind<2 else "X"),("YX"[kind] if kind<2 else "Y")
    inner = list("X"*(x-(start=="X")-(end=="X"))+
                 "Y"*(y-(start=="Y")-(end=="Y")))
    rng.shuffle(inner)
    colors=start+"".join(inner)+end
    short = {j for j in range(1,len(colors)-2) if
             colors[j-1:j+3]=="YXXY" and rng.randrange(2)}
    sites=[int(start=="Y")]
    for i,(a,b) in enumerate(zip(colors,colors[1:])):
        gap = (2 if i in short else 4) if a==b=="X" else (
            rng.choice([2,2,4,6]) if a==b else
            (5 if i+1 in short or i-1 in short else 3))
        sites.append(sites[-1]+gap)
    n=sites[-1]+1+int(end=="X")
    if kind<2:
        removed=0 if kind==0 else n-1
    else:
        removed=rng.choice(sorted(set(range(side,n,2))-set(sites)))
    assert n%2==0 and ok(sites,0,n+4)
    full=set(sites+[removed])
    w="".join("H" if i in full else "P" for i in range(n))
    assert w[0]==w[-1]=="H"
    assert w[::2].count("H")==w[1::2].count("H")==m
    return w, sites


def physical():
    rng = Random(614211)
    c=Counter()
    for i in range(480):
        m=4*rng.randrange(1,8)+rng.choice([0,1,1,1,2,3])
        w,h=instance(m,i%2,i%5,rng)
        if i%3==0:
            w=w[::-1]
            h=[len(w)-1-j for j in h[::-1]]
        assert ok(h,int(i%3==0),len(w)+4)
        total=[j for j,t in enumerate(w) if t=="H"]
        v,keep,p,seam=optimize(w)
        assert 8*v>=3*ceiling(w),(w,h,v)
        contacts=recount(w,fold(w,keep,p,seam))
        assert len(contacts)>=v
        c["walks"]+=1
        c["outside full S65"]+=not any(ok(total,q,len(w)+4) for q in range(2))
        c["HH by an end"]+=w[1]=="H" or w[-2]=="H"
        c["two omitted"]+=len(keep)==len(total)-2
        c["unpadded witnesses"]+=seam
    print(c)


if __name__=="__main__":
    arithmetic()
    physical()

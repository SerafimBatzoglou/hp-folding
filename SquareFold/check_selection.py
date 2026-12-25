"""Cross-check every count in the selection program against literal subsets."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from selection import frontier, guaranteed, improve, optimize


def ok(h,p,n,clusters=False):
    # Decompose cyclically at each Y. Count X's and check actual gap lists.
    ys = [i for i in h if i%2!=p]
    if not ys or len(ys)==len(h) or h[0]+n-h[-1]<3:
        return False
    if any(b-a<2 for a,b in zip(h,h[1:])):
        return False
    ext = h+[i+n for i in h]
    exceptions = 0
    def odd(i, step):
        size = 1
        while (i+size*step)%n in ys:
            size+=1
        return size%2
    for a,b in zip(ys,ys[1:]+[ys[0]+n]):
        xx = [i for i in ext if a<i<b]
        if any(j-i<4 for i,j in zip(xx,xx[1:])):
            if len(xx)!=2:
                return False
            if max(xx[0]-a,b-xx[1])==3:
                if not clusters:
                    return False
                exceptions += odd(a,-2) + odd(b,2)
    return exceptions <= 1


def literal(w,p,joined):
    n = len(w)
    if joined and (n<4 or n%2 or w[0]+w[-1]!="HH"):
        return {}
    if not joined:
        n+=4+n%2
    sites = [i for i,a in enumerate(w) if a=="H"]
    out = {}
    for subset in range(1,1<<len(sites)):
        h = [i for j,i in enumerate(sites) if (subset>>j)&1]
        if ok(h,p,n,True):
            x = sum(i%2==p for i in h)
            out[x] = max(out.get(x,0),len(h)-x)
    return out


def check(w,c):
    best = 0
    for p in range(2):
        for seam in range(2):
            row = frontier(w,p,seam)
            ref = literal(w,p,seam)
            assert {x:y for x,(y,tr) in row.items()}==ref,(w,p,seam,row,ref)
            n = len(w) if seam else len(w)+4+len(w)%2
            for x,(y,tr) in row.items():
                h = []
                while tr is not None:
                    i,tr = tr
                    h.append(i)
                h.reverse()
                assert all(w[i]=="H" for i in h)
                assert len(h)==x+y and sum(i%2==p for i in h)==x and ok(h,p,n,True)
                best = max(best, guaranteed(x,y)+seam)
                c["traces"] += 1
            c["tables"] += 1
    v,h,p,seam = optimize(w)
    assert best==v
    if v:
        straight = [(i,0) for i in range(len(w))]
        contacts = recount(w,improve(w,straight))
        assert len(contacts)>=v
        if seam:
            assert (0,len(w)-1) in contacts
            c["seam winners"] += 1
        c["optimizer walks"] += 1
        c["omit both parities"] += all(any(w[i]=="H" and i not in h
                                           for i in range(q,len(w),2)) for q in (0,1))
    c["words"] += 1


def main():
    c=Counter()
    for n in range(11):
        for z in product("HP",repeat=n):
            check("".join(z),c)
    print(c,flush=True)
    rng=Random(221739)
    for _ in range(500):
        n=2*rng.randrange(12,44)
        h={0,n-1}|set(rng.sample(range(1,n-1),rng.randint(4,10)))
        check("".join("H" if i in h else "P" for i in range(n)),c)
    print(c)


if __name__=="__main__":
    main()

"""Physical applications of the extension lemma and independent arithmetic."""

from collections import Counter
from random import Random

from carry import select, fold as center_fold
from check_joined import recount
from multiple import counts as many
from priced import retain, units, fold as priced_fold
from sparse import ceiling
from stretch import counts, bounds, stretch


def physical(t,q,r,centers,rng,c):
    # A physical X, followed by two Y's, gives XXYY or XS in token space.
    labels = ("X"*t + "XYY"*t + "X"*q + "XYY"*t)*r
    x,y = labels.count("X"),labels.count("Y")
    assert y==4*t*r and x==(3*t+q)*r
    extras = set(rng.sample([i for i in range(1,len(labels))
                             if labels[i-1:i+1]=="YY"],y-x))
    h = [0]
    add = []
    short = False
    for i in range(1,len(labels)):
        pair = labels[i-1:i+1]
        if pair=="XX":
            if centers:
                d = rng.choice([6,8,12] if short else [2,2,6,8])
            else:
                d = rng.choice([4,4,6,8])
            short = d==2 or d==6 and short
            c["short X"] += d==2
        elif pair=="YY":
            d = (rng.choice([2,4,6] if i in extras else [2,4,6,14,28])
                 if centers else 2)
            if i in extras:
                add.append(h[-1]+(1 if d<=4 else 3))
        else:
            d = 7+2*rng.randint(0,3)
            short = False
        h.append(h[-1]+d)
    sites = set(h+add)
    w = "".join("H" if i in sites else "P" for i in range(h[-1]+1))
    assert len(sites)==2*y and ceiling(w)==2*y+1
    a = 2 if centers else 1
    if centers:
        assert select(w,0)==h
        z = labels.replace("X","XX")
        walk = center_fold(w,h,0)
    else:
        assert retain(sorted(sites),0)==h
        z = "".join(k for k,_ in units(h,0))
        assert z==labels.replace("YY","S")
        walk = priced_fold(w,h,0)
    actual = len(recount(w,walk))
    assert 8*actual>=3*ceiling(w)
    extra = [a*q]*r
    assert all(k>=a*q for k in stretch(z,a*q)[:r])
    assert not any(counts(z,extra))
    card,half = bounds(z,extra)
    assert 2*card>a*3*t*r and actual>=(card if centers else half//2)
    b = 2*a*r*t
    old = sum(k for _,k in many(z))
    assert old<=8*a*a*r*r*t
    if 4*q<=3*t and t>=64:
        assert 2*b*a*x-b*b+old<=a*x*(a*3*t*r)
        c["below target before"] += 1
    c["walks"] += 1
    c["hidden X"] += len(add)
    c["contacts"] += actual


def numbers():
    n = 0
    for m in range(17,2001):
        for extra in (5,6):
            if extra==5 and m<=20:
                continue
            a = m+extra
            for y in {m,m+1,a,a+1,2*a-1}:
                for s in {max(0,y-a+1),y//2}:
                    b,l = y-s,y-2*s
                    score = (2*a*(4*b-l)-4*b*b+l*l+2*a-1)//(2*a)
                    assert 8*(score//2)>=3*(2*m+2)
                    n += 1
        a = 2*m+5
        score = (2*a*m-m*m+2*a-1)//(2*a)
        assert 8*score>=3*(2*m+2)
        n += 1
    print(n,"integer comparisons",flush=True)


def main():
    numbers()
    rng = Random(48295823)
    c = Counter()
    for t in [4,6,8,10,12,18,24,32,48,64,72,80]:
        for r in (1,2):
            for q in sorted({t//2+1,3*t//4,t-1}):
                for centers in (False,True):
                    physical(t,q,r,centers,rng,c)
    print(c)


if __name__=="__main__":
    main()

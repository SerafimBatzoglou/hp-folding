"""Adversarial counts and physical free-end folds for the new selection theorem."""

from collections import Counter
from random import Random

from check_joined import recount
from hook_pairs import eligible, fold, select, candidate
from priced import units


def arithmetic():
    checked = 0
    for m in range(1, 241):
        g = (6*m+13)//8
        for d in range(1, 33):
            for x,y in ((m,m+d), (m+d,m)):
                for s in range(1+y//2):
                    b, ell = y-s, y-2*s
                    if b >= m:
                        h = 3*(m//2+1)
                    else:
                        lower = 2*x*(3*b+s)-4*b*b+ell*ell+3*b
                        h = (lower+2*x-1)//(2*x)
                        extra = d*d+4*d*(x-b) if x<y else d*(m+2*ell)
                        assert lower == 3*m*x+extra+3*b
                        if x<y:
                            assert lower > (3*m+3)*x
                        if x>y and m>=5:
                            assert lower > (3*m+2)*x
                    assert min(y, g, (h+1)//2) == min(y,g), (x,y,s,h)
                    checked += 1
    print("count checks", checked, flush=True)


def make(m, d, side, rng):
    # Force both free H ends in the smaller parity. Include examples with
    # a close pair on each side of a single Y and repeated 3-step joins.
    x, y = ((m, m+d) if side == 0 else (m+d, m))
    assert m>=3
    inner = list("X"*(x-2*(side==0))+"Y"*(y-2*(side==1)))
    rng.shuffle(inner)
    edge = "XY"[side]
    seq = edge + "".join(inner) + edge
    # Enforce the circular condition directly. When both ends are X
    # do not place a short X pair in either exterior linear run.
    short = set()
    for i in range(1, len(seq)-2):
        if seq[i-1:i+3] == "YXXY" and rng.randrange(4):
            short.add(i)
    h = [0]
    for i,(a,b) in enumerate(zip(seq,seq[1:])):
        if a != b:
            gap = 5 if i+1 in short or i-1 in short else 3
        elif a == "X":
            gap = 2 if i in short else 4
        else:
            gap = rng.choice((2,2,2,4,4,6))
        if i not in short and rng.randrange(10)==0:
            gap += 2*rng.randint(1,8)
        h.append(h[-1]+gap)
    keep = set(h)
    w = "".join("H" if i in keep else "P" for i in range(h[-1]+1))
    assert eligible(h, side, len(w)+4+len(w)%2)
    assert h == select(h, side, len(w)+4+len(w)%2)
    assert sum(i%2==side for i in h) == x
    return h, w, len(short)


def physical():
    rng = Random(3107563)
    c = Counter()
    for j in range(1200):
        side = j%2
        m = 4*rng.randint(1, 15) + (1 if j%4<2 else 2)
        d = rng.choice([1,1,1,1,2,3,4,rng.randint(1,20)])
        h, w, short = make(m,d,side,rng)
        b = sum(t!="X" for t,_ in units(h,side))
        g = (6*m+13)//8
        assert len(recount(w, fold(w,h,side))) >= g
        c["both ends in smaller parity"] += 1
        c["B below m"] += b < m
        c["both parities have HPH"] += bool(short) and b < len(h)-sum(i%2==side for i in h)
        c["prior excess-X exception pattern"] += side==1 and m%4==2 and d==1 and short>=2
        if j%5==0:
            assert len(recount(w,candidate(w))) >= g
            c["combined selections"] += 1
        if j%3==0:
            keep = set(h)
            noisy = "".join("H" if i in keep or rng.randrange(3)==0 else "P"
                            for i in range(len(w)))
            assert len(recount(noisy,fold(noisy,h,side))) >= g
            c["with unselected H sites"] += 1
    print(c)


if __name__=="__main__":
    arithmetic()
    physical()

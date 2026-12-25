"""Stress the new transitions and whole drawings with prescribed group orders."""

from collections import Counter
from itertools import product
from random import Random

from audit_carry import legal
from carry import draw, horizontal_short, move, square
from check_joined import adjacent, recount
from strip import zig


def moves(c):
    for f in ("C-square","C-slide","H-short","V-clear","W-free","W-clear"):
        for i,j in product(range(1,41),repeat=2):
            d,e = 2*i,2*j
            if f[:1]=="W" and (d<6 or f=="W-clear" and (d<8 or e<4)):
                continue
            if f=="V-clear" and d<6:
                continue
            r = 0
            old = [(0,0),(1,0)] if f[0] in "CH" else [(0,0),(0,1)]
            if f=="C-square":
                d,e = d+1,e+1
                x,y,end = square(d,e)
                assert adjacent(old[0],x[-1]) and adjacent(old[1],y[-1])
            elif f=="C-slide":
                x,y,_,_ = zig(d,e)
                end = "H"
                assert adjacent(old[1],x[-1])
            elif f=="H-short":
                d,e,r = 2,d,e
                x,y,end = horizontal_short(e,r)
            else:
                x,y,end = move(f[0],d,e,0)
            seen = old+x+y
            assert len(set(seen))==len(seen)
            assert len(x)==d and len(y)==e+r
            assert all(adjacent(a,b) for k,part in enumerate((x,y))
                       for a,b in zip([old[k]]+part,part))
            assert adjacent(x[-1],y[e-1]) and adjacent(x[-1],y[-1])
            if f[0] in "CH":
                assert all(b>=int(f[0]=="H") for a,b in x+y)
            else:
                level = 1+(f[0]=="W")
                assert all(b>=0 and (a>0 or b>level) for a,b in x+y)
            u,v = x[-1]
            if f=="H-short":
                assert end=="W" and y[-1]==(0,3)
                assert all(a>=0 and b<=4 for a,b in x+y)
            else:
                assert end=="H" and y[-1]==(u+(1 if f[0]=="C" else -1),v)
                assert all(b<=v for a,b in seen)
                if f.endswith("clear"):
                    assert v>level and sum(b==v for a,b in seen)==2
            c[f] += 1
            c["moves"] += 1


def generated(rng,kind,before,after,direction,c):
    # Each list item is a number of nominal partners at a center.
    a,b = [2]*before,[2]*after
    if kind==0:
        blocks = [a+[1],[2]+b+[1]]
    elif kind==1:
        blocks = [a+[1],[1]]
    elif kind==2:
        blocks = [a+[1,1]]
    else:
        blocks = [a+[1,1,1]]
    first = [2]*rng.randint(0,3)+[rng.choice((1,2))]
    last = [2]*rng.randint(0,4)+[rng.choice((1,2))]
    prefix = int(rng.random()<0.7)
    if prefix:
        blocks.insert(0,first)
    if rng.random()<0.7:
        blocks.append(last)
    extra = prefix*len(first)+before

    # Assign exact site spacings independently on the two arms. Make every
    # switch as short as allowed by the adjacent X component.
    ends = [None,None]
    plan = []
    for j,block in enumerate(blocks):
        left = direction^(j%2==1)
        gaps = []
        marked = False
        for _ in block[1:]:
            d = rng.choice([6,6,8,20] if marked else [2,2,6,8,12])
            marked = d==2 or d==6 and marked
            gaps.append(d)
        near_start = 2 in gaps[:next((i for i,v in enumerate(gaps) if v>=8),len(gaps))]
        for t,size in enumerate(block):
            if t==0:
                for arm,needs_seven in ((not left,near_start),(left,j and prev)):
                    if ends[arm] is None:
                        ends[arm] = 3
                    else:
                        ends[arm] += (7 if needs_seven else 5)+rng.choice((0,0,2,10))
            else:
                ends[not left] += gaps[t-1]
                ends[left] += rng.choice([2,4,6,22])
            ys = [ends[left]]
            if size==2:
                ends[left] += rng.choice([2,4,6,16])
                ys.append(ends[left])
            plan.append((left,ends[not left],ys))
        prev = marked
    # Optional cyclic rotation puts the physical seam on either arm. It
    # never shortens a same-parity gap or introduces a new short component.
    n = sum(ends)+8
    labels = [(a,x if a else n-1-x,
               [n-1-y if a else y for y in ys]) for a,x,ys in plan]
    offset = rng.randrange(n)
    plan = [(side,(x+offset)%n,[(y+offset)%n for y in ys]) for side,x,ys in labels]
    hs = {i for _,x,ys in plan for i in [x]+ys}
    p = plan[0][1]%2
    assert legal(sorted(hs),p)
    assert all(x%2==p and all(y%2!=p for y in ys) for _,x,ys in plan)
    w = "".join("H" if i in hs or rng.random()<0.09 else "P" for i in range(n))
    v,claimed,trace = draw(w,plan,extra=extra)
    edges = {tuple(sorted(z)) for z in claimed}
    assert len(edges)==len(claimed)>sum(len(ys) for _,_,ys in plan)
    assert edges<=recount(w,v)
    c["drawings"] += 1
    c["claimed"] += len(edges)
    c["W at bonus single"] += trace[extra]=="W"
    c["square to W"] += kind==0 and trace[extra:extra+3]=="HHW"
    c["W single to H single"] += kind>=2 and trace[extra:extra+2]=="WH"
    c["HH in word"] += "HH" in w


if __name__=="__main__":
    c = Counter()
    moves(c)
    print(c,flush=True)
    rng = Random(776321)
    for k in range(36):
        for args in product(range(4),range(6),range(5),(False,True)):
            generated(rng,*args,c)
    print(c)

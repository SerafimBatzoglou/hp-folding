"""S86 forward induction. Balances and prices in thirds, physical S85 options."""
from functools import lru_cache
from hook_pairs import unit_options
from bilateral import mask

# d to the center, e to the first partner, k partners in the unit.
labels = [(4,4,1),(4,4,2),(4,2,2),(1,5,1),(3,5,1),(1,3,2),(3,3,2)]


@lru_cache(None)
def moves(f,x,y):
    out = set()
    for s,a,b in ((1,x,y),(-1,y,x)):
        fc = mask(f,-s if a[0]%2 else s)
        if fc==5:
            continue
        for i in range(1,len(a)+1):
            for j in range(1,len(b)+1):
                for t in range(1,j+1):
                    args = fc,sum(a[:i]),sum(b[:t]),sum(b[t:j])
                    for g,_,gain in unit_options(*args):
                        p,q = (i,j) if s==1 else (j,i)
                        out.add((mask(g,s),x[p:],y[q:],3*gain))
    return tuple(out)


def add(t,k,v):
    if v>t.get(k,-100):
        t[k] = v


def step(row,d,e,k,side):
    a,b = (d,),(e,)+(2,)*(k-1)
    if side:
        a,b = b,a
    cost = 2*(1+k)
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):3-cost}
        if b:
            tab.update({(f,a,()):6-cost for f in (2,4)})
    elif d%2:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2):
                continue
            add(tab,(f,(a[0]+sum(x),)+a[1:],(b[0]+sum(y),)+b[1:]),v-cost)
    else:
        tab = {(f,x+a,y+b):v-cost for (f,x,y),v in row.items()}
    for size in (3,2,1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in moves(f,x,y):
                    add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,3+v%3) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=1 and v>=-15 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def main():
    seen = [[],[]]
    states = [(None,1)]
    edges = 0
    for row,side in states:
        for d,e,k in labels if row else [(3,3,1),(3,3,2)]:
            new = side^(d%2)
            nxt = step(row,d,e,k,new)
            edges += 1
            assert max(nxt.values())>=-2
            cover = dict(nxt)
            for (f,x,y),val in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),val)
            if any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in seen[new]):
                continue
            seen[new].append(nxt)
            states.append((nxt,new))
    print(len(states),"states with root",edges,"edges")


if __name__=="__main__":
    main()

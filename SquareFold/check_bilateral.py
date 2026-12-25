"""Finite proof for two grouped arms. Use the actual drawing rules of S59."""
from functools import lru_cache
from itertools import product

from hook_pairs import options
from bilateral import mask

GAPS = ((4,), (4,2), (2,2))


@lru_cache(None)
def moves(f,x,y):
    out = set()
    for s,a,b in ((1,x,y),(-1,y,x)):
        if mask(f,s)==5:
            continue
        for i in range(1,len(a)+1):
            for j in range(1,len(b)+1):
                for t in range(1,j+1):
                    args = mask(f,s),sum(a[:i]),sum(b[:t]),sum(b[t:j])
                    for g,_,gain in options(*args):
                        p,q = (i,j) if s==1 else (j,i)
                        out.add((mask(g,s),x[p:],y[q:],2*gain))
    return tuple(out)


def close(table):
    for size in (3,2,1):
        for (f,x,y),v in list(table.items()):
            if min(len(x),len(y))!=size:
                continue
            for r,u,w,g in moves(f,x,y):
                key = r,u,w
                table[key] = max(table.get(key,-100),v+g)
    return {(f,x,y):min(v,v%2) for (f,x,y),v in table.items()
            if max(len(x),len(y))<=1 and v>=-8 and not (
                f<3 and any((f|j)==j and table.get((j,x,y),-100)>=v
                            for j in range(f+1,4)))}


def solve():
    states = []
    edges = 0

    def offer(row):
        assert max(row.values())>=-2
        cover = dict(row)
        for (f,x,y),v in row.items():
            if f<4:
                for g in range(f):
                    if g|f == f:
                        cover[g,x,y] = max(cover.get((g,x,y),-100),v)
        if not any(all(cover.get(key,-100)>=t for key,t in old.items())
                   for old in states):
            states.append(row)

    for a,b in product(((),(2,)), repeat=2):
        w = (3,4,6)[len(a)+len(b)]
        tab = {(3,a,b):2-w}
        if b:
            tab.update({(f,a,()):4-w for f in (2,4)})
        if a:
            tab.update({(f,(),b):4-w for f in (1,5)})
        offer(close(tab))

    for row in states:
        for a,b in product(GAPS, repeat=2):
            w = (3,4,6)[len(a)+len(b)-2]
            offer(close({(f,x+a,y+b):v-w for (f,x,y),v in row.items()}))
            edges += 1
    print(len(states),"states",edges,"edges")


if __name__ == "__main__":
    solve()

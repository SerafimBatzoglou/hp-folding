"""S96. Induction in physical coordinates, remembering the previous X size."""
from itertools import product
from check_prior_double import advance, add


def letters(root, prior):
    for i,j in product(range(2),repeat=2):
        w = 3+j+i*j
        for d in ([4,2] if i and not root else [4]):
            for e in ([4,2] if j and not root else [4]):
                yield (d,)+(2,)*i,(e,)+(2,)*j,w
        if not root:
            for d in (1,3):
                e = 3 if j or prior else 5
                yield (d,)+(2,)*i,(e,)+(2,)*j,w-int(d==1 and not i and not j)


def check():
    states = [(None,0,False)]
    keep = {}
    edges = 0
    for row,side,prior in states:
        for a,b,w in letters(row is None,prior):
            new = side^(a[0]%2)
            nxt = advance(row,b,a,w) if new else advance(row,a,b,w)
            edges += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            key = new,len(a)==2
            old = keep.setdefault(key,[])
            if not any(all(cover.get(k,-100)>=v for k,v in prev.items()) for prev in old):
                old.append(nxt)
                states.append((nxt,*key))
    return len(states),edges


if __name__=="__main__":
    print("states and edges",check())

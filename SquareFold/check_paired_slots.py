"""S97. Forward induction with two successive partners in a single feed."""
from check_three_sponsors import advance, add, letters as ordinary


def letters(root,prior):
    for x,y,w in ordinary(root,prior):
        yield x,y,w,len(x)==2
    if root:
        yield (4,2),(4,2),6,False
        yield (4,2),(4,),4,False
        return
    for d in (1,3,2,4):
        for e in ((3,) if d%2 else (2,4)):
            for r in (2,4):
                yield (d,2),(e,2,r,2),6,False
        yield (d,2),(3 if d%2 else 4,4),4,False


def check():
    states = [(None,0,False)]
    keep = {}
    edges = 0
    for row,side,prior in states:
        for a,b,w,bit in letters(row is None,prior):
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
            key = new,bit
            old = keep.setdefault(key,[])
            if not any(all(cover.get(k,-100)>=v for k,v in prev.items()) for prev in old):
                old.append(nxt)
                states.append((nxt,*key))
    return len(states),edges


if __name__=="__main__":
    print("states and edges",check())

"""S93. Half contacts, physical arm order, and one bit of partner history."""
from check_long_entry import add, moves
from check_switch_ends import labels as singles


def advance(row,a,b,weight):
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-weight}
        if b:
            tab.update({(f,a,()):4-weight for f in (2,4)})
        if a:
            tab.update({(f,(),b):4-weight for f in (1,5)})
    elif a[0]%2:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2):
                continue
            add(tab,(f,(a[0]+sum(x),)+a[1:],(b[0]+sum(y),)+b[1:]),v-weight)
    else:
        tab = {(f,x+a,y+b):v-weight for (f,x,y),v in row.items()}
    for size in (3,2,1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in moves(f,x,y):
                    add(tab,(r,u,z),v+2*(g//3))
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=1 and v>=-10 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def labels(root,prior):
    for d,e,k,w in singles(root):
        yield (d,),(e,)+(2,)*(k-1),w
    if root:
        yield (4,2),(4,),4
        yield (4,2),(4,2),6
    else:
        for d in (2,4):
            for e in (2,4):
                yield (d,2),(e,2),5+prior
            if prior:
                yield (d,2),(4,),4
        for d in (1,3):
            yield (d,2),(3,2),5


def check():
    seen = {}
    states = [(None,0,False)]
    edges = 0
    for row,side,prior in states:
        for a,b,w in labels(row is None,prior):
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
            key = new,len(b)==2
            old = seen.setdefault(key,[])
            if not any(all(cover.get(k,-100)>=v for k,v in prev.items()) for prev in old):
                old.append(nxt)
                states.append((nxt,*key))
    return len(states),edges


if __name__=="__main__":
    print("states with root, transitions",check())

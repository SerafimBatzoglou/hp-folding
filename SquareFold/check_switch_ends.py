"""S89 half-contact induction in physical coordinates."""
from check_long_entry import moves, add


def labels(root):
    yield 4,4,1,3
    yield 4,4,2,4
    if not root:
        yield 4,2,2,4
        yield 1,5,1,2
        yield 3,5,1,3
        yield 1,3,2,4
        yield 3,3,2,4
        yield 1,3,1,2
        yield 3,3,1,1


def advance(row,d,e,k,side,w):
    a,b = (d,),(e,)+(2,)*(k-1)
    if side:
        a,b = b,a
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-w}
        if b:
            tab.update({(f,a,()):4-w for f in (2,4)})
    elif d%2:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2):
                continue
            add(tab,(f,(a[0]+sum(x),)+a[1:],(b[0]+sum(y),)+b[1:]),v-w)
    else:
        tab = {(f,x+a,y+b):v-w for (f,x,y),v in row.items()}
    for size in (3,2,1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in moves(f,x,y):
                    assert g%3==0
                    add(tab,(r,u,z),v+2*(g//3))
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=1 and v>=-10 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def main():
    seen = [[],[]]
    states = [(None,0)]
    edges = 0
    for row,side in states:
        for d,e,k,w in labels(row is None):
            new = side^(d%2)
            nxt = advance(row,d,e,k,new,w)
            edges += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),val in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),val)
            if not any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in seen[new]):
                seen[new].append(nxt)
                states.append((nxt,new))
    print(len(states),"states with root",edges,"edges")


if __name__=="__main__":
    main()

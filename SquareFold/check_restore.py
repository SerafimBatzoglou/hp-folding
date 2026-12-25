"""S87 forward proof. Reuse the transition closure of S86 with two extended units."""
from itertools import product
from check_long_entry import add, moves
from restore_centers import base


def advance(row,a,b,weight):
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):3-weight}
        if b:
            tab.update({(f,a,()):6-weight for f in (2,4)})
        if a:
            tab.update({(f,(),b):6-weight for f in (1,5)})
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
                    add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,3+v%3) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=1 and v>=-15 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def labels(start):
    for x,y in product([(),(2,)],repeat=2):
        for d,e in ([(4,4)] if start else product([4,2] if x else [4],[4,2] if y else [4])):
            a,b = (d,)+x,(e,)+y
            yield a,b,base(a,b)
        if not start:
            for d in (1,3):
                a,b = (d,)+x,(3 if y else 5,)+y
                yield a,b,base(a,b)
    if not start:
        yield (1,),(3,),3
        yield (3,),(3,),2


def main():
    seen = [[],[]]
    states = [(None,0)]
    edges = 0
    for row,side in states:
        for a,b,w in labels(row is None):
            new = side^(a[0]%2)
            nxt = advance(row,b,a,w) if new else advance(row,a,b,w)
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

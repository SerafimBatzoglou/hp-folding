"""Two S90 inductions. Use the forward closures of S88 and S89."""
from itertools import product
from check_coupled_marks import step as marked, add, L, S, T, D, PLAIN
from check_long_entry import moves
from check_switch_ends import labels, advance as single


def restored(row,d,e,side):
    if row is None:
        tab = {(3,(2,),(2,)):-3,(2,(2,),()):-1,(4,(2,),()):-1,
               (1,(),(2,)):-1,(5,(),(2,)):-1}
    else:
        if side:
            d,e = e,d
        if d%2:
            tab = {}
            for (f,x,y),v in row.items():
                if (x and x[0]%2) or (y and y[0]%2):
                    continue
                add(tab,(f,(d+sum(x),2),(e+sum(y),2)),v-5)
        else:
            tab = {(f,x+(d,2),y+(e,2)):v-5 for (f,x,y),v in row.items()}
    for size in (3,2,1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in moves(f,x,y):
                    add(tab,(r,u,z),v+2*(g//3))
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=1 and v>=-10 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def directed(row,side):
    for d,e,k,w in labels(row is None):
        new = side^(d%2)
        yield new,single(row,d,e,k,new,w)
    for d,e in ([(4,4)] if row is None else
                [(2,2),(4,2),(2,4),(4,4),(1,3),(3,3)]):
        new = side^(d%2)
        yield new,restored(row,d,e,new)


def symmetric(row,side):
    for a,b in product(PLAIN[:2] if row is None else PLAIN,repeat=2):
        yield side,marked(row,a,b,0)
    if row is not None:
        for x,y in product([(D,),(L,T),(S,T)],[(D,),(D,S)]):
            yield side,marked(row,x,y,1)


def check(successors):
    seen = [[],[]]
    states = [(None,0)]
    count = 0
    for row,side in states:
        for new,nxt in successors(row,side):
            count += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            if not any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in seen[new]):
                seen[new].append(nxt)
                states.append((nxt,new))
    return len(states),count


if __name__=="__main__":
    print("states and edges",check(directed),check(symmetric))

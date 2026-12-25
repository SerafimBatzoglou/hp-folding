"""Forward induction for S88. Each pending advance includes two possible H flags."""
from functools import lru_cache
from itertools import product
from bilateral import mask
from hook_pairs import options
from ledger import transitions

# (minimum length, marked last interior step). A marked 2 has both flags.
L,S,T,D = (4,0),(2,0),(2,1),(4,1)
PLAIN = [(L,),(L,S),(S,S)]
SPECIAL = [(D,),(D,S),(T,S),(L,T),(S,T)]


def span(x):
    return sum(g[0] for g in x)


def code(x):
    if span(x)==2:
        return 4+x[0][1]
    return int(x[0]==T)+2*x[-1][1]


@lru_cache(None)
def moves(f,x,y):
    out = set()
    for s,a,b in ((1,x,y),(-1,y,x)):
        entry = mask(f,s)
        if entry==5:
            continue
        for i in range(1,len(a)+1):
            for j in range(1,len(b)+1):
                p,q = (i,j) if s==1 else (j,i)
                for t in range(1,j+1):
                    if t==j and entry<4:
                        for g,v,_ in transitions(code(a[:i]),code(b[:j]),entry):
                            out.add((mask(g,s),x[p:],y[q:],2*(1+v)))
                    else:
                        d,e,r = span(a[:i]),span(b[:t]),span(b[t:j])
                        for g,_,v in options(entry,d,e,r):
                            out.add((mask(g,s),x[p:],y[q:],2*v))
    return tuple(out)


def add(t,k,v):
    if v>t.get(k,-100):
        t[k] = v


def step(row,a,b,extra):
    w = (3,4,6)[len(a)+len(b)-2]+extra
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-w}
        if b:
            tab.update({(f,a,()):4-w for f in (2,4)})
        if a:
            tab.update({(f,(),b):4-w for f in (1,5)})
    else:
        tab = {(f,x+a,y+b):v-w for (f,x,y),v in row.items()}
    for size in range(4,0,-1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for r,u,z,g in moves(f,x,y):
                    add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=2 and v>=-10 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def check():
    states = [None]
    count = 0
    for row in states:
        labels = ([(a,b,0) for a,b in product(PLAIN[:2],repeat=2)] if row is None
                  else [(a,b,0) for a,b in product(PLAIN,repeat=2)]+[((D,),b,2) for b in SPECIAL])
        for a,b,bonus in labels:
            nxt = step(row,a,b,bonus)
            count += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            if not any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in states[1:]):
                states.append(nxt)
    return len(states),count


if __name__=="__main__":
    print("states with root, transitions",check())

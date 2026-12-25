"""S106. Permit S91 even advances alongside isolated insertions in S105."""
from functools import lru_cache
from itertools import product
from bilateral import mask
from hook_pairs import options
from ledger import transitions
from check_matched_edges import labels,TYPES
from matched_edges import terminal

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
        odd = a[0][0]%2
        entry = mask(f,-s if odd else s)
        if entry==5:
            continue
        for i in range(1,len(a)+1):
            for j in range(1,len(b)+1):
                p,q = (i,j) if s==1 else (j,i)
                for t in range(1,j+1):
                    if t==j and entry<4 and not odd:
                        for g,v,_ in transitions(code(a[:i]),code(b[:j]),entry):
                            out.add((mask(g,s),x[p:],y[q:],2*(1+v)))
                    else:
                        d,e,r = span(a[:i]),span(b[:t]),span(b[t:j])
                        for g,_,v in options(entry,d,e,r,side=True):
                            out.add((mask(g,s),x[p:],y[q:],2*v))
    return tuple(out)


def add(t,k,v):
    if v>t.get(k,-100):
        t[k] = v


def step(row,a,b,extra,change=False):
    w = (3,4,6)[len(a)+len(b)-2]+extra
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-w}
        if b:
            tab.update({(f,a,()):4-w for f in (2,4)})
        if a:
            tab.update({(f,(),b):4-w for f in (1,5)})
    elif change:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0][0]%2) or (y and y[0][0]%2):
                continue
            left = ((3+2*len(x),0),)+a[1:]
            right = ((3+2*len(y),0),)+b[1:]
            add(tab,(f,left,right),v-w)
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



def feeds(root,reverse):
    for i,j,w in labels(root or reverse):
        yield TYPES[i],TYPES[j],w,False
    if reverse:
        for x,y in product((L,S),repeat=2):
            yield (x,),(y,),-1,True
    else:
        yield (L,),(L,),0,True


def check():
    states = [(None,False)]
    keep = [[],[]]
    count = tails = 0
    requests = {(TYPES[i][:1],TYPES[j][:1],terminal(i,j)-3)
                for i,j in product(range(10),repeat=2)}
    for row,reverse in states:
        if row and not reverse:
            for a,b,w in requests:
                assert max(step(row,a,b,w).values())>=-1
                tails += 1
        for a,b,w,nr in feeds(row is None,reverse):
            nxt = step(row,a,b,w,nr!=reverse)
            count += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            if any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in keep[nr]):
                continue
            states.append((nxt,nr))
            keep[nr].append(nxt)
    return len(states),count,tails


if __name__=="__main__":
    print("states, feeds and final transitions",check())

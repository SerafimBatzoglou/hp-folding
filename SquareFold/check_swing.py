"""S83 finite induction with two pending sites on each arm."""
from functools import lru_cache
from itertools import product
from bilateral import mask
from hook_pairs import options

@lru_cache(None)
def moves(f,x,y):
    out = set()
    for s,a,b in ((1,x,y),(-1,y,x)):
        fc=mask(f,-s if a[0]%2 else s)
        if fc==5:continue
        for i in range(1,len(a)+1):
            for j in range(1,len(b)+1):
                for t in range(1,j+1):
                    args = fc,sum(a[:i]),sum(b[:t]),sum(b[t:j])
                    for g,_,gain in options(*args,side=True):
                        p,q = (i,j) if s==1 else (j,i)
                        out.add((mask(g,s),x[p:],y[q:],2*gain))
    return tuple(out)
def add(t,k,v):
    if v>t.get(k,-10000): t[k]=v
def step(row,a,b,start):
    w = (3,4,6)[len(a)+len(b)-2]
    if row is None:
        a,b=a[1:],b[1:]
        tab = {(3,a,b):2-w}
        if b:tab.update({(f,a,()):4-w for f in (2,4)})
        if a:tab.update({(f,(),b):4-w for f in (1,5)})
    elif start:
        tab={}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2): continue
            add(tab,(f,(3+2*len(x),)+a[1:],(3+2*len(y),)+b[1:]),v-w)
    else:
        tab = {(f,x+a,y+b):v-w for (f,x,y),v in row.items()}
    for size in range(4,0,-1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))!=size:
                continue
            for r,u,z,g in moves(f,x,y):
                add(tab,(r,u,z),v+g)
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=2 and v>=-16 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def solve():
    seen = {}
    states = [(None,"LL")]
    edges = 0
    labels = {"L":(4,),"S":(4,2),"T":(2,2),"Z":(2,)}
    for row,flag in states:
        for start in ((True,) if row is None else (False,True)):
            for u,v in product("LS" if start else "LSTZ",repeat=2):
                if any(c=="Z" and old!="S" for c,old in zip(u+v,flag)):
                    continue
                # S means the current short cluster has no singleton so far.
                nf = "".join('S' if c=='S' or c=='T' and old=='S' else 'L'
                             for c,old in zip(u+v,flag))
                oldrows = seen.setdefault(nf,[])
                nxt = step(row,labels[u],labels[v],start)
                edges += 1
                assert max(nxt.values())>=-1
                cover = dict(nxt)
                for (f,x,y),val in nxt.items():
                    if f<4:
                        for g in range(f):
                            if g|f==f:
                                add(cover,(g,x,y),val)
                if any(all(cover.get(k,-100)>=v for k,v in old.items()) for old in oldrows):
                    continue
                oldrows.append(nxt)
                states.append((nxt,nf))
    print(len(states),"states including root",edges,"edges")


if __name__ == "__main__":
    solve()

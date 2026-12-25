"""S112. Forward closure on the S105 alphabet with a new marked Y entry."""
from functools import lru_cache
from check_swing import moves as ordinary, add
from check_inserts import feeds
from three_gap import special


@lru_cache(None)
def moves(f,x,y):
    out = set(ordinary(f,x,y))
    # A six in this alphabet is a marked gap, with an H three steps in.
    if f<5 and y[0]==6:
        for i in range(1,len(x)+1):
            for j in range(1,len(y)):
                for g,_,gain in special(f,sum(x[:i]),sum(y[:j]),y[j]):
                    out.add((g,x[i:],y[j+1:],2*gain))
    return out


def advance(row,a,b,change,cost,choices=moves):
    if row is None:
        a,b = a[1:],b[1:]
        tab = {(3,a,b):2-cost}
        if b:
            tab.update({(f,a,()):4-cost for f in (2,4)})
        if a:
            tab.update({(f,(),b):4-cost for f in (1,5)})
    elif change:
        tab = {}
        for (f,x,y),v in row.items():
            if (x and x[0]%2) or (y and y[0]%2):
                continue
            add(tab,(f,(3+2*len(x),)+a[1:],(3+2*len(y),)+b[1:]),v-cost)
    else:
        tab = {(f,x+a,y+b):v-cost for (f,x,y),v in row.items()}
    for size in range(4,0,-1):
        for (f,x,y),v in list(tab.items()):
            if min(len(x),len(y))==size:
                for g,p,q,w in choices(f,x,y):
                    add(tab,(g,p,q),v+w)
    return {(f,x,y):min(v,2+v%2) for (f,x,y),v in tab.items()
            if max(len(x),len(y))<=2 and v>=-16 and not (
                f<3 and any((f|j)==j and tab.get((j,x,y),-100)>=v for j in range(f+1,4)))}


def check():
    states = [(None,False,False)]
    bank = {}
    edges = marked = 0
    for row,flipped,after in states:
        letters = list(feeds(row,flipped))
        if row and not flipped:
            letters.append(((4,),(6,2),False,1))
        for a,b,reverse,extra in letters:
            if after and (reverse or a[0]==2):
                continue
            cost = 2+len(a)*len(b)+extra
            nxt = advance(row,a,b,flipped!=reverse,cost)
            edges += 1
            marked += b[0]==6
            assert max(nxt.values())>=(-2 if row is None and reverse else -1)
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            key = reverse,b[0]==6
            old = bank.setdefault(key,[])
            if any(all(cover.get(k,-100)>=v for k,v in p.items()) for p in old):
                continue
            old.append(nxt)
            states.append((nxt,*key))
    print("states, edges, marked",len(states),edges,marked)


if __name__=="__main__":
    check()

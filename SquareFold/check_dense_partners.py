"""S120. Reachability proof, X-relative coordinates, using the S84 moves."""
from check_repack import add, step


def close_y(state,mode):
    # Clipped current length and number of size-three clusters still needed.
    n,wait = state
    if n==2 and not wait and mode=="A":
        return 2
    if n==3:
        return max(0,wait-1)
    if n==4:
        return 0
    return None


def next_y(state,mode):
    n,wait = state
    yield 2,(min(4,n+1),wait)
    debt = close_y(state,mode)
    if debt is not None:
        yield 4,(1,debt)


def next_x(past,mode):
    yield 4,(past+(4,))[-4:] if mode=="B" else (4,)
    if mode=="A":
        if past[-1]!=2:
            yield 2,(2,)
    elif (2,2) not in zip(past,past[1:]) and (past[-1]!=2 or past==(4,4,4,2)):
        yield 2,past[1:]+(2,)


def letters(key,mode):
    yield (3,),(3,2),((4,)*(4 if mode=="B" else 1),(2,0))
    if key is None or key[1] is None:
        return
    past,y = key
    for d,l in next_x(past,mode):
        for e,s in next_y(y,mode):
            if close_y(s,mode) is not None:
                yield (d,),(e,),(l,None)
            for r,t in next_y(s,mode):
                yield (d,),(e,r),(l,t)


def check(mode):
    states = [(None,None)]
    seen = {}
    edges = 0
    for key,row in states:
        for a,b,k in letters(key,mode):
            switch = a[0]==3
            current = row
            if row is not None and switch:
                current = {((0,2,1,3,5,4)[f],y,x):v for (f,x,y),v in row.items()}
            new = step(current,a,b,switch,2*len(b))
            edges += 1
            assert max(new.values())>=0
            old = seen.setdefault(k,[])
            cover = dict(new)
            for (f,x,y),v in new.items():
                if f<4:
                    for j in range(f):
                        if f|j==f:
                            add(cover,(j,x,y),v)
            if not any(all(cover.get(s,-100)>=v for s,v in rec.items()) for rec in old):
                old.append(new)
                states.append((k,new))
    print(mode,len(states),"states including root",edges,"edges")


if __name__=="__main__":
    for mode in "AB":
        check(mode)

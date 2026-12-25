"""Second finite proof for grouped arms. Independent rule table and closure algorithm."""
from functools import lru_cache
from itertools import product

# 0..3 horizontal. 6,7 vertical with low arm X,Y respectively.
FLIP = {0:0,1:2,2:1,3:3,6:7,7:6}


def low(f,d,e,r):
    if f==7:
        return
    if f==6:
        if d==2:
            if e==2 and not r:
                yield 6,4
        elif r:
            if e==2 or r==2 or d>=6:
                yield 6,4
        else:
            yield 3 if e==2 or d>=6 else 1,2
    elif r:
        if d>=4 and (f in (2,3) or e==2 or d>=6):
            yield 2 if r==2 else 0,4
        if (d>=4 and e>=4) or (d==2 and (min(e,r)==2 or f in (2,3))):
            yield 6,4
    else:
        yield 3 if min(d,e)>=4 else f | int(d==2) | (2*int(e==2)),2
        if f==3 or (f==2 and d==2):
            yield 2 if e==2 else 0,4


@lru_cache(None)
def continuations(a,b,f):
    # All nonempty prefixes. Keep all terminal interfaces, even if rays are redundant.
    out = {}
    for i in range(1,len(a)+1):
        for j in range(1,len(b)+1):
            for first in range(1,j+1):
                for k,g in low(f,sum(a[:i]),sum(b[:first]),sum(b[first:j])):
                    out[i,j,k] = max(g,out.get((i,j,k),0))
            for first in range(1,i+1):
                for k,g in low(FLIP[f],sum(b[:j]),sum(a[:first]),sum(a[first:i])):
                    key = i,j,FLIP[k]
                    out[key] = max(g,out.get(key,0))
    return out


def transition(node,a,b):
    goal = (3,4,6)[len(a)+len(b)-2]
    result = {}

    def go(x,y,f,v):
        if len(x)<2 and len(y)<2 and v>=-7:
            fs = [f] if f>=6 else [i for i in range(4) if i&f==i]
            for g in fs:
                key = (x,y,g)
                result[key] = max(result.get(key,-100),min(1,v))
        for (i,j,h),w in continuations(x,y,f).items():
            go(x[i:],y[j:],h,v+w)

    if node is None:
        go(a[1:],b[1:],3,2-goal)
        if len(a)==2:
            for f in (1,7):
                go((),b[1:],f,4-goal)
        if len(b)==2:
            for f in (2,6):
                go(a[1:],(),f,4-goal)
    else:
        for (x,y,f),v in node.items():
            go(x+a,y+b,f,v-goal)
    assert max(result.values())>=-2
    return result


def main():
    queue = [None]
    active = []
    count = 0
    for node in queue:
        if node is not None and node not in active:
            continue
        choices = [(4,), (4,2)]
        if node is not None:
            choices.append((2,2))
        for a,b in product(choices,repeat=2):
            count += 1
            new = transition(node,a,b)
            if any(all(new.get(k,-100)>=v for k,v in row.items()) for row in active):
                continue
            active = [row for row in active if not all(row.get(k,-100)>=v for k,v in new.items())]
            active.append(new)
            queue.append(new)
    # Explicitly recheck that what remains covers the root and every successor.
    for node in [None]+active:
        choices = [(4,),(4,2)] if node is None else [(4,),(4,2),(2,2)]
        for a,b in product(choices,repeat=2):
            new = transition(node,a,b)
            assert any(all(new.get(k,-100)>=v for k,v in row.items()) for row in active)
    print(len(active),"final states",4+9*len(active),"rechecked edges",count,"search edges")


if __name__ == "__main__":
    main()

"""S86 backward-checked closure in center coordinates. No solver imports."""
from functools import lru_cache
from replay_swing import routes as ordinary
from replay_bilateral import FLIP


def routes(f,d,e,r):
    # Old lower endpoint on the high arm in center coordinates at a turn.
    if (d,e)==(1,1):
        if f<4 and r==0:
            yield 3,3
    elif min(d,e)>1:
        for h,s in ordinary(f,d,e,r):
            yield h,3*(s//2)
    elif f==7 and d==1:
        yield 6 if r else 3,6 if r else 3
    elif f<4:
        if d==1 and f in (2,3):
            if r==2:
                yield 6,9
            if not r:
                yield 1,6
        if e==1 and f in (1,3) and not r:
            yield 2,6


@lru_cache(None)
def next_moves(f,x,y):
    out = set()
    for swap in (0,1):
        face,a,b = (FLIP[f],y,x) if swap else (f,x,y)
        for i in range(len(a)):
            for j in range(len(b)):
                for k in range(j,len(b)):
                    for g,s in routes(face,sum(a[:i+1]),sum(b[:j+1]),sum(b[j+1:k+1])):
                        if swap:
                            out.add((FLIP[g],b[k+1:],a[i+1:],s))
                        else:
                            out.add((g,a[i+1:],b[k+1:],s))
    return out


def update(node,d,e,k):
    result = {}

    def visit(face,x,y,v):
        if len(x)<=1 and len(y)<=1 and v>=-11:
            masks = [face] if face>3 else [j for j in range(4) if j&face==j]
            for g in masks:
                key = g,x,y
                result[key] = max(result.get(key,-100),min(v,2))
        for g,a,b,h in next_moves(face,x,y):
            visit(g,a,b,v+h)

    tail = (2,) if k==2 else ()
    charge = 6 if k==2 else 4
    if node is None:
        visit(3,(),tail,3-charge)
        if tail:
            for face in (2,6):
                visit(face,(),(),0)
    else:
        for (face,x,y),v in node.items():
            if d==4:
                visit(face,x+(d,),y+(e,)+tail,v-charge)
            elif all(not gaps or not gaps[0]%2 for gaps in (x,y)):
                # Normalize by reflection, avoiding extra assumptions on long gaps.
                u = d+min(2,sum(y))
                w = e+min(2,sum(x))
                visit(FLIP[face],(u,),(w,)+tail,v-charge)
    assert max(result.values())>=-2
    return result


def covers(t,u):
    return all(t.get(k,-100)>=v for k,v in u.items())


def children(row):
    if row is None:
        return [update(None,0,0,k) for k in [1,2]]
    return [update(row,d,e,k) for k in [1,2] for d,e in (
        [(4,4),(3,5),(1,5)] if k==1 else [(4,4),(4,2),(3,3),(1,3)])]


def main():
    todo = [None]
    keep = []
    for row in todo:
        if row is not None and row not in keep:
            continue
        for successor in children(row):
            if not any(covers(successor,u) for u in keep):
                keep = [u for u in keep if not covers(u,successor)]
                keep.append(successor)
                todo.append(successor)
    count = 0
    for row in [None]+keep:
        for successor in children(row):
            assert any(covers(successor,u) for u in keep)
            count += 1
    print(1+len(keep),"states with root",count,"rechecked edges")


if __name__=="__main__":
    main()

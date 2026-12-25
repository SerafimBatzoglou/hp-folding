"""S84 alternating proof by recursive path generation and final closure.
Uses the independent S83 geometry tables, with no solver imports.
"""
from itertools import product
from replay_swing import continuations, stronger


def transition(node,a,b):
    cost = 3*min(len(a),len(b))
    result = {}
    visited = {}

    def go(x,y,f,v):
        if visited.get((x,y,f),-100)>=v:
            return
        visited[x,y,f] = v
        if max(len(x),len(y))<=2 and v>=-12:
            fs = [f] if f>=6 else [i for i in range(4) if i&f==i]
            for g in fs:
                key = x,y,g
                result[key] = max(result.get(key,-100),min(1,v))
        for (i,j,h),w in continuations(x,y,f).items():
            go(x[i:],y[j:],h,v+w)

    if node is None:
        go(a[1:],b[1:],3,2-cost)
        if len(a)==2:
            for f in (int(a[1]==2),7):
                go((),b[1:],f,4-cost)
        if len(b)==2:
            for f in (2*int(b[1]==2),6):
                go(a[1:],(),f,4-cost)
    else:
        for (x,y,f),v in node.items():
            if a[0]==3:
                if sum(x)%2 or sum(y)%2:
                    continue
                first = 3+min(2,sum(x))
                second = 3+min(2,sum(y))
                go((first,)+a[1:],(second,)+b[1:],f,v-cost)
            else:
                go(x+a,y+b,f,v-cost)
    assert max(result.values())>=0
    return result


def following(node):
    for first in ([(3,)] if node is None else [(3,),(2,4)]):
        choices = [(d,)+tail for d in first for tail in ((),(2,),(4,))]
        for a,b in product(choices,repeat=2):
            if len(a)+len(b)==3 and 2 in a[1:]+b[1:]:
                yield transition(node,a,b)
            if len(a)+len(b)==4:
                if a[0]==b[0] or (a if a[0]==4 else b)[1]==2:
                    yield transition(node,a,b)


def main():
    active = []
    queue = [None]
    count = 0
    for node in queue:
        if node is not None and node not in active:
            continue
        for new in following(node):
            count += 1
            if any(stronger(new,old) for old in active):
                continue
            active = [old for old in active if not stronger(old,new)]
            active.append(new)
            queue.append(new)
    edges = 0
    for node in [None]+active:
        for new in following(node):
            assert any(stronger(new,old) for old in active)
            edges += 1
    print(1+len(active),"states with root",edges,"rechecked edges",count,"search edges")


if __name__=="__main__":
    main()

"""S100. Recheck all successors in moving X coordinates on the S86 move table."""
from itertools import product
from replay_prior_double import update, covers


def children(node,history):
    prior,preferred,ready = history

    def normal(d,e,cost):
        yield (bool(x),bool(y),False),update(node,d,e,x,y,cost)
        if x:
            yield (True,bool(y),True),update(node,d,e,x,y,3+len(y))

    if node is None:
        for y in ((),(2,)):
            yield (False,bool(y),False),update(node,0,0,(2,),y,4+2*len(y))
    else:
        for d in range(1,5):
            if ready and d%2:
                for mid in (2,4):
                    yield (False,True,False),update(node,d,1,(2,),(2,mid,2),6)
            for e in ((3,5) if d%2 else (2,4)):
                if e!=2:
                    yield (False,False,False),update(node,d,e,(2,),(4,),4)
                for mid in (2,4):
                    yield (False,True,False),update(node,d,e,(2,),(2,mid,2),6)
    for x,y,points in [((),(),3),((),(2,),4),((2,),(),3),((2,),(2,),5)]:
        if node is None:
            yield from normal(0,0,points)
            continue
        for d in range(2 if x else 4,5,2):
            for e in range(2 if y else 4,5,2):
                yield from normal(d,e,points)
                if x and y and preferred:
                    yield (False,True,False),update(node,d,e,x,y,6)
        for d in (1,3):
            if ready and y:
                yield from normal(d,1,points)
            for e in ((3,5) if y or prior else (5,)):
                if x and y and e>=5:
                    yield (False,True,False),update(node,d,e,x,y,6)
                price = 2 if d==1 and not x and not y else points
                yield from normal(d,e,price)


def check():
    work = [(None,(False,False,False))]
    keep = {p:[] for p in product((False,True),repeat=3)}
    for node,prior in work:
        if node is not None and node not in keep[prior]:
            continue
        for label,t in children(node,prior):
            if not any(covers(t,u) for u in keep[label]):
                keep[label] = [u for u in keep[label] if not covers(u,t)]
                keep[label].append(t)
                work.append((t,label))
    final = [(None,(False,False,False))]+[(node,p) for p in keep for node in keep[p]]
    count = 0
    for node,prior in final:
        for label,t in children(node,prior):
            assert any(covers(t,u) for u in keep[label])
            count += 1
    return len(final),count


if __name__=="__main__":
    print("surviving states, rechecked edges",check())

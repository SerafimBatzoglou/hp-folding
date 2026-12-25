"""S96. Recheck all successors in moving X coordinates on the S86 move table."""
from replay_prior_double import update, covers


def children(node,prior):
    for x,y,points in [((),(),3),((),(2,),4),((2,),(),3),((2,),(2,),5)]:
        if node is None:
            yield bool(x),update(node,0,0,x,y,points)
            continue
        for d in range(2 if x else 4,5,2):
            for e in range(2 if y else 4,5,2):
                yield bool(x),update(node,d,e,x,y,points)
        for d in (1,3):
            for e in ((3,5) if y or prior else (5,)):
                price = 2 if d==1 and not x and not y else points
                yield bool(x),update(node,d,e,x,y,price)


def check():
    work = [(None,False)]
    keep = {False:[],True:[]}
    for node,prior in work:
        if node is not None and node not in keep[prior]:
            continue
        for label,t in children(node,prior):
            if not any(covers(t,u) for u in keep[label]):
                keep[label] = [u for u in keep[label] if not covers(u,t)]
                keep[label].append(t)
                work.append((t,label))
    final = [(None,False)]+[(node,p) for p in keep for node in keep[p]]
    count = 0
    for node,prior in final:
        for label,t in children(node,prior):
            assert any(covers(t,u) for u in keep[label])
            count += 1
    return len(final),count


if __name__=="__main__":
    print("surviving states, rechecked edges",check())

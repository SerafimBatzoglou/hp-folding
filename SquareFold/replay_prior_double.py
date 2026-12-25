"""S93. Replay in center coordinates using the independent S86 move table."""
from replay_long_entry import next_moves, FLIP, covers


def update(node,d,e,x,y,charge):
    result = {}

    def visit(face,x,y,v):
        if len(x)<=1 and len(y)<=1 and v>=-12:
            masks = [face] if face>3 else [j for j in range(4) if j&face==j]
            for g in masks:
                key = g,x,y
                result[key] = max(result.get(key,-100),min(v,1))
        for g,a,b,h in next_moves(face,x,y):
            visit(g,a,b,v+2*(h//3))


    if node is None:
        visit(3,x,y,2-charge)
        if y:
            for face in (2,6):
                visit(face,x,(),4-charge)
        if x:
            for face in (1,7):
                visit(face,(),y,4-charge)
    else:
        for (face,u,w),v in node.items():
            if not d%2:
                visit(face,u+(d,)+x,w+(e,)+y,v-charge)
            elif all(not gaps or not gaps[0]%2 for gaps in (u,w)):
                a = d+min(2,sum(w))
                b = e+min(2,sum(u))
                visit(FLIP[face],(a,)+x,(b,)+y,v-charge)
    assert max(result.values())>=-1
    return result


def children(node,prior):
    for x in [(),(2,)]:
        for y in [(),(2,)]:
            if node is None:
                yield bool(y),update(node,0,0,x,y,2+(1+len(x))*(1+len(y)))
            else:
                if y or not x or prior:
                    for d in ((2,4) if x else (4,)):
                        for e in ((2,4) if y else (4,)):
                            cost = (6 if prior else 5) if x and y else 4 if x or y else 3
                            yield bool(y),update(node,d,e,x,y,cost)
                for d in [1,3]:
                    if y:
                        yield True,update(node,d,3,x,y,4+len(x))
                    elif not x:
                        for e in (3,5):
                            yield False,update(node,d,e,x,y,2 if d==1 else 1 if e==3 else 3)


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

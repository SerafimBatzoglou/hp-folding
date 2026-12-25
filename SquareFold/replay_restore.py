"""Independent S87 induction in center coordinates. S86 replay table, no solver imports."""
from itertools import product
from replay_long_entry import next_moves, FLIP, covers


def update(node,d,e,x,y,charge):
    result = {}

    def visit(face,x,y,v):
        if len(x)<=1 and len(y)<=1 and v>=-11:
            masks = [face] if face>3 else [j for j in range(4) if j&face==j]
            for g in masks:
                key = g,x,y
                result[key] = max(result.get(key,-100),min(v,2))
        for g,a,b,h in next_moves(face,x,y):
            visit(g,a,b,v+h)


    if node is None:
        visit(3,x,y,3-charge)
        if y:
            for face in (2,6):
                visit(face,x,(),6-charge)
        if x:
            for face in (1,7):
                visit(face,(),y,6-charge)
    else:
        for (face,u,w),v in node.items():
            if not d%2:
                visit(face,u+(d,)+x,w+(e,)+y,v-charge)
            elif all(not gaps or not gaps[0]%2 for gaps in (u,w)):
                a = d+min(2,sum(w))
                b = e+min(2,sum(u))
                visit(FLIP[face],(a,)+x,(b,)+y,v-charge)
    assert max(result.values())>=-2
    return result


def children(row):
    if row is None:
        for a,b in product([(),(2,)],repeat=2):
            yield update(None,0,0,a,b,4+len(a)+2*len(b)+len(a)*len(b))
        return
    for x in [(4,),(2,2),(4,2)]:
        for y in [(4,),(2,2),(4,2)]:
            yield update(row,x[0],y[0],x[1:],y[1:],3+len(x)*len(y)+len(y)-1)
    for d in [1,3]:
        yield update(row,d,5,(),(),4)
        yield update(row,d,5,(2,),(),5)
        yield update(row,d,3,(),(2,),6)
        yield update(row,d,3,(2,),(2,),8)
        yield update(row,d,3,(),(),3 if d==1 else 2)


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

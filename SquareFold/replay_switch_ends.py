"""S89 replay using the independent S86 geometry, normalizing the current X arm."""
from replay_long_entry import next_moves, FLIP, covers


def update(row,d,e,second):
    charge = 4 if second else 2 if d==1 else 1 if (d,e)==(3,3) else 3
    tail = (2,) if second else ()
    result = {}

    def visit(f,x,y,v):
        if max(len(x),len(y))<=1 and v>=-9:
            for g in ([f] if f>3 else [i for i in range(4) if i&f==i]):
                key = g,x,y
                result[key] = max(result.get(key,-100),min(v,1))
        for face,a,b,s in next_moves(f,x,y):
            visit(face,a,b,v+2*(s//3))

    if row is None:
        visit(3,(),tail,2-charge)
        if second:
            for face in (2,6):
                visit(face,(),(),4-charge)
    else:
        for (f,x,y),v in row.items():
            if d==4:
                visit(f,x+(4,),y+(e,)+tail,v-charge)
            elif all(not t or not t[0]%2 for t in (x,y)):
                visit(FLIP[f],(d+2*len(y),),(e+2*len(x),)+tail,v-charge)
    assert max(result.values())>=-1
    return result


def children(row):
    for pair in [False,True]:
        yield update(row,4,4,pair)
        if row is not None:
            for d in (1,3):
                yield update(row,d,3,pair)
                if not pair:
                    yield update(row,d,5,False)
    if row is not None:
        yield update(row,4,2,True)


def main():
    todo,keep = [None],[]
    for row in todo:
        if row is not None and row not in keep:
            continue
        for child in children(row):
            if not any(covers(child,u) for u in keep):
                keep = [u for u in keep if not covers(u,child)]
                keep.append(child)
                todo.append(child)
    count = 0
    for row in [None]+keep:
        for child in children(row):
            assert any(covers(child,u) for u in keep)
            count += 1
    print(1+len(keep),"states with root",count,"rechecked edges")


if __name__=="__main__":
    main()

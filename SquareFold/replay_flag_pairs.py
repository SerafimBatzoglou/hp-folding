"""Independent S90 induction with recursive consumption, no solver imports."""
from itertools import product
from replay_long_entry import next_moves, FLIP, covers
from replay_switch_ends import children
from replay_coupled_marks import edges


def advance(row,a,b,cost,mark):
    result,memo = {},{}
    limit = 2 if mark else 1

    def visit(f,x,y,v):
        if memo.get((f,x,y),-100)>=v:
            return
        memo[f,x,y] = v
        if max(len(x),len(y))<=limit and v>=-12:
            for g in ([f] if f>3 else [i for i in range(4) if i&f==i]):
                key = g,x,y
                result[key] = max(result.get(key,-100),min(v,1))
        if mark:
            for (i,j,g),w in edges(x,y,f).items():
                visit(g,x[i:],y[j:],v+w)
        else:
            for g,u,z,s in next_moves(f,x,y):
                visit(g,u,z,v+2*(s//3))

    if row is None:
        visit(3,a[1:],b[1:],2-cost)
        if len(a)==2:
            for f in (1,7):
                visit(f,(),b[1:],4-cost)
        if len(b)==2:
            for f in (2,6):
                visit(f,a[1:],(),4-cost)
    else:
        for (f,x,y),v in row.items():
            if not a[0]%2:
                visit(f,x+a,y+b,v-cost)
            elif all(not t or not t[0]%2 for t in (x,y)):
                visit(FLIP[f],(a[0]+2*len(y),2),(b[0]+2*len(x),2),v-cost)
    assert max(result.values())>=-1
    return result


def directed(row):
    yield from children(row)
    for d,e in ([(4,4)] if row is None else
                list(product([4,2],repeat=2))+[(1,3),(3,3)]):
        yield advance(row,(d,2),(e,2),5,False)


def symmetric(row):
    plain = [(4,),(4,2)]
    if row is not None:
        plain.append((2,2))
        for a in ((-4,),(2,-2),(4,-2)):
            for b in ((-4,),(-4,2)):
                yield advance(row,a,b,3+len(a)*len(b),True)
    for a,b in product(plain,repeat=2):
        yield advance(row,a,b,2+len(a)*len(b),True)


def check(generator):
    todo,keep = [None],[]
    for row in todo:
        if row is not None and row not in keep:
            continue
        for child in generator(row):
            if not any(covers(child,u) for u in keep):
                keep = [u for u in keep if not covers(u,child)]
                keep.append(child)
                todo.append(child)
    count = 0
    for row in [None]+keep:
        for child in generator(row):
            assert any(covers(child,u) for u in keep)
            count += 1
    return 1+len(keep),count


if __name__=="__main__":
    print("states and edges",check(directed),check(symmetric))

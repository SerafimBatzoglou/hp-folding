"""S91 independent replay in signed gap coordinates. No solver imports."""
from itertools import product
from replay_coupled_marks import edges, covers


def advance(node,a,b,extra):
    memo,result = {},{}
    cost = 2+len(a)*len(b)+extra

    def visit(x,y,f,v):
        if memo.get((x,y,f),-100)>=v:
            return
        memo[x,y,f] = v
        if max(len(x),len(y))<=2 and v>=-12:
            for g in ([f] if f>=6 else [g for g in range(4) if g&f==g]):
                key = x,y,g
                result[key] = max(result.get(key,-100),min(1,v))
        for (i,j,h),w in edges(x,y,f).items():
            visit(x[i:],y[j:],h,v+w)

    if node is None:
        visit(a[1:],b[1:],3,2-cost)
        if len(a)==2:
            for f in (1,7):
                visit((),b[1:],f,4-cost)
        if len(b)==2:
            for f in (2,6):
                visit(a[1:],(),f,4-cost)
    else:
        for (x,y,f),v in node.items():
            visit(x+a,y+b,f,v-cost)
    assert max(result.values())>=-1
    return result


def successors(node):
    ordinary = [(4,),(4,2)]
    if node is not None:
        ordinary.append((2,2))
        marked = [(-4,),(-4,2),(-2,2),(4,-2),(2,-2)]
        for x,y in product(marked,repeat=2):
            if (4,-2) in (x,y) and ((-2,2) in (x,y) or (-4,2) in (x,y)):
                continue
            yield advance(node,x,y,1+int(x[0]==-4 or y[0]==-4))
        for x in ordinary[1:]:
            yield advance(node,x,(-4,2),1)
            yield advance(node,(-4,2),x,1)
        for x,y in product([(-4,-2),(-2,-2)],repeat=2):
            yield advance(node,x,y,2)
    for x,y in product(ordinary,repeat=2):
        yield advance(node,x,y,0)


def check():
    pending,required = [None],[]
    for node in pending:
        if node is not None and node not in required:
            continue
        for t in successors(node):
            if any(covers(t,r) for r in required):
                continue
            required = [r for r in required if not covers(r,t)]
            pending.append(t)
            required.append(t)
    n = 0
    for node in [None]+required:
        for t in successors(node):
            assert any(covers(t,r) for r in required)
            n += 1
    return len(required)+1,n


if __name__=="__main__":
    print("states including root, closed edges",check())

"""Independent S88 replay by recursive consumption and closure of a minimal family."""
from functools import lru_cache
from itertools import product
from replay_bilateral import low, FLIP


# Negative length means the residue immediately before the destination is H.
def distance(t):
    return sum(map(abs,t))


def horizontal(x,y,f):
    def flags(arm):
        if distance(arm)==2:
            return True,0,0,int(arm[0]<0)
        return False,int(arm[0]==-2),int(arm[-1]<0),0

    def loops(s,u,w,t,free):
        if s:
            yield 1,0,t
        else:
            yield 0,u,u
            if free:
                yield 1,w,w

    a,c = flags(x),flags(y)
    if not a[0] and not c[0]:
        yield 3,2*(1+a[1]*c[1]+a[2]*c[2])
    if f&2 and (a[0] or f&1):
        yield 2*int(c[0]),2*(2+a[2]+c[1])
    if f&1 and (c[0] or f&2):
        yield int(a[0]),2*(2+c[2]+a[1])
    for (l,i,v),(r,j,w) in product(loops(*a,f&1),loops(*c,f&2)):
        yield l+2*r,2*(1+i+j+v*w)


@lru_cache(None)
def edges(x,y,f):
    out = {}
    for i in range(1,len(x)+1):
        for j in range(1,len(y)+1):
            def take(k,v):
                out[i,j,k] = max(v,out.get((i,j,k),0))

            if f<4:
                for k,v in horizontal(x[:i],y[:j],f):
                    take(k,v)
            for t in range(1,j+int(f>=6)):
                for k,v in low(f,distance(x[:i]),distance(y[:t]),distance(y[t:j])):
                    take(k,v)
            for t in range(1,i+int(f>=6)):
                for k,v in low(FLIP[f],distance(y[:j]),distance(x[:t]),distance(x[t:i])):
                    take(FLIP[k],v)
    return out


def advance(node,a,b):
    memo,result = {},{}
    cost = (3 if len(a)==len(b)==1 else 2+len(a)*len(b)) + 2*int(a[0]<0)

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
    units = [(4,),(4,2)]
    if node is not None:
        units.append((2,2))
        for b in units:
            for j in range(len(b)):
                yield advance(node,(-4,),b[:j]+(-b[j],)+b[j+1:])
    for x,y in product(units,repeat=2):
        yield advance(node,x,y)


def covers(a,b):
    return all(a.get(k,-100)>=v for k,v in b.items())


def check():
    pending,required = [None],[]
    count = 0
    for node in pending:
        if node is not None and node not in required:
            continue
        for t in successors(node):
            count += 1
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
    return len(required)+1,n,count


if __name__=="__main__":
    print("states with root, closed edges, explored edges",check())

"""Independent S83 verifier. Even move table from the S82 replay, no solver imports."""
from functools import lru_cache
from itertools import product
from replay_bilateral import FLIP, low


def routes(f,d,e,r):
    assert d%2 == e%2 and r%2 == 0
    if not d%2:
        yield from low(f,d,e,r)
    elif f<4:
        if not r:
            yield 3,2
            if f==3:
                yield 0,6
        else:
            yield 6,4
            if d>=5:
                yield 2*(r==2),4
            if f&2:
                yield 3 if r==2 else 1,4
    elif f==7:  # previous bottom on the right, next center on the left
        if r:
            yield 2*(r==2),4
        if e>=5:
            yield (6 if r else 3),2+2*bool(r)


@lru_cache(None)
def continuations(a,b,f):
    out = {}
    for i in range(1,len(a)+1):
        for j in range(1,len(b)+1):
            for first in range(1,j+1):
                for k,g in routes(f,sum(a[:i]),sum(b[:first]),sum(b[first:j])):
                    out[i,j,k] = max(g,out.get((i,j,k),0))
            for first in range(1,i+1):
                for k,g in routes(FLIP[f],sum(b[:j]),sum(a[:first]),sum(a[first:i])):
                    key = i,j,FLIP[k]
                    out[key] = max(g,out.get(key,0))
    return out


def transition(node,a,b):
    goal = (3,4,6)[len(a)+len(b)-2]
    result = {}
    memo = {}

    def go(x,y,f,v):
        if memo.get((x,y,f),-100)>=v:
            return
        memo[x,y,f] = v
        if max(len(x),len(y))<=2 and v>=-12:
            fs = [f] if f>=6 else [i for i in range(4) if i&f==i]
            for g in fs:
                key = (x,y,g)
                result[key] = max(result.get(key,-100),min(1,v))
        for (i,j,h),w in continuations(x,y,f).items():
            go(x[i:],y[j:],h,v+w)

    if node is None:
        go(a[1:],b[1:],3,2-goal)
        if len(a)==2:
            for f in (1,7):
                go((),b[1:],f,4-goal)
        if len(b)==2:
            for f in (2,6):
                go(a[1:],(),f,4-goal)
    else:
        for (x,y,f),v in node.items():
            if a[0]==3:
                if (x and x[0]%2) or (y and y[0]%2):
                    continue
                first = 3+min(2,sum(x))
                second = 3+min(2,sum(y))
                go((first,)+a[1:],(second,)+b[1:],f,v-goal)
            else:
                go(x+a,y+b,f,v-goal)
    assert max(result.values())>=-1
    return result


def following(bits,node):
    for turn in (True,False):
        if not turn and node is None:
            continue

        def choices(used):
            if turn:
                yield (3,),True
                yield (3,2),False
            else:
                if not used:
                    yield (2,),True
                yield (2,2),used
                yield (4,),True
                yield (4,2),False

        for (a,p),(b,q) in product(choices(bits[0]),choices(bits[1])):
            yield (p,q),transition(node,a,b)


def stronger(a,b):
    return all(a.get(k,-100)>=v for k,v in b.items())


def main():
    active = {bits:[] for bits in product((True,False),repeat=2)}
    queue = [((True,True),None)]
    count = 0
    for bits,node in queue:
        if node is not None and node not in active[bits]:
            continue
        for label,new in following(bits,node):
            count += 1
            if any(stronger(new,old) for old in active[label]):
                continue
            active[label] = [old for old in active[label] if not stronger(old,new)]
            active[label].append(new)
            queue.append((label,new))
    final = [queue[0]]+[(bits,v) for bits in active for v in active[bits]]
    edges = 0
    for bits,node in final:
        for label,new in following(bits,node):
            assert any(stronger(new,old) for old in active[label])
            edges += 1
    print(len(final),"states with root",edges,"rechecked edges",count,"search edges")


if __name__=="__main__":
    main()

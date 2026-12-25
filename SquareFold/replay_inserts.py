"""S105. Independent calculation in the physical two-arm coordinates of S83."""
from itertools import product
from replay_swing import continuations, stronger


def after(node, x, y, change, cost):
    result, seen = {}, {}

    def close(a, b, f, v):
        if seen.get((a,b,f),-100) >= v:
            return
        seen[a,b,f] = v
        if max(len(a),len(b))<=2 and v>=-12:
            for g in ([f] if f>=6 else [j for j in range(4) if j&f==j]):
                key = a,b,g
                result[key] = max(result.get(key,-100),min(v,1))
        for (i,j,g),w in continuations(a,b,f).items():
            close(a[i:],b[j:],g,v+w)

    if node is None:
        close(x[1:],y[1:],3,2-cost)
        if len(x)==2:
            for f in (1,7):
                close((),y[1:],f,4-cost)
        if len(y)==2:
            for f in (2,6):
                close(x[1:],(),f,4-cost)
    else:
        for (a,b,f),v in node.items():
            if change:
                if (a and a[0]%2) or (b and b[0]%2):
                    continue
                close((5 if a else 3,)+x[1:],(5 if b else 3,)+y[1:],f,v-cost)
            else:
                close(a+x,b+y,f,v-cost)
    return result


def children(mode,node):
    # 0 base, 1 a single reversed pair alone, 2 other reversed endings.
    for a,b in product([(4,),(4,2)]+([(2,2)] if not mode and node else []),repeat=2):
        yield 0,after(node,a,b,bool(mode),2+len(a)*len(b))
    if mode:
        for x,y in product((2,4),repeat=2):
            yield 2,after(node,(x,),(y,),False,2)
    else:
        yield 1 if node is None else 2,after(node,(4,),(4,),True,4)


def replay():
    bank = [[],[],[]]
    queue = [(0,None)]
    for mode,node in queue:
        if node and node not in bank[mode]:
            continue
        for i,s in children(mode,node):
            assert max(s.values())>=(-2 if i==1 else -1)
            if any(stronger(s,t) for t in bank[i]):
                continue
            bank[i] = [t for t in bank[i] if not stronger(t,s)]+[s]
            queue.append((i,s))
    final = [queue[0]]+[(i,s) for i,l in enumerate(bank) for s in l]
    n = 0
    for mode,node in final:
        for i,s in children(mode,node):
            assert max(s.values())>=(-2 if i==1 else -1)
            assert any(stronger(s,t) for t in bank[i])
            n += 1
    return len(final),n


if __name__=="__main__":
    print("states with root, replayed transitions",replay())

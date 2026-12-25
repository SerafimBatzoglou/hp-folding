"""S112. Independent S83 replay in absolute left/right coordinates."""
from itertools import product
from replay_swing import continuations, stronger


def extend(node,left,right,change,weight):
    result,memo = {},{}

    def visit(x,y,f,v):
        k = x,y,f
        if memo.get(k,-100)>=v:
            return
        memo[k] = v
        if max(len(x),len(y))<=2 and v>=-12:
            for g in ([f] if f>=6 else [j for j in range(4) if j&f==j]):
                key = x,y,g
                result[key] = max(result.get(key,-100),min(v,1))
        b = tuple(map(abs,y))
        for (i,j,g),w in continuations(x,b,f).items():
            visit(x[i:],y[j:],g,v+w)
        if not y or y[0]!=-6 or f==7:
            return
        for i in range(1,len(x)+1):
            if x[0]%2 or sum(x[:i])<4:
                continue
            for j in range(1,len(y)):
                if y[j]==2:
                    visit(x[i:],y[j+1:],6,v+6)
                    if f<=3:
                        visit(x[i:],y[j+1:],0,v+6)

    if node is None:
        visit(left[1:],right[1:],3,2-weight)
        if len(left)==2:
            for f in (1,7):
                visit((),right[1:],f,4-weight)
        if len(right)==2:
            for f in (2,6):
                visit(left[1:],(),f,4-weight)
    else:
        for (x,y,f),v in node.items():
            if change:
                if (x and x[0]%2) or (y and y[0]%2):
                    continue
                visit((5 if x else 3,)+left[1:],(5 if y else 3,)+right[1:],f,v-weight)
            else:
                visit(x+left,y+right,f,v-weight)
    return result


def children(mode,node):
    # 0 regular base, 1 tagged base, 2 isolated first reversal, 3 other reversed.
    base = [(4,),(4,2)]
    allowed = base+([(2,2)] if mode<=1 and node else [])
    for a,b in product(base if mode==1 else allowed,allowed):
        yield 0,extend(node,a,b,mode>=2,2+len(a)*len(b))
    if node and mode<=1:
        yield 1,extend(node,(4,),(-6,2),False,5)
    if mode>=2:
        for x,y in product((2,4),repeat=2):
            yield 3,extend(node,(x,),(y,),False,2)
    elif mode==0:
        yield 2 if node is None else 3,extend(node,(4,),(4,),True,4)


def replay():
    bank = [[],[],[],[]]
    queue = [(0,None)]
    for mode,node in queue:
        if node and node not in bank[mode]:
            continue
        for i,s in children(mode,node):
            assert max(s.values())>=(-2 if i==2 else -1)
            if any(stronger(s,t) for t in bank[i]):
                continue
            bank[i] = [t for t in bank[i] if not stronger(t,s)]+[s]
            queue.append((i,s))
    final = [queue[0]]+[(i,s) for i,l in enumerate(bank) for s in l]
    n = marked = 0
    for mode,node in final:
        for i,s in children(mode,node):
            assert max(s.values())>=(-2 if i==2 else -1)
            assert any(stronger(s,t) for t in bank[i])
            n += 1
            marked += i==1
    print("final states, edges, marked",len(final),n,marked)


if __name__=="__main__":
    replay()

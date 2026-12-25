"""S114. Independent long-gap replay in absolute left/right coordinates."""
from itertools import product
from replay_swing import continuations, stronger


def extend(node,left,right,change,weight,*,short=False):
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
        b = tuple(t if t>0 else 6 for t in y)
        for (i,j,g),w in continuations(x,b,f).items():
            visit(x[i:],y[j:],g,v+w)
        if not y or y[0]>0 or f==7:
            return
        for i in range(1,len(x)+1):
            # In S117 only, permit a horizontal start at X advance four.
            d = sum(x[:i])
            if x[0]%2 or d<(6 if y[0]==-1 and (not short or f==6) else 4):
                continue
            if y[0]==-1:
                for j in range(1,len(y)+1):
                    visit(x[i:],y[j:],3 if f in (2,3) else 1,v+4)
            for j in range(1,len(y)):
                if y[j]==2:
                    visit(x[i:],y[j+1:],6,v+6)
                    if f<=3 and (y[0]!=-1 or d>=6):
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
                if (x and x[0]%2) or (y and y[0]>0 and y[0]%2):
                    continue
                visit((5 if x else 3,)+left[1:],(5 if y else 3,)+right[1:],f,v-weight)
            else:
                visit(x+left,y+right,f,v-weight)
    return result


def twice(node,entry):
    # S115. Index 6 is the vertical frontier with the left site low.
    middle = extend(node,(4,),(4,2),False,4)
    result = extend(middle,(4,),(entry,2),False,5)
    for (x,y,f),v in node.items():
        if f==7 or (x and x[0]%2) or (y and y[0]>0 and y[0]%2):
            continue
        for g in ([6] if f==6 else [0,6]):
            k = (),(),g
            result[k] = max(result.get(k,-100),min(1,v+1))
    return result


def children(mode,node,joined,wide):
    # 0 base, 1 base preceding a possible singleton, 2 short-offset tag,
    # 3 general tag with X double, 4 general tag with single X,
    # 5 lone reversed opening, 6 other reversed.
    pending = mode in (2,3,4)
    same = node is not None and mode<5
    normal = [(4,),(4,2)]
    right = normal+([(2,2)] if same else [])
    left = list(right) if mode!=2 else list(normal)
    if same:
        left.append((6,))
    for x,y in product(left,right):
        eligible = len(x)==1 and (x[0]==6 or y[0]==2)
        yield int(eligible),extend(node,x,y,mode>=5,2+len(x)*len(y))
    if same:
        yield 2,extend(node,(4,),(-6,2),False,5)
        yield 3,extend(node,(6,2),(-1,2),False,7)
        yield 4,extend(node,(6,),(-1,2),False,5)
        if joined:
            yield 4,twice(node,2)
        if wide:
            yield 2,twice(node,4)
        if mode in (1,4):
            yield 4,extend(node,(6,),(-1,),False,4)
    if mode>=5:
        for x,y in product((2,4),repeat=2):
            yield 6,extend(node,(x,),(y,),False,2)
    elif not pending:
        yield 5 if node is None else 6,extend(node,(4,),(4,),True,4)


def replay(joined=False,wide=False):
    bank = [[] for _ in range(7)]
    queue = [(0,None)]
    for mode,node in queue:
        if node and node not in bank[mode]:
            continue
        for i,s in children(mode,node,joined,wide):
            assert max(s.values())>=(-2 if i==5 else -1)
            if any(stronger(s,t) for t in bank[i]):
                continue
            bank[i] = [t for t in bank[i] if not stronger(t,s)]+[s]
            queue.append((i,s))
    final = [queue[0]]+[(i,s) for i,l in enumerate(bank) for s in l]
    n = marked = paired = extended = 0
    for mode,node in final:
        extended += int(wide and node is not None and mode<5)
        paired += int(joined and node is not None and mode<5)
        for i,s in children(mode,node,joined,wide):
            assert max(s.values())>=(-2 if i==5 else -1)
            assert any(stronger(s,t) for t in bank[i])
            n += 1
            marked += i in (3,4)
    print("final states, transitions, general marks",len(final),n,marked-paired)
    if joined:
        print("joint transitions",paired)
    if wide:
        print("wide joint transitions",extended)


if __name__=="__main__":
    replay()

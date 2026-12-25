"""S119. Independent closure in physical arm order with recursively enumerated moves."""
from collections import defaultdict
from functools import cache
from replay_swing import continuations, stronger


@cache
def edges(left,right,mask):
    out = dict(continuations(left,right,mask))
    if mask<4 and left and left[0]%2==0:
        for i in range(1,len(left)+1):
            for j in range(1,len(right)+1):
                a,b = left[:i],right[:j]
                if min(sum(a),sum(b))>=4:
                    for side,gaps in enumerate((a,b)):
                        if 8 in gaps:  # marker, actual lower bound six
                            bit = 1<<side
                            end = 3 if mask&bit else 3-bit
                            out[i,j,end] = max(4,out.get((i,j,end),0))
                            if side and right[j:j+1]==(2,):
                                out[i,j+1,6] = 6
                            if not side and left[i:i+1]==(2,):
                                out[i+1,j,7] = 6
    return out


def advance(node,left,right,cost):
    result,visited = {},{}

    def go(x,y,f,v):
        if visited.get((x,y,f),-100)>=v:
            return
        visited[x,y,f] = v
        if max(len(x),len(y))<=2 and v>=-12:
            for g in ([f] if f>=6 else [j for j in range(4) if j&f==j]):
                k = x,y,g
                result[k] = max(result.get(k,-100),min(1,v))
        for (i,j,h),w in edges(x,y,f).items():
            go(x[i:],y[j:],h,v+w)

    if node is None:
        go(left[1:],right[1:],3,2-cost)
        if len(left)==2:
            for f in (int(left[1]==2),7):
                go((),right[1:],f,4-cost)
        if len(right)==2:
            for f in (2*int(right[1]==2),6):
                go(left[1:],(),f,4-cost)
    else:
        for (x,y,f),v in node.items():
            if left[0]%2:
                if (x and x[0]%2) or (y and y[0]%2):
                    continue
                a = (5 if x else left[0],)+left[1:]
                b = (5 if y else right[0],)+right[1:]
                go(a,b,f,v-cost)
            else:
                go(x+left,y+right,f,v-cost)
    assert max(result.values())>=0
    return result


def follow(key,node):
    # mode is 0 at root, 1 for B, 2 for C, 3 for free A, 4 for A4, 5 for A entering over a hook.
    mode,last,side = key
    for turn in ((True,) if not mode else (False,True)):
        reverse = side!=turn
        for cost in (3,4,6):
            for d in ((5 if mode==2 else 3,) if turn else (2,4)):
                for e in ((3,) if turn else (8,4,2)):
                    if e==4 and (mode==4 or mode==5 and cost==3):
                        continue
                    if e==2 and (mode<3 or cost!=4):
                        continue
                    for tail in (((2,),(4,)) if cost==6 else ((),)):
                        a,b = (d,)+tail,(e,2)
                        if (2,2) in tuple(zip((last,)+a,a)):
                            continue
                        new = {3:1,6:2,4:3+e//4}[cost],a[-1],reverse
                        left,right = (b,a) if reverse else (a,b)
                        yield new,advance(node,left,right,cost)


def main():
    active = defaultdict(list)
    root = ((0,0,True),None)
    todo = [root]
    count = 0
    for key,node in todo:
        if node is not None and node not in active[key]:
            continue
        for k,r in follow(key,node):
            count += 1
            if any(stronger(r,t) for t in active[k]):
                continue
            active[k] = [t for t in active[k] if not stronger(t,r)]
            active[k].append(r)
            todo.append((k,r))
    num = 0
    cert = [root]+[(k,r) for k,rows in active.items() for r in rows]
    for key,node in cert:
        for k,r in follow(key,node):
            assert any(stronger(r,t) for t in active[k])
            num += 1
    print(len(cert),"states with root",num,"rechecked edges",count,"search edges")


if __name__=="__main__":
    main()

"""S120. Generate whole cluster sizes, use the independent S119 physical-arm replay."""
from collections import defaultdict
from replay_cluster_pairs import advance, stronger


def centers(state,mode):
    left,prev = state
    if left:
        yield 2,(left-1,prev)
        return
    for size in range(1,3+(mode=="B")):
        if size==3 and prev!=(1,1) or size>=2 and 3 in prev:
            continue
        yield 4,(size-1,(prev[1],size) if mode=="B" else (1,1))


def partners(state,mode):
    # -3 means at least three further steps in the cluster.
    left,short = state
    if left==-3:
        yield 2,(-3,short)
        yield 2,(2,short)
    elif left:
        yield 2,(left-1,short)
    else:
        if not short and mode=="A":
            yield 4,(1,(2,))
        yield 4,(2,(2,3) if short==(2,) else ())
        yield 4,(-3,())


def feeds(arm,cstate,pstate,mode,turn):
    for d,xstate in centers(cstate,mode):
        for e,mid in partners(pstate,mode):
            if turn:
                d,e = 3,3
            if not turn and mid[0]==0:
                yield (d,),(e,),(arm,xstate,None)
            for r,y in partners(mid,mode):
                yield (d,),(e,r),(arm,xstate,y)


def following(key,node,mode):
    # arm is the physical arm of X, with the opening chosen by symmetry.
    arm = key[0] if key else False
    for change in ((True,False) if key and key[2] is not None else (True,)):
        args = (not arm,(0,(1,1)),(0,())) if change else key
        for x,y,newkey in feeds(*args,mode,change):
            a,b = (x,y) if newkey[0] else (y,x)
            yield newkey,advance(node,a,b,2*len(y))


def close(mode):
    live = defaultdict(list)
    todo = [(None,None)]
    tested = 0
    for key,row in todo:
        if row is not None and row not in live[key]:
            continue
        for k,new in following(key,row,mode):
            tested += 1
            if any(stronger(new,r) for r in live[k]):
                continue
            live[k] = [r for r in live[k] if not stronger(r,new)]
            live[k].append(new)
            todo.append((k,new))
    cert = [(None,None)]+[(key,r) for key,rows in live.items() for r in rows]
    edges = 0
    for key,row in cert:
        for k,new in following(key,row,mode):
            assert any(stronger(new,r) for r in live[k])
            edges += 1
    print(mode,len(cert),"states including root",edges,"rechecked edges",tested,"search edges")


if __name__=="__main__":
    for mode in "AB":
        close(mode)

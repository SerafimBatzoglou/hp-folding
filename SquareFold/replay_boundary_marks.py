"""Independent S73 replay on ordered pairs of actual masks, with no dominance rule."""

from functools import lru_cache
from itertools import product
from check_ledger import options

# Rows and columns are unmarked, first only, last only, both, HPH, HHH.
first = (
    (0,1,1,2,0,0),
    (1,2,2,3,1,1),
    (1,2,2,3,1,1),
    (2,3,3,4,2,2),
    (0,1,1,2,0,0),
    (0,1,1,2,0,1)
)
second = (
    (0,1,1,1,0,0),
    (1,2,2,3,1,1),
    (1,2,2,3,1,1),
    (1,3,3,4,2,2),
    (0,1,1,2,0,0),
    (0,1,1,2,0,1)
)


@lru_cache(None)
def moves(pair,mask):
    a,b = pair
    if max(a,b)<6:
        return tuple(options(pair,mask))
    out = list(options((a%6,b%6),mask))
    if a in (4,5) or b in (4,5):
        return tuple(out)
    # Only the near choice when possible and the joint far move.
    # This is enough even without the other options in the optimizer.
    l,r = mask
    if a==b:
        out.append(((False,False),3))
        if l and r:
            out.append(((True,True),3))
        else:
            out.append(((l,r),2))
    elif a==6:
        out.append(((l,True),1))
    else:
        out.append(((True,r),1))
    return tuple(out)


def run(cap,table):
    clear = (True,True)
    start = ((clear,clear,0),)
    todo = [(u,v,start) for u in range(cap+1) for v in range(cap+1)]
    seen = set(todo)
    edges = 0
    for u,v,rows in todo:
        for pair in product(range(len(table)),repeat=2):
            i,j = pair
            a,b = u+1-2*(i in (4,5)),v+1-2*(j in (4,5))
            overflow = int(a>cap)+int(b>cap)
            fee = int(overflow>0 if cap==1 else overflow==1)
            ask = 1+table[i][j]-fee
            out = {}
            for s,t,old in rows:
                for p,d in moves(pair,s):
                    for q,e in moves(pair,t):
                        new = old+d+e-ask
                        if new>=-2 and new>out.get((p,q),-3):
                            out[p,q] = min(2,new)
            assert max(out.values())>=0
            key = (max(0,min(a,cap)),max(0,min(b,cap)),
                   tuple(sorted((p,q,w) for (p,q),w in out.items())))
            if key not in seen:
                seen.add(key)
                todo.append(key)
            edges += 1
    print("capacity",cap,len(todo),"states",edges,"transitions",flush=True)


def hooks():
    for r,base,last in ((1,first,(1,1,1,2,0,0,5)),
                        (2,second,(1,1,1,1,0,0,5)),
                        (0,second,(1,1,1,1,0,0,5))):
        run(r,tuple(row+(v,) for row,v in zip(base,last))+(last,))


if __name__=="__main__":
    run(1,first)
    run(2,second)

"""S108. Recount the unmarked bonus, draw the two blocks and exercise the solver."""
from collections import Counter
from itertools import groupby,product
from random import Random
from bilateral import cuts,groups,price
from matched_edges import label,bonus
from audit_concentration import check_walk,C as walks
import concentration
import solve
import swing

C = Counter()


def physical_product(X,Y,n):
    x = {i for g in X for i in g}
    y = {j for h in Y for j in h}
    A = {g for g in X if len(g)==2 and g[0]-2 not in x
         and g[0]-1 in y and g[1]-1 in y}
    B = {h for h in Y if len(h)==2 and all(j+1 not in x for j in h)}
    openings = extra = 0
    for seq in cuts(X,Y):
        for rank,(g,h) in enumerate(seq):
            if g in A and h in B:
                assert (h[0]-g[0])%n>4
                if rank:
                    assert bonus(label(g,x,y,1),label(h,y,x,-1))>=1
                    extra += 1
                else:
                    openings += 1
    assert extra+openings==len(A)*len(B)
    assert openings<=len(A)+len(B)
    C["product bonuses"] += extra
    C["opening losses"] += openings


def arc(w,n,block,Y):
    # Read X forward. Read outside Y's backwards, forming their units afresh.
    first,last = block[0][0],block[-1][-1]
    outside = sorted((j for j in Y if 1<(first-j)%n<(first-last)%n-1),
                     key=lambda j:(first-j)%n)
    # A block used here contains at least two distinct sites.
    partners = groups(outside)
    selected = [q for q,g in enumerate(partners) if len(g)==2][:len(block)]
    if len(selected)<len(block):
        selected += [q for q,g in enumerate(partners) if len(g)==1][:len(block)-len(selected)]
    chosen = [partners[q] for q in sorted(selected)]
    ids = [q for q,g in enumerate(block) if len(g)==2][:len(chosen)]
    ids += [q for q,g in enumerate(block) if len(g)==1][:len(chosen)-len(ids)]
    plan = list(zip([block[q] for q in sorted(ids)],chosen,strict=True))
    charge = sum(price(i,j) for i,j in plan)
    return charge//2,plan


def check(w,draw):
    sites = [i for i,c in enumerate(w) if c=="H"]
    start = next((j for j,i in enumerate(sites) if (sites[j-1]-i)%2),None)
    if start is None:
        return
    n = len(w)+4+len(w)%2
    C["words"] += 1
    W = swing.search(w)[0]//2
    runs = [[],[]]
    for p,part in groupby(sites[start:]+sites[:start],key=lambda i:i%2):
        isolated = [i for i in part if i-1 not in sites and i+1 not in sites]
        if isolated:
            runs[p].append(isolated)
    for p in (0,1):
        left,right = ([i for i in sites if i%2==q] for q in (p,1-p))
        X,Y = groups(left),groups(right[::-1])
        a,x,y,k = len(X),len(left)-len(X),len(right)-len(Y),2*len(Y)-len(right)
        physical_product(X,Y,n)
        centers = []
        for i in left:
            if not centers or i-centers[-1]>=4:
                centers.append(i)
        missed = sum(i not in centers and (i-1 in right or i+1 in right) for i in left)
        assert len(centers)==a
        for part in runs[p]:
            assert W>=min(2*y,2*len(part)-x+missed)
            C["X comparisons"] += 1
        if a<4:
            continue
        for part in runs[1-p]:
            goal = min((4*(a//2)-k-2)//2,(len(right)+len(part)+x)//2)
            if goal<max(3*x,1):
                continue
            blocks = sorted(X,key=lambda g:(g[0]-part[-1])%n)
            b = a//2
            val,plan = max(arc(w,n,side,right) for side in (blocks[:b],blocks[b:]))
            assert W>=val>=goal,(w,p,part,goal,val,W)
            C["Y comparisons"] += 1
            if draw and plan:
                assert check_walk(w,swing.fold(w,plan))>=val
                C["block folds"] += 1


def integrated(rng):
    for m,n,target in [(32,32,23),(32,33,23),(33,34,24)]:
        for extra in ([0] if m==n else [0,2,25]):
            for j in range(5):
                bits = [0]*m+[1]*(n+extra)
                rng.shuffle(bits)
                w = ""
                for bit in bits:
                    w += "P"*((len(w)-bit)%2+2*rng.randrange(1+j%3))+"H"
                if j%2:
                    w = w[::-1]
                empty = [(i,0) for i in range(len(w))]
                assert check_walk(w,concentration.improve(w,empty))>=target
                C["solver steps"] += 1
                if not extra and not j:
                    assert check_walk(w,solve.best(w))>=target
                    C["full calls"] += 1


if __name__=="__main__":
    for n in range(1,13):
        for letters in product("HP",repeat=n):
            check("".join(letters),True)
    rng = Random(108)
    for j in range(220):
        # Lots of Y doubles, some X doubles and clusters of consecutive H's.
        w = ""
        for i in range(rng.randrange(2,6)):
            for c in range(rng.randrange(2,8)):
                w += "HPPP" if rng.randrange(5) else "HPHPPP"
            w += "P"+"HP"*rng.randrange(1,9)+"P"
            w += "HHHHPP"*rng.randrange(2)
        check(w,j%4==0)
    integrated(rng)
    print(dict(C),dict(walks))

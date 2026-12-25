"""S109. Test slot inequalities, marked credits, and physical walks."""
from collections import Counter
from itertools import groupby,product
from random import Random
from bilateral import groups,cuts
from matched_edges import label,bonus
from audit_concentration import check_walk,C as W
from check_slots import slots
from audit_blocks import arc
from replay_slots import upper,two
import concentration
import solve
import swing

C = Counter()


def audit_product(X,Y,n):
    # Count the product and all noninitial bonuses on the actual units.
    left = {i for g in X for i in g}
    right = {i for g in Y for i in g}
    A = {g:label(g,left,right,1) for g in X}
    B = {g:label(g,right,left,-1) for g in Y}
    q = sum(i-1 in right for i in left)
    z = sum(i[1]-1==j[1] for i in X for j in Y if len(i)==len(j)==2)

    def tags(T):
        return [sum(a in cls for a in T.values()) for cls in
                [(8,9),(5,),(6,7),(3,4),(8,)]]
    f,c,i,a,l = tags(A)
    g,d,j,b,m = tags(B)
    y = sum(len(Y0)==2 for Y0 in Y)
    r,s = q-f,q-g
    # On physical units use the *actual* singleton counts.
    second = f*g+a*(s-j)+(f+c)*b+l*d+c*m
    pred = r*s-c*j-d*i+second+j*list(A.values()).count(3)+i*list(B.values()).count(3)
    gross = sum(bonus(t,u) for t in A.values() for u in B.values() if min(t,u)>=3)
    assert pred<=gross
    actual = 0
    for seq in cuts(X,Y):
        for pos,(v,w) in enumerate(seq):
            dist = (w[0]-v[0])%n
            if dist<=2*(len(v)+len(w)-2):
                actual += 2 if dist==1 else 3+int(min(A[v],B[w])>=8)
            elif pos:
                actual += bonus(A[v],B[w])
    spare = max(0,y-s)
    assert actual>=pred+2*z-2*(r+s)+max(0,l*spare-l-spare)
    C["products"] += 1
    C["second-second"] += z


def audit(w,draw):
    sites = [i for i,c in enumerate(w) if c=="H"]
    start = next((j for j,i in enumerate(sites) if (sites[j-1]-i)%2),None)
    if start is None:
        return
    C["words"] += 1
    n = len(w)+4+len(w)%2
    weight,plan = swing.search(w)
    value = weight//2
    if draw:
        assert check_walk(w,swing.fold(w,plan))>=value
    runs = [[],[]]
    for p,part in groupby(sites[start:]+sites[:start],key=lambda i:i%2):
        isolated = [i for i in part if i-1 not in sites and i+1 not in sites]
        if isolated:
            runs[p].append(isolated)
    for p in (0,1):
        X,Y = ([i for i in sites if i%2==q] for q in (p,1-p))
        left,right = groups(X),groups(Y[::-1])
        audit_product(left,right,n)
        a,x,y,k = len(left),len(X)-len(left),len(Y)-len(right),2*len(right)-len(Y)
        if a>=4:
            for part in runs[1-p]:
                order = sorted(left,key=lambda g:(g[0]-part[-1])%n)
                for need in range(min(2*a,len(Y)+x),max(3*x-1,0),-1):
                    size = (2*need+k+5)//4
                    if a<=size or size<2:
                        continue
                    short = a-size
                    if a<2*size and (x+2*short-a+1)//2+4*short<2*need+k+2:
                        continue
                    cap = 2*(need-1)-len(Y)-x+int(a-2*size+1<=x)
                    if len(part)<=cap:
                        continue
                    choices = range(size,short+1) if a>=2*size else (short,size)
                    if min(choices)<2:
                        continue
                    val,block = max(arc(w,n,g,Y) for z in choices
                                    for g in (order[:z],order[z:]))
                    assert value>=val>=need
                    C["whole blocks"] += 1
                    C["short side"] += int(a<2*size)
                    if draw and block:
                        assert check_walk(w,swing.fold(w,block))>=val
                    break

        # Examine all pairs of cuts of the list of doubles outside each run.
        centers = []
        for i in X:
            if not centers or i-centers[-1]>=4:
                centers.append(i)
        keep = set(centers)&{i for part in runs[p] for i in part}
        for part in runs[p]:
            selected = keep.intersection(part)
            if not selected:
                continue
            r = len(selected)
            pivot = part[-1]
            positions = sorted((g[0]-pivot)%n for g in right if len(g)==2)
            counts = Counter(sum(pos<(i-pivot)%n for pos in positions)
                             for i in keep if i not in selected)
            for i in range(y+1):
                s = 0
                for j in range(i,y+1):
                    s += counts[j]
                    h = max(min(s,i+y-j),min(r+s,max(i,y-j)),
                            min(r,i)+min(s,y-j),min(s,i)+min(r,y-j))
                    assert value>=2*h,(w,p,r,i,j,s,y,value)
                    C["slot intervals"] += 1
            h = value//2+1
            if y>=h:
                assert r<h and slots(y,h,r)>=len(keep)
                C["active slot bounds"] += 1


def tables():
    for y in range(1,17):
        for h in range(1,y+1):
            bound = max(h-1,2*(2*(h-1)-y),2*(h-1)-(y+1)//2)
            assert two(y,h)<=bound
            for r in range(h):
                assert upper(y,h,r)<=slots(y,h,r)
                C["slot bounds"] += 1


def integrated(rng):
    for m,n,t in [(27,29,20),(28,28,20),(29,29,21),(29,30,21),(30,31,22),(31,31,22)]:
        for extra in ([0] if m==n else [0,4,18]):
            for j in range(4):
                last = int(m!=27)
                colors = [0]*(m-2+last)+[1]*(n+extra-last)
                rng.shuffle(colors)
                w = "H"
                for col in colors+[last]:
                    w += "P"*((len(w)-col)%2+2*rng.randrange(j+1))+"H"
                if j%2:
                    w = w[::-1]
                path = concentration.improve(w,[(i,0) for i in range(len(w))])
                assert check_walk(w,path)>=t
                C["solver steps"] += 1
                if j==1 and not extra:
                    assert check_walk(w,solve.best(w))>=t
                    C["full calls"] += 1


if __name__=="__main__":
    tables()
    for n in range(1,13):
        for w in product("HP",repeat=n):
            audit("".join(w),n<=8)
    rng = Random(109)
    for j in range(160):
        w = ""
        for i in range(rng.randrange(1,6)):
            w += "HPPP"*rng.randrange(1,5)+"P"+"HP"*rng.randrange(3,11)+"P"
            w += "HHPP"*rng.randrange(4)
        audit(w,True)
    for x in range(1,7):
        for a in range(11,23):
            w = "HPHPPP"*x+"HPPP"*(a-x)+"P"+"HP"*9+"HPPP"*3
            audit(w,True)
    integrated(rng)
    print(dict(C),dict(W))

"""S91. Literal directed backbone incidences, product cuts and physical walks."""
from collections import Counter
from itertools import product
from random import Random
from audit_coupled_marks import inspect, stats
from audit_restore import grouping
from check_matched_edges import labels, TYPES
import matched_edges as me

counts = Counter()


def allowed():
    # An unrequested mark may be present. Compute the best certified sublabel
    # for each of the hundred literal label pairs.
    def covers(i,k):
        return (len(TYPES[i])==len(TYPES[k]) and
                all(d==e and a>=b for (d,a),(e,b) in zip(TYPES[i],TYPES[k])))
    for i,j in product(range(10),repeat=2):
        price = max(w for a,b,w in labels(False) if covers(i,a) and covers(j,b))
        assert price>=me.bonus(i,j)
        if min(i,j)>=3 and {i,j}!={5,6}:
            assert me.bonus(i,j)>=1+int(min(i,j)>=8)
        if i==3 and j>=3 or j==3 and i>=3:
            assert me.bonus(i,j)==2


def classify(units,marked,d):
    types = {}
    for i,g in enumerate(units):
        short = (g[0]-units[i-1][-1])*d==2
        bits = tuple(int(a in marked) for a in g)
        if len(g)==1:
            assert not short
            h = 3*bits[0]
        else:
            h = {(0,0):1,(1,0):4,(0,1):6,(1,1):8}[bits]+short
        types[g] = h
    return types


def check(w,x,y,draw):
    if not x or not y:
        return
    n = len(w)+4+len(w)%2
    X,Y = grouping(x),grouping(y[::-1])
    ix,iy = {a:g for g in X for a in g},{a:g for g in Y for a in g}
    E = [(j+1,j) for j in y if j+1 in ix]
    q = len(E)
    u = q+sum(j-1 in ix for j in y)
    A = classify(X,{a for a,b in E},1)
    B = classify(Y,{b for a,b in E},-1)
    for a,b in E:
        if A[ix[a]]==5:
            assert B[iy[b]] in (3,4,8)
        if B[iy[b]]==5:
            assert A[ix[a]] in (3,4,8)
    for data in (A,B):
        assert q==sum((i>=3)+(i>=8) for i in data.values())
    gross = sum(me.bonus(i,j) for i in A.values() for j in B.values())
    assert gross*16>=7*q*q
    raw = first = dropped = score = 0
    seen = set()
    plans = list(me.plans(x,y,n))
    best = max(plans,key=lambda t:t[0],default=None)
    for trial in plans:
        v,h,pairs = trial
        price = 0
        for i,(g,t) in enumerate(pairs):
            assert (g,t) not in seen
            seen.add((g,t))
            price += 2+len(g)*len(t)
            bonus = me.bonus(A[g],B[t])
            if i:
                a,b = pairs[i-1]
                assert ((g[0]-a[-1])%n==2)==(TYPES[A[g]][0][0]==2)
                assert ((b[-1]-t[0])%n==2)==(TYPES[B[t]][0][0]==2)
                raw += bonus
                price += bonus
                counts["improved"] += bool(bonus)
            else:
                first += bonus
        assert price==h
        score += v
        if trial is best or draw:
            assert inspect(w,me.fold(w,h,pairs))>=v
    for g,t in product(X,Y):
        if (g,t) not in seen:
            assert (t[0]-g[0])%n<=2*(len(g)+len(t)-2)
            dropped += me.bonus(A[g],B[t])
    assert raw+first+dropped==gross
    for threshold in (3,8):
        R = {g for g,h in A.items() if h>=threshold}
        S = {g for g,h in B.items() if h>=threshold}
        opened = sum(p[0][0] in R and p[0][1] in S for _,_,p in plans)
        overlap = sum((a,b) not in seen for a,b in product(R,S))
        assert opened<=len(R)+len(S) and overlap<=min(len(R),len(S))
    assert 16*raw>=7*q*q-48*q
    assert 2*score>=len(x)*len(y)+2*len(X)*len(Y)-len(X)-len(Y)-2*u+raw
    counts.update({"orders":1,"cuts":len(plans),"credits":raw,"incidences":q})
    counts["incompatible"] += sum({a,b}=={5,6} for a,b in product(A.values(),B.values()))


def examples():
    for m in (17,22,24,25,44,45,66,67,83,84,158,159,255,256,319,320):
        for M in (m+1,me.threshold(m)):
            w = "HH"*m+"HP"*(M-m)
            v = inspect(w,me.candidate(w))
            if M==me.threshold(m):
                assert 4*v>=3*(m+1)
            else:
                assert 100000*v>=34601*(2*m+2)-150000


def main():
    allowed()
    for size in range(4,11):
        for letters in product("HP",repeat=size):
            w = ''.join(letters)
            x,y = [[i for i in range(j,size,2) if w[i]=="H"] for j in (0,1)]
            check(w,x,y,True)
            check(w,y,x,True)
    rng = Random(791133)
    for t in range(450):
        n = rng.randrange(18,120)
        p = rng.uniform(.42,1)
        w = ''.join("H" if rng.random()<p else "P" for i in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.92] for j in (0,1)]
        check(w,x,y,t%67==0)
        check(w,y,x,t%67==0)
        inspect(w,me.candidate(w))
    for s in ("H","HHHHP","HPHHHP","HHPPHHHHH","HHHHPPPHHHHPHP"):
        w = (s*120)[:120]
        x,y = [[i for i in range(j,len(w),2) if w[i]=="H"] for j in (0,1)]
        check(w,x,y,False)
        check(w,y,x,False)
    print(counts)
    examples()
    print(stats)


if __name__=="__main__":
    main()

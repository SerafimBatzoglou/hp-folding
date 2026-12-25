"""Finite consistency checks for the added approximation and the common reduction."""
from itertools import product
from collections import Counter
from random import Random

def select(w,diag):
    h=[[i for i,x in enumerate(w) if x and i%2==j] for j in range(2)]
    m=(max if diag else min)(map(len,h))
    if m<8:
        candidates=[i for i,x in enumerate(w) if x]
        for i in candidates:
            for j in reversed(candidates):
                if j-i<2:break
                if diag or (j-i)%2:return [(i,j)],m
        return [],m
    n=m//2
    if diag:a=b=max(h,key=len)
    else:a,b=sorted(h,key=lambda v:v[n-1])
    pivot=a[n-1]
    left=a[:n][::-1][1::2]
    right=[j for j in b if j>pivot][:n][1::2]
    assert len(left)==len(right) and 8*len(left)>=m
    return list(zip(left,right)),m

def walk(w,diag):
    pairs,m=select(w,diag)
    if not pairs:
        assert not any(w[i] and w[j] and (diag or (j-i)%2)
                       for i in range(len(w)) for j in range(i+2,len(w)))
        return [(i,0) for i in range(len(w))],0,0
    l,r=pairs[0]
    g=r-l
    a=g//2
    seam=[(-x,0) for x in range(a+1)]+[(x,1) for x in range(-a+(g%2==0),1)]
    def side(j):
        arm=[(0,j)]
        for p,q in zip(pairs,pairs[1:]):
            d=abs(q[j]-p[j]); assert d>=4 and d%2==0
            b=d//2
            x,y=arm[-1];s=2*j-1
            arm.extend((x,y+s*t) for t in range(1,b))
            arm.extend((x+1,y+s*t) for t in reversed(range(b)))
            arm.append((x+2,y))
        t=pairs[-1][j] if j==0 else len(w)-pairs[-1][j]-1
        x,y=arm[-1]
        return arm+[(x+d+1,y) for d in range(t)]
    ans=side(0)[:0:-1]+seam+side(1)[1:]
    for t,(i,j) in enumerate(pairs):
        assert ans[i]==(2*t,0) and ans[j]==(2*t,1) and w[i] and w[j] and j-i>=2
    return ans,len(pairs),m*(12 if diag else 6)

def test(w,diag):
    z,k,upper=walk(w,diag)
    assert len(z)==len(w)==len(set(z))
    st={(0,1),(1,0),(0,-1),(-1,0)}
    if diag:st.update({(1,1),(-1,-1)})
    assert all((c-a,d-b) in st for (a,b),(c,d) in zip(z,z[1:]))
    hyd={p:i for i,p in enumerate(z) if w[i]}
    score=sum(hyd.get((x+u,y+v),-1)>i+1 for (x,y),i in hyd.items() for u,v in st)
    assert score>=k and 96*score>=upper
    if diag:
        assert all(sum(t*t for t in (u-v,u,v))==2 for u,v in st)
    return k

def torus():
    # Independent enumeration on the punctured 18 by 18 torus.
    V=list(product(range(18),repeat=2))
    def add(a,b):return tuple((x+y)%18 for x,y in zip(a,b))
    def edge(x,y):return tuple(sorted((x,y)))
    edges={edge(x,add(x,a)) for x in V for a in [(1,0),(0,1),(1,-1)]}
    for i in (0,6,12):
        mid=[(i+1,0),(i,1),(i+1,1)]
        for j in range(3):edges.remove(edge(mid[j],mid[(j+1)%3]))
    inc={e:[] for e in edges}
    for x,y in edges:
        for z in V:
            if edge(x,z) in edges and edge(y,z) in edges:inc[x,y].append(tuple(sorted((x,y,z))))
    assert Counter(map(len,inc.values()))=={1:18,2:945}
    faces=set(t for l in inc.values() for t in l)
    assert len(faces)==636
    adj={f:set() for f in faces}
    for l in inc.values():
        if len(l)==2:
            a,b=l;adj[a].add(b);adj[b].add(a)
    seed=next(l[0] for l in inc.values() if len(l)==1)
    sign={seed:1}; todo=[seed]
    while todo:
        a=todo.pop()
        for b in adj[a]:
            if b not in sign:sign[b]=-sign[a];todo.append(b)
            assert sign[a]!=sign[b]
    assert len(sign)==len(faces)
    assert all(sign[l[0]]==1 for l in inc.values() if len(l)==1)
    assert Counter(sign.values())=={1:321,-1:315}
    print('Torus verified, 636 faces, 945 internal and 18 boundary edges.')

if __name__=='__main__':
    torus()
    rng=Random(314328)
    for diag in [False,True]:
        counts=Counter(test(w,diag) for n in range(16) for w in product([0,1],repeat=n))
        print('Diagonal',diag,'exhaustive',sum(counts.values()))
        for _ in range(2500):
            n=rng.randrange(16,401);p=rng.random()
            test([rng.random()<p for _ in range(n)],diag)
        print('2500 longer cases passed')
    for a,b,bp,c,ap,cp in product([0,1],repeat=6):
        ab={a,2+b};bc={3-bp,4+c};ac={ap,2,3,4+cp}
        assert (ab|bc==ac)==(a==ap and b==bp and c==cp)
    print('All 64 comparisons passed.')

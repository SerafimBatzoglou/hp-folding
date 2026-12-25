"""S118. Test the token inequalities, the sharpness examples and physical walks."""
from itertools import product
from random import Random

import swing
from check_run_covers import bound, matches

rng = Random(118)


def separated(w):
    # Exact cardinality from a cyclic interval recurrence, including cuts
    # inside runs. No run compression, vertex covers or unit prices.
    n = len(w)
    short = prev = [0]*n
    for d in range(1,n):
        row = [max(prev[i],prev[(i+1)%n],
                   short[(i+1)%n]+int(w[i]!=w[(i+d)%n])) for i in range(n)]
        short,prev = prev,row
    return max(prev)


def words():
    count = 0
    for n in range(2,16):
        for rest in product((0,1),repeat=n-1):
            w = (0,)+rest
            r = sum(x<y for x,y in zip(w,w[1:]+w[:1]))
            if 0<r<=5:
                a = sum(w)
                f = separated(w)
                assert f>=matches(5,a,n-a)
                if r<=4:
                    assert f>=matches(4,a,n-a)
                count += 1
    for k,s in ((4,7),(5,9),(6,11)):
        run = [2*k-1,k]+[1]*(2*k-3)+[k]
        w = tuple(i%2 for i,t in enumerate(run) for _ in range(t))
        assert len(w)==2*(3*k-2) and sum(w)==3*k-2 and separated(w)==s
        if k>4:
            assert s<matches(k-1,sum(w),sum(w))
    print(count,"token words and three sharpness tests")


def make(r,m,e,mode):
    def parts(n):
        piv = [0]+sorted(rng.sample(range(1,n),r-1))+[n]
        return [b-a for a,b in zip(piv,piv[1:])]
    labels = [s for x,y in zip(parts(m),parts(m+e)) for s in ([0]*x+[1]*y)]
    # Place the linear seam inside a run when all 2r boundaries should be HH.
    starts = [i for i in range(len(labels)) if labels[i-1]==labels[i]]
    i = rng.choice(starts) if starts and mode==1 else rng.randrange(len(labels))
    labels = labels[i:]+labels[:i]
    w = "P"*rng.randrange(2)+"H"
    for x,y in zip(labels,labels[1:]):
        if x==y:
            step = rng.choice([2,2,2,4,6]) if x else rng.choice([2,4,4,8])
        else:
            step = rng.choice([3,5,9]) if mode==0 else 1 if mode==1 else rng.choice([1,3,5])
        w += "P"*(step-1)+"H"
    return w+"P"*rng.randrange(2)


def check(w,r):
    H = [i for i,x in enumerate(w) if x=="H"]
    pairs = [(i-1,i) for i in H if i and w[i-1]=="H"]
    u = len(pairs)
    assert u<=2*r
    A,B = sorted(([i for i in H if i%2==p] for p in (0,1)),key=len)
    m,M = len(A),len(B)
    if m<u:
        return 0
    rng.shuffle(pairs)
    # Order the sites to remove, ignoring repeated endpoints and padding
    # either list with unused positions. Slices vary monotonically.
    def order(s,edges):
        return list(dict.fromkeys([i for edge in edges for i in edge if i in s]+s))
    a,b = order(A,pairs),order(B,pairs[::-1])

    def units(v):
        remaining=sorted(v)
        count=0
        while remaining:
            j=remaining.pop()
            if remaining and remaining[-1]==j-2:
                remaining.pop()
            count+=1
        return count

    lower=0
    for i in range(u+1):
        x,y = a[i:],b[u-i:]
        selected=sorted(x+y)
        assert all(q-p>=2 for p,q in zip(selected,selected[1:]))
        s,t=units(x),units(y)
        if i:
            assert oldx-s in (0,1) and t-oldy in (0,1)
        oldx,oldy=s,t
        lower=max(lower,bound(r,len(x),len(y),s,t))

    value,plan = swing.search(w)
    assert value>=lower
    walk = swing.fold(w,plan)
    def contact(i,j):
        x,y=walk[i]
        a,b=walk[j]
        return abs(a-x)+abs(b-y)==1
    assert len(set(walk))==len(walk)==len(w)
    assert all(contact(i,i+1) for i in range(len(w)-1))
    score=sum(contact(i,j) for i in H for j in H if j>i+1)
    assert score>=value//2
    if m>=(58 if r==4 else 102) or (m>=26 and not pairs):
        assert 8*score>=3*(2*m+1+(M>m))
    return 1


if __name__=="__main__":
    words()
    tests=0
    for r in (4,5):
        for m in (12,17,26,29,30,34,58 if r==4 else 102):
            for e in (0,1):
                for mode in range(3):
                    tests += check(make(r,m,e,mode),r)
    print(tests,"drawings with independent contact counts")

"""S100. Independent run formulas and exact tests on stationary supports."""
from fractions import Fraction as Q
from itertools import product


CREDIT = ((2,2,2,2,2,2,2),
          (2,2,2,1,2,2,2),
          (2,2,1,0,1,2,1),
          (2,1,0,1,1,1,1),
          (2,2,1,1,1,2,1),
          (2,2,2,1,2,2,2),
          (2,2,1,1,1,2,2))


def arm(n,c,l,r):
    marks = []
    g = j = b = 0
    for i in range(c,n+1,2):
        tail = (n-i)//2+(r if (n-i)%2==0 else 0)
        if tail%2:
            if i:
                marks.append((8 if i+2<=n else 4)+int(i>1))
            continue
        if i:
            j += 1
            b += i==n
            g += i>=2
            if i==1:
                marks.append(3)
            if i==2:
                marks.append(6+int(l>0))
        elif l>0:
            g += ((n+1)//2+(r if n%2 else 0))%2
    return tuple(sorted(marks)),g,j,b


def profile(n,c,l,r):
    e = c^(n%2)
    a,g,j,b = arm(n,c,l,r)
    d,_,k,t = arm(n,e,r,l)
    return (a,arm(n,1-e,r,l)[0],d,arm(n,1-c,l,r)[0],g,j+k,b+t)


def vectors():
    out = {((9,),)*4+(1,2,0)}
    for c,l,r in product(range(2),range(6),range(6)):
        for n in range(1,25):
            a = profile(n,c,l,r)
            if n<=12:
                out.add(a)
            else:
                h = profile(n-4,c,l,r)
                assert a==tuple(z+(9,) for z in h[:4])+(h[4]+1,h[5]+2,h[6])
    return out


def stationary(M,I):
    # Solve M x = v 1, sum x = 1. A singular system cannot be
    # needed at a minimizer chosen with smallest possible support.
    n = len(I)
    A = [[M[i][j] for j in I]+[Q(-1),Q(0)] for i in I]
    A.append([Q(1)]*n+[Q(0),Q(1)])
    for j in range(n+1):
        p = next((i for i in range(j,n+1) if A[i][j]),None)
        if p is None:
            return
        A[j],A[p] = A[p],A[j]
        A[j] = [x/A[j][j] for x in A[j]]
        for i in range(n+1):
            if i!=j and A[i][j]:
                A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[j])]
    if all(r[-1]>0 for r in A[:-1]):
        assert A[-1][-1]>=1,(I,A[-1][-1])


def check(M):
    keep = set(range(len(M)))
    while True:
        for i in sorted(keep,reverse=True):
            if any(i!=j and all(M[i][k]>=M[j][k] for k in keep) for j in keep):
                keep.remove(i)
                break
        else:
            break

    def search(I,P):
        if I:
            stationary(M,I)
        count = int(bool(I))
        while P:
            i = P.pop()
            count += search(I+[i],[j for j in P if 2*M[i][j]<M[i][i]+M[j][j]])
        return count
    return len(keep),search([],sorted(keep))


def main():
    V = sorted(vectors())
    print(len(V),"profiles")
    for p,q,f,h,weights in [(2,4,1,7,(1,0,0)),(13,13,1,8,(0,1,0)),
                             (2,3,47,1,(10,2,3))]:
        def price(x):
            return sum(i*j for i,j in zip(x[4:],weights))
        def one(x,y):
            return sum(CREDIT[i-3][j-3] for i in x for j in y)
        def both(x,y):
            return p*one(x[0],y[1])+q*one(x[2],y[3])
        A = [a for a in V if price(a)]
        M = [[Q((both(x,y)+both(y,x))*f,2*h*price(x)*price(y))
              for y in A] for x in A]
        print(weights,len(A),check(M),flush=True)


if __name__=="__main__":
    main()

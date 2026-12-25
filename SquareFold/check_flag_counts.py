"""S90 finite surplus calculation and quartic Bernstein certificates."""
from fractions import Fraction
from math import comb


def finite():
    inventories = survivors = tests = 0
    for m in range(17,256):
        n = (123*m+99)//100+11
        if m==18:
            assert n==34  # S87
            continue
        t = (3*m+2)//4
        for N,L in [(m,n),(n,m)]:
            for x in range(N//2+1):
                a = N-x
                for b in range((L+1)//2,min(L,a)+1):
                    inventories += 1
                    k = 2*b-L
                    J = N*L+2*a*b-(2*t+1)*(a+b)
                    D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                    if J>2*min(L+2*x,N+2*(L-b)) or D>4*L:
                        continue
                    for p in range(max(0,(D+3)//4),L+1):
                        u = min(p+2*x,N+2*(L-b))
                        h = sum(max(0,v-x)*max(0,v-3) for v in [p//2,(p+1)//2])
                        if J+h>2*u:
                            continue
                        survivors += 1
                        for i in range(min(a-b,b)+1):
                            for j in range(i+1):
                                if 2*J+i*max(0,i-3)+j*max(0,j-3)>4*u:
                                    break
                                tests += 1
                                q = min(x,b)-k
                                r = max(0,q-i)*max(0,q-j)+max(0,k-i)*max(0,k-j)+i*j
                                assert D+r>4*u+2*x,(m,n,N,L,a,b,p,i,j)
    return inventories,survivors,tests


def matrix():
    # Lagrange basis at j/4, expressed in degree-four Bernstein coordinates.
    M = [[] for t in range(5)]
    for j in range(5):
        p = [Fraction(1)]
        for i in range(5):
            if i==j:
                continue
            q = [0]*(len(p)+1)
            for l,c in enumerate(p):
                q[l] -= i*c/(j-i)
                q[l+1] += 4*c/(j-i)
            p = q
        for t,row in enumerate(M):
            z = sum(c*comb(t,i)/comb(4,i) for i,c in enumerate(p))*72
            assert z.denominator==1
            row.append(int(z))
    return M


MATRIX = matrix()


def transform(xs):
    return [sum(x*t for x,t in zip(xs,row)) for row in MATRIX]


def polys(m,k,z,mode):
    N,L = m+(mode==1)*z,m+(mode==2)*z
    h,w = 75*m//1000,47*m//1000
    t = 173*(N+L+z)//250-16*z//5
    if mode>=3:
        N = (123*m//100 if mode==3 else 27*m//22)+11*z
        h,w = 3*m//20,0
        t = 3*m//2+2*z
    s = L+k
    P,D = 2*N*L-(4*L+8*N)*z-t*s,t-s-4*z
    E = L+s-t+5*z-h
    F = s*s+(4*L+10*N)*z-2*h*(N-k)+h*h-2*w*k+w*w
    T,B = P*E-D*F,3*z*E+(h+w)*D
    A,C = 2*E+D,4*E-(1 if mode>=3 else 2)*D
    return A,C,T*A-B*B,T*C-B*B


def proof(mode):
    m = 11000*2**28
    stack = [(0,m//2,0,m//(256 if mode==3 else 512))]
    count = 0
    while stack:
        l,r,u,v = stack.pop()
        count += 1
        assert l<r and u<v and (r-l)%4==0 and (v-u)%4==0
        assert u%250==0 and (v-u)%1000==0
        values = [polys(m,l+(r-l)*i//4,u+(v-u)*j//4,mode)
                  for i in range(5) for j in range(5)]
        def positive(data):
            grid = [transform(data[t:t+5]) for t in range(0,25,5)]
            return all(min(transform(row))>0 for row in zip(*grid))
        if all(positive(data) for data in zip(*values)):
            continue
        t,z = (l+r)//2,(u+v)//2
        stack.extend((a,b,c,d) for a,b in [(l,t),(t,r)] for c,d in [(u,z),(z,v)])
    return count


if __name__=="__main__":
    print("quartic boxes",[proof(i) for i in range(5)])
    print("inventories, residual incidence counts and flag counts",finite())

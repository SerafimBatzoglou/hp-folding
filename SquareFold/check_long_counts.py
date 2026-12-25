"""S86. Finite cases and bivariate cubic positivity via exact Bernstein coefficients."""
from itertools import product


def ceil(a,b):
    return -((-a)//b)


def finite():
    count = extra = 0
    worst = last = (0,)
    for m in range(17,128):
        for n in (m,m+1,ceil(127*m,100)+11):
            wide = n>m+1
            for x,y in product(range(m//2+1),range(n//2+1)):
                a,b = m-x,n-y
                v = ceil(m*n+2*a*b-a-b-2*min(n+2*x,m+2*y),2*(a+b))
                for A,B,L in ((a,b,n),(b,a,m)):
                    if A<B:
                        continue
                    k = 2*B-L
                    q = 2*A*L-2*B*B+k*k-2*L
                    v = max(v,ceil(3*q+k*(2*A-L)-4*A,6*A))
                    if wide:
                        v = max(v,ceil(q,2*A))
                if wide:
                    extra += 1
                    assert 4*v>=3*(m+1)
                else:
                    count += 1
                    u = m+n+1
                    worst = max(worst,(12*u-35*v,m,n,x,y))
                    if 3*v<=u:
                        last = (m,n,x,y)
                    if m>=90:
                        assert 218*v>=73*u
    assert worst[0]<=63 and last[0]<90
    return count,extra,worst,last


def polynomials(d,k,z,i,j):
    # Multiply the normalized variables by d. T is 35 times twice the target.
    L = d+j*z
    if i==-1:
        N = 127*d//100+11*z
        T = 35*(3*d//2+z)
    else:
        N = d+i*z
        T = 24*(N+L+z)-126*z
    P = 70*(N*L-2*z*L-4*z*N)-(T+35*z)*(L+k)
    A = 2*(T-105*z-35*(L+k))
    E = 420*L+140*k-280*z-6*T
    F = 105*(L+k)**2-210*k*k+70*k*L+420*z*L
    return E,2*P-A*(L+k),P*E-A*F


def transform(w,x,y,z):
    return (6*w,18*x-9*y-5*w+2*z,18*y-9*x-5*z+2*w,6*z)


def proof(i,j):
    s = 3*100*2**16
    stack = [(0,129*s,0,s)]
    visited = 0
    while stack:
        l,r,u,v = stack.pop()
        visited += 1
        assert (r-l)%3==(v-u)%3==0 and l<r and u<v
        mesh = [polynomials(128*s,l+x*(r-l)//3,u+y*(v-u)//3,i,j)
                for x,y in product(range(4),repeat=2)]
        def positive(col):
            rows = [transform(*col[h:h+4]) for h in range(0,16,4)]
            return all(min(transform(*t))>0 for t in zip(*rows))
        if all(positive(c) for c in zip(*mesh)):
            continue
        a,b = (l+r)//2,(u+v)//2
        stack.extend((h,t,w,z) for h,t in [(l,a),(a,r)] for w,z in [(u,b),(b,v)])
    return visited


if __name__=="__main__":
    print("finite",finite())
    print("cubic boxes",[proof(i,j) for i,j in [(0,0),(1,0),(0,1),(-1,0)]])

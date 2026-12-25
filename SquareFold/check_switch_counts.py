"""S89 finite proof. Integer counts and exact square-root floors."""
from fractions import Fraction as Z
from math import isqrt


def finite():
    rows = [0,0]
    tested = 0
    for m in range(17,256):
        for n in (m,m+1,(5*m+3)//4+11):
            wide = n>m+1
            if wide and m==18:
                assert n==(253*m+199)//200+11  # S87
                continue
            U = m+n+1
            if wide:
                t = (3*m+2)//4
            else:
                t = (125*U-isqrt(3125*U*U)-1-(364 if m<24 else 300))//200
                if m>=57:
                    t = max(t,(47*U-1)//140)
                if m>=112:
                    t = max(t,(17*U-1)//50)
            for N,L in ([(m,n),(n,m)] if n>m else [(m,n)]):
                for x in range(N//2+1):
                    a = N-x
                    for b in range((L+1)//2,min(L,a)+1):
                        rows[wide] += 1
                        J = N*L+2*a*b-(2*t+1)*(a+b)
                        cap = N+2*(L-b)
                        if J>2*min(cap,L+2*x):
                            continue
                        D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                        for p in range(max(0,(D+3)//4),L+1):
                            tested += 1
                            B = sum(max(0,v-x)*max(0,v-3) for v in (p//2,(p+1)//2))
                            assert J+B>2*min(cap,p+2*x),(m,n,t,N,L,x,b,p)
    return rows,tested


def coeff(mode,q):
    i,j = (0,0) if mode==0 else (1,0) if mode==1 else (0,1)
    N,L,t = (1,i),(1,j),(q,q*Z(1+i+j,2)-2)
    if mode==3:
        N,L,t=(Z(5,4),11),(1,0),(Z(3,2),2)
    def mul(A,B):
        c=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                c[i+j]+=a*b
        return tuple(c)
    def plus(*terms):
        return tuple(sum(u*p[i] for u,p in terms if i<len(p)) for i in range(max(len(p) for u,p in terms)))
    e=plus((2,L),(-1,t),(4,(0,1)))
    d=plus((1,t),(-1,L),(-8,(0,1)))
    p=plus((2,mul(N,L)),(-16,(0,)+N),(-24,(0,0,1)),(-1,mul(t,L)))
    f=plus((1,mul(L,L)),(8,(0,)+N),(24,(0,0,1)))
    return [plus((1,mul(e,p)),(-1,mul(d,f))),plus((1,p),(-1,mul(t,e)),(-2,mul(L,d)),(1,f)),plus((2,L),(-1,t),(-1,d))]


def coefficients():
    # Reduce modulo q^2-5q+5 using evaluations at -1,0,1.
    for mode in range(4):
        result = []
        for a,b,c in zip(*(coeff(mode,Z(q)) for q in [-1,0,1])):
            row = []
            for u,v,w in zip(a,b,c):
                k = (u+w)/Z(2)-v
                row.append((v-5*k,(w-u)/Z(2)+5*k))
            result.append(row)
        for q in (Z(1381,1000),Z(1382,1000)):
            for row in result:
                low = [a+b*q for a,b in row]
                i = next(i for i,t in enumerate(low) if t)
                assert low[i]+sum(min(0,t)/256**j for j,t in enumerate(low[i+1:],1))>0
    print("Cubic coefficients verified")


if __name__=="__main__":
    coefficients()
    print("ordinary, surplus inventories and residual counts",finite())

"""S87 arithmetic in double counts. Cubic Bernstein certificates and integer bounds."""
from check_long_counts import ceil, transform


def finite():
    regular = surplus = 0
    for m in list(range(17,128))+list(range(284,311)):
        for n in ([m,m+1,ceil(253*m,200)+11] if m<128 else [m,m+1]):
            for x in range(m//2+1):
                for y in range(n//2+1):
                    a,b = m-x,n-y
                    if a<b:
                        A,B,N,L = b,a,n,m
                    else:
                        A,B,N,L = a,b,m,n
                    u = min(n+2*x,m+2*y)
                    e,k = N-A,2*B-L
                    v = ceil(m*n+2*a*b-a-b-2*u,2*(a+b))
                    q = 2*A*L-2*B*B+k*k
                    t = 3*q+k*(2*A-L)-4*A
                    v = max(v,ceil(3*(t-6*u-3*e)+2*min(e,B)**2,18*A),
                            ceil(t-6*L,6*A),ceil(q-2*L,2*A))
                    if n>m+1:
                        surplus += 1
                        assert 4*v>=3*(m+1)
                    else:
                        regular += 1
                        assert 100000*v>=34297*(m+n+1)-185000
                        if m>=284:
                            assert 50*v>=17*(m+n+1)
    return regular,surplus


def polys(m,k,z,i,j):
    # Each comparison scaled by the same positive factor C.
    C = 900000
    L = m+j*z
    if i==-1:
        N = 253*m//200+11*z
        R = C*(3*m+2*z)//4
        h = 3*m//20
    else:
        N = m+i*z
        R = 9*(34297*(N+L+z)-185000*z)
        h = m//12
    P = C*(N*L-(2*L+4*N)*z)-(2*R+C*z)*(L+k)//2
    D = 2*R-C*(3*z+L+k)
    w = 5*C*z-4*C*h//9
    E = C*(2*L)+C*(2*k-4*z)//3-2*R+w
    F = C*(L+k)**2//2-C*k*k+C*k*L//3+2*C*L*z+w*N+2*C*h*h//9
    return E,2*P-D*(L+k),P*E-D*F


def proof(i,j):
    scale = 3*600*2**18
    stack = [(0,129*scale,0,scale)]
    count = 0
    while stack:
        l,r,u,v = stack.pop()
        count += 1
        assert (r-l)%3==(v-u)%3==0 and l<r and u<v
        grid = [polys(128*scale,l+(r-l)*a//3,u+(v-u)*b//3,i,j)
                for a in range(4) for b in range(4)]
        def positive(data):
            rows = [transform(*data[t:t+4]) for t in range(0,16,4)]
            return all(min(transform(*p))>0 for p in zip(*rows))
        if all(positive(col) for col in zip(*grid)):
            continue
        s,t = (l+r)//2,(u+v)//2
        stack.extend((a,b,c,d) for a,b in [(l,s),(s,r)] for c,d in [(u,t),(t,v)])
    return count


if __name__=="__main__":
    print("boxes",[proof(i,j) for i,j in ((0,0),(1,0),(0,1),(-1,0))])
    print("finite",finite())

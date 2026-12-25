"""S91. Exact inventory and Bernstein checks. Run with assertions enabled."""
from fractions import Fraction as Q
from math import comb, isqrt
from collections import Counter


def cases():
    for m in range(17,320):
        if m<256:
            for n in (m,m+1):
                U = m+n+1
                loss = 110000 if m>=84 else 125000 if m>=25 else 150000
                t = (34601*U-loss-1)//100000
                for low,c,d in [(45,47,140),(84,17,50),(159,343,1000)]:
                    if m>=low:
                        t = max(t,(c*U-1)//d)
                yield m,n,t
        yield m,(1227*m+999)//1000+(8 if m<67 else 7),(3*m+2)//4


def finite():
    stats = Counter()
    for m,n,t in cases():
        for N,L in ([(m,n),(n,m)] if m!=n else [(m,m)]):
            for a in range((N+1)//2,N+1):
                x = N-a
                for b in range((L+1)//2,min(L,a)+1):
                    stats['inventories'] += 1
                    k = 2*b-L
                    J = N*L+2*a*b-(2*t+1)*(a+b)
                    # 7u^2 - 224u + 64J <= 0
                    disc = 112**2-448*J
                    if disc<0:
                        continue
                    hi = (112+isqrt(disc))//7
                    assert 7*(hi+1)**2-224*(hi+1)+64*J>0
                    hi = min(hi,N+2*(L-b),L+2*x)
                    D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                    Q0 = 2*a*L-2*b*b+k*k-2*a*t
                    lo = max(0,(D+3)//4,(Q0+1)//2)
                    if lo>min(hi,L) or J>2*hi:
                        continue
                    # Largest p consistent with the weaker S88 comparisons.
                    for p in range(min(hi,L),lo-1,-1):
                        u = min(hi,p+2*x)
                        B = sum(max(0,l-x)*max(0,l-3) for l in (p//2,(p+1)//2))
                        if J+B<=2*u:
                            break
                    else:
                        continue
                    stats['remaining'] += 1
                    for i in range(min(a-b,b,u)+1):
                        if 2*J+i*max(0,i-3)>4*u:
                            break
                        for j in range(min(i,u-i)+1):
                            if 2*J+i*max(0,i-3)+j*max(0,j-3)>4*u:
                                break
                            stats['flags'] += 1
                            r = min(x,b)-k
                            R = max(0,r-i)*max(0,r-j)+max(0,k-i)*max(0,k-j)+i*j
                            assert D+R>4*u+2*x,(m,n,t,N,L,a,b,p,u,i,j)
    return stats


def matrix(d):
    """Scaled conversion from samples at j/d to degree d Bernstein coefficients."""
    M = [[] for _ in range(d+1)]
    for j in range(d+1):
        P = [Q(1)]
        for i in range(d+1):
            if i!=j:
                R = [0]*(len(P)+1)
                for v,h in enumerate(P):
                    R[v] -= i*h/(j-i)
                    R[v+1] += d*h/(j-i)
                P = R
        for t,line in enumerate(M):
            line.append(sum(h*comb(t,i)/comb(d,i) for i,h in enumerate(P)))
    return [[int(x*scale) for x in line] for line in M
            for scale in [product(x.denominator for x in line)]]


def product(seq):
    r = 1
    for h in seq:
        r *= h
    return r


def values(m,k,z,mode):
    assert m%100000==0 and z%100000==0
    if mode==3:
        N,L = 1227*m//1000+7*z,m
        t = 3*m//2+2*z
        h,w,c = 3*m//20,0,48
    else:
        N,L = m+(mode==1)*z,m+(mode==2)*z
        t = 34601*(N+L+z)//50000-6*z//5
        h,w,c = 75*m//1000,47*m//1000,76
    s = L+k
    P,D = 2*N*L-t*s,t-s
    E = L+s-t+z-h
    F = s*s+2*N*z-2*h*(N-k)+h*h-2*w*k+w*w
    T = P*E-D*F
    G = (m-c*z)*E
    B = 3*z*G+(h+w)*D*m
    U = (4*m+3*c*z)*E+4*m*D
    for A in (2*G+D*m,4*G-(1 if mode==3 else 2)*D*m):
        yield A
        # 7 c E (A*T-B^2) - 8 z A U^2, homogenized to degree seven.
        yield 7*c*E*(m*A*T-B*B)-8*z*A*U*U


def proof(mode):
    d = 7
    M = matrix(d)
    def transform(x):
        return [sum(u*v for u,v in zip(r,x)) for r in M]
    def positive(v):
        rows = [transform(v[i:i+d+1]) for i in range(0,len(v),d+1)]
        return all(min(transform(col))>0 for col in zip(*rows))
    m = 100000*7*5*2**27
    boxes = [(0,9*m//16,0,m//(320 if mode==3 else 256))]
    for l,r,u,v in boxes:
        assert l<r and u<v and (r-l)%d==0 and (v-u)%d==0
        data = [tuple(values(m,l+(r-l)*i//d,u+(v-u)*j//d,mode))
                for i in range(d+1) for j in range(d+1)]
        if all(positive(x) for x in zip(*data)):
            continue
        assert (l+r)%2==(u+v)%2==0
        t,p = (l+r)//2,(u+v)//2
        boxes.extend((a,b,x,y) for a,b in [(l,t),(t,r)] for x,y in [(u,p),(p,v)])
    return len(boxes)


if __name__=="__main__":
    print("Bernstein boxes",[proof(i) for i in range(4)])
    print(finite())

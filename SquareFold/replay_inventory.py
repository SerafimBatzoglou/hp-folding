"""S111. Check the augmented products with offsets and stationary supports."""
from math import isqrt, ceil
from replay_open_counts import JOINT, L, root
from fractions import Fraction as Q
from replay_open_products import vectors, CREDIT, check


def inventory(left,right,large):
    def missing(arm,n):
        q = len(arm)+sum(i>=8 for i in arm)
        return n*q-sum(i!=3 for i in arm)

    marked = sum(CREDIT[i-3][j-3] for i in left for j in right)
    X = missing(left,Q(3,2) if large else 1)
    Y = missing(right,4 if large else 3)
    return marked + sum(X for j in right if j in (4,8)) + sum(Y for i in left if i in (4,8))


def products():
    for large in (False,True):
        for first,second,value,extra in [(3,17,59 if large else 61,False),
                                          (1,3,165 if large else 173,True)]:
            def linear(v):
                return 10*v[4]+(2*sum(v[5:]) if extra else 0)

            def credit(v,w):
                return (first*inventory(v[0],w[1],large)
                        +second*inventory(v[2],w[3],large))

            def entry(v,w):
                return Q(value*(credit(v,w)+credit(w,v)),2*(first+second)*linear(v)*linear(w))

            H = sorted(filter(linear,vectors()))
            M = [[entry(v,w) for w in H] for v in H]
            print("profiles",large,value,len(H),check(M),flush=True)



def small():
    checked = blocks = last = 0
    for U in range(51,1025):
        m = (U-1)//2
        v = ceil(Q(34813*U,100000)-Q(8,5))-1
        if v<max(ceil(Q(9*U,26))-1,ceil(Q(34622*U-105332,100000))):
            continue
        checked += 1
        for N in range(m,U-m):
            n = U-N-1
            for y in range(n//2+1):
                b = n-y
                k = n-2*y
                for x in range(min(N//2,N-b)+1):
                    a = N-x
                    p = (a+b)*(2*v+1)-N*n-2*a*b
                    if p+11<0:
                        continue
                    assert a!=b
                    blocks += 1
                    u = N+n
                    while 7*u*u>64*(p+3*u) and p+2*u>=0:
                        u = isqrt(64*(p+3*u)//7)
                    if p+2*u<0:
                        continue
                    q = u
                    while 7*q*q>16*(p+2*u+2*q):
                        q = isqrt(16*(p+2*u+2*q)//7)
                    D = p+2*u+4*q
                    j = min(isqrt(13*D//4),u)
                    B = min(2*isqrt(4*D//7),j)
                    if x*x>2*(2*p+9*u):
                        B = min(B,isqrt(2*p+9*u))
                    rad = min(x,isqrt(6*D//7))
                    limits = [(isqrt(f*D),*v0) for f,v0 in JOINT.items()]
                    for d1,d2,loss,C,F in [(2,3,8,61,173),(3,4,10,59,165)]:
                        if x*2>=d1*q and y>=d2*q:
                            P = p+2*u+loss*q
                            rad = min(rad,isqrt(C*P//100))
                            limits.append((isqrt(F*P),10,2,2))

                    def required(t):
                        A = a+t
                        return 2*A*(2*n+k)-(n+k)**2+k*k-5*t*k-4*A*(v+1)-8*u

                    if all(required(t)>t*j+max(k-t,0)*B for t in ((x-rad)//2,x//2)):
                        continue
                    last += 1
                    for t in range((x-rad)//2,x//2+1):
                        r = max(0,x-2*t-1)
                        needed = required(t)
                        if needed>t*j+max(k-t,0)*B:
                            continue
                        for h in range(B+1):
                            upper = min(j,min((f-g*r-w*h)//s for f,g,s,w in limits))
                            assert upper<h or needed>k*h+t*(upper-h),(U,N,x,y,t,h)
    print("finite",checked,blocks,last,flush=True)


def unbounded(low,high,extra):
    assert L%low==0 and (not high or L%high==0)
    z = L//low
    ends = (L//high if high else 0,z)
    T = 34813*L//50000
    H = 4*(L-T)
    boxes = 0
    queue = [(0,L,0,2*L)]
    while queue:
        X,Y,K,M = queue.pop()
        boxes += 1
        if 2*X>L+z or K>L+z or 2*X+K>L+2*z:
            continue
        R = max(2*(2*T-L-k)*(L-x)-2*L*L+2*T*(L+k)
                for x in (X,Y) for k in (K,M))
        # Twice the upper bound on the product, evaluated at both endpoints.
        coefficient = 3*L-2*Y+K
        tax = (4*coefficient//5 + 2*min(2*L+K-2*T,2*L-Y-T)
               if extra else 3*coefficient//2)
        C = [(w,R-w*tax) for w in ends]
        U = min(2*L+z,max(root(7,192*w,32*b) for w,b in C))

        def both(t):
            return max(b+2*w*t for w,b in C)

        if both(2*U)<0:
            continue
        q = min(U,max(root(7,32*w,8*(b+4*w*U)) for w,b in C))
        D = both(2*U+4*q)
        rad = isqrt(3*D//7)+1
        B = min(U,isqrt(8*D//7)+1)
        base = both(2*U)+5*z*U
        if X*X>2*base:
            B = min(B,isqrt(base)+1)
        J = min(U,isqrt(13*D//8)+1)
        if 3*M+J<=H:
            E = (L-Y)*(H+2*M)-L*(L+2*M)
            loss = 40*U-5*(L-Y)
            if extra:
                loss = 40*U+2*L+2*z-X-5*min(H+2*K,2*L-4*Y-2*M-z)
            rhs = max(w*(2*loss+5*(H-3*K)) for w in ends)
            rows = [(rad,isqrt(f*D//2)+1,*abc) for f,abc in JOINT.items()]
            if X>=q and M+6*q<=L:
                D1 = both(2*U+8*q)
                rows.append((min(rad,isqrt(61*D1//200)+1),isqrt(173*D1//2)+1,10,2,2))
            if 2*X>=3*q and M+8*q<=L:
                D2 = both(2*U+10*q)
                rows.append((min(rad,isqrt(59*D2//200)+1),isqrt(165*D2//2)+1,10,2,2))

            def excludes(r,f,a,b,c):
                t = max(0,X-r)
                w = min((H-3*M-J)//a,t//b,max(0,(2*M-t)//c))
                for v in (w,0):
                    lhs = min(2*(E-M*h)+t*(H-3*M-j+h)+v*(a*r+b*j+c*h-f)
                              for j in (0,J) for h in (0,B))
                    if 5*lhs>rhs:
                        return True
                return False

            if any(excludes(*row) for row in reversed(rows)):
                continue
        assert min(Y-X,M-K)>4,(low,high,extra,X,Y,K,M)
        if Y-X>=M-K:
            i = (X+Y)//2
            queue.extend(((X,i,K,M),(i,Y,K,M)))
        else:
            i = (K+M)//2
            queue.extend(((X,Y,K,i),(X,Y,i,M)))
    return boxes


if __name__=="__main__":
    products()
    small()
    m = 512
    while m:
        n = 768 if m==512 else 2*m if m<24576 else 0
        print("replay",m,n,unbounded(m,n,False),unbounded(m,n,True),flush=True)
        m = n

"""S91 replay. No solver, forward certificate, discriminant or derived polynomial imports."""
from fractions import Fraction
from math import lcm


def target(m,n):
    if n>m+1:
        return (3*(m+1)+3)//4
    U = m+n+1
    goals = [(34601*U-(150000 if m<=24 else 125000 if m<=83 else 110000),100000)]
    if m>44:
        goals.append((47*U,140))
    if m>83:
        goals.append((17*U,50))
    if m>158:
        goals.append((343*U,1000))
    return max(-(-a//b) for a,b in goals)


def finite():
    inv = scanned = flags = 0
    for m in range(17,320):
        extra = 8-int(m>=67)
        nums = [extra-((-1227*m)//1000)]
        if m<=255:
            nums.extend((m+1,m))
        for n in nums:
            v = target(m,n)-1
            for i in range(m//2+1):
                for j in range(n//2+1):
                    inv += 1
                    N,L,x,y = (n,m,j,i) if n-j>m-i else (m,n,i,j)
                    a,b = N-x,L-y
                    base = 3*a*b+x*b+y*a+x*y-a-b
                    deficit = 2*v*(a+b)-base
                    if deficit < -28:
                        continue
                    d = 2*a*(3*b+y)-4*b*b-2*a-4*a*v
                    e = 2*a*(b+y)-2*b*b+(b-y)**2-2*a*v
                    cap = min(N+2*y,L+2*x)
                    if d>4*L or e>2*L or 2*cap+deficit<0:
                        continue
                    # Find the last possible incidence count directly, no quadratic roots.
                    for u in range(cap,-1,-1):
                        if 2*u+deficit<0 or e>2*u or d>4*u:
                            break
                        if 64*(2*u+deficit)<7*u*u-96*u:
                            continue
                        scanned += 1
                        p = max(0,u-2*x,-((-d)//4),-((-e)//2))
                        if p>min(L,u):
                            continue
                        def credit(w):
                            return (w-3)*(w-x) if w>max(3,x) else 0
                        if credit(p//2)+credit(p-p//2)>2*u+deficit:
                            continue
                        # Every smaller feasible u only weakens the allowed flag ranges
                        # and decreases the end-cost allowance in the restored score.
                        for f in range(min(u,a-b,b)+1):
                            for g in range(min(u-f,a-b,b)+1):
                                if f*max(0,f-3)+g*max(0,g-3)>2*(2*u+deficit):
                                    continue
                                flags += 1
                                def gains(z):
                                    return max(0,min(x,b)-b+y-z),max(0,b-y-z),z
                                rights = sum(t*w for t,w in zip(gains(f),gains(g)))
                                assert d+rights>4*u+2*x,(m,n,x,y,u,f,g)
                        break
    return inv,scanned,flags


def conditions(scale,k,z,mode):
    assert z>0
    if mode<3:
        N,L = scale+(z if mode==1 else 0),scale+(z if mode==2 else 0)
        goal = (34601*(N+L+z)-110000*z)//100000
        assert 100000*goal==34601*(N+L+z)-110000*z
        h,w,c = 3*scale//40,47*scale//1000,76
    else:
        N,L = 1227*scale//1000+7*z,scale
        goal = (3*scale+2*z)//4
        h,w,c = 3*scale//20,0,48
    b = (L+k)//2
    assert 2*b==L+k and scale%1000==0

    def at(a,f,g,u):
        x = N-a
        plain = N*L+2*a*b-(a+b)*(2*goal+z)-2*u*z
        edges = 7*u*u//64-3*u*z//2
        marks = ((f+g)*(f+g-3*z)+(f-g)*(f-g-3*z))//2
        sym = scale*plain+c*z*edges+(scale-c*z)*marks
        switch = 2*a*(3*b+L-b-2*goal)-4*b*b-(4*u+2*x+2*a)*z
        pair = h*(2*(x-k-f)-h)-g*g
        light = w*(2*(k-f)-w)-g*g if w else 0
        return sym,switch+pair+light+(f-g)*(f+g)

    def det(f=0,g=0,u=0):
        p,r = at(0,f,g,u)
        q,s = at(scale,f,g,u)
        return p*s-q*r

    a = det()
    large,small = det(u=scale),det(u=-scale)
    R,K = large+small-2*a,large-small
    assert R%z==K%z==0
    R,K = R//z,K//z
    yield R
    for g in (0,scale):
        plus,minus = det(scale,g),det(-scale,-g)
        Q,Lf = plus+minus-2*a,plus-minus
        yield Q
        yield 8*a*Q*R-Lf*Lf*R-z*K*K*Q


def inverse():
    # Power basis on [-1,1]. Invert the Vandermonde matrix at 8 interior nodes.
    rows = [[Fraction(2*i-7,8)**j for j in range(8)]+[Fraction(i==j) for j in range(8)]
            for i in range(8)]
    for i in range(8):
        rows[i] = [x/rows[i][i] for x in rows[i]]
        for j in range(8):
            if j!=i:
                rows[j] = [a-rows[j][i]*b for a,b in zip(rows[j],rows[i])]
    m = lcm(*(x.denominator for row in rows for x in row[8:]))
    return [[int(x*m) for x in row[8:]] for row in rows]


def proof(mode):
    M = inverse()
    def transform(xs):
        return [sum(a*b for a,b in zip(xs,row)) for row in M]
    def positive(data):
        first = [transform(data[i:i+8]) for i in range(0,64,8)]
        coeff = [v for values in zip(*first) for v in transform(values)]
        return coeff[0]>sum(abs(v) for v in coeff[1:])
    scale = 500000*2**29
    u = 9*scale//32
    v = scale//(640 if mode==3 else 512)
    queue = [(u,v,u,v)]
    for p,q,h,j in queue:
        assert h%16==j%16==0 and min(h,j)>0
        grid = [tuple(conditions(scale,p+i*(h//8),q+t*(j//8),mode))
                for i in range(-7,8,2) for t in range(-7,8,2)]
        if all(positive(c) for c in zip(*grid)):
            continue
        queue.extend((p+i*(h//2),q+t*(j//2),h//2,j//2) for i in (-1,1) for t in (-1,1))
    return len(queue)


if __name__=="__main__":
    print("power boxes",[proof(i) for i in range(4)])
    print("inventories, candidate incidences, flags",finite())

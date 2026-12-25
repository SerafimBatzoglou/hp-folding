"""S93. Exact polynomial certificates in two size parameters and two flag counts."""
from itertools import product
from check_matched_counts import matrix

ORD = 34622
N0 = 1223
# Mode zero and one select equally many sites or one extra X. Mode two takes one extra Y.
LIMIT = [288,288,288,512]


def values(m,k,z,mode,linear,high,inner=False):
    if mode==3:
        N,L = N0*m//1000+9*z,m
        t = 3*m//2+2*z
        h,w,c = 90*m//1000,(15 if linear else 40)*m//1000,72
    else:
        N,L = m+int(mode==1)*z,m+int(mode==2)*z
        t = ORD*(N+L+z)//50000-(581*z//500 if inner else 29*z//20)
        h,w,c = 53*m//1000,70*m//1000,85
    if high==1:
        h,w = (45*m//1000,0) if mode==3 else (20*m//1000,20*m//1000)
    if high==2:
        h,w = 0,0
        linear = False
    s = L+k
    D = t-s
    C = 2*N*L-t*s-2*D*N
    base = L+s-t+z
    F = 2*N*(base-z)-s*s
    # Necessary lower bound on x, before using the restorations.
    yield F-4*L*z
    yield 2*base+8*z
    if linear:
        b = (L-k)//4
        E = base-b//2
        J = F-b*k+2*w*k-w*w
        a,d = b+w,w
        r = int(w>0)
    else:
        E = base-2*h
        J = F-4*h*k-2*h*h+2*w*k-w*w
        a = d = 2*h+w
        r = 2*int(h>0)+int(w>0)
    assert 0<=c*z<m and E>0
    U = (4*m+(2 if inner else 3)*c*z)*E+4*m*D
    scale = 7*c*E*m*m
    yield 4*scale*(E*C+D*J)-32*m*z*U*U
    yield -4*scale*D*a*m
    yield -4*scale*D*d*m
    yield -r*scale*D*m*m
    yield (4+2*r)*scale*D*m*m
    yield 4*scale*E*(m-c*z)*m
    yield -4*scale*E*(m-c*z)*z


def positive(c,p,q,a,b,r,x0,x1,y0,y1):
    # Quadratic on a box, evaluate corners, all edge minima and any interior minimum.
    def edge(const,slope,square,lo,hi):
        if min(const+u*(slope+u*square) for u in (lo,hi))<=0:
            return False
        if square>0 and 2*square*lo< -slope <2*square*hi:
            return 4*square*const>slope*slope
        return True
    for i in [x0,x1]:
        if not edge(c+p*i+a*i*i,q+r*i,b,y0,y1):
            return False
    for j in [y0,y1]:
        if not edge(c+q*j+b*j*j,p+r*j,a,x0,x1):
            return False
    disc = 4*a*b-r*r
    if a>0 and disc>0:
        i,j = r*q-2*b*p,r*p-2*a*q
        if x0*disc<i<x1*disc and y0*disc<j<y1*disc:
            return c*disc>b*p*p+a*q*q-r*p*q
    return True


def accepts(net,m):
    assert all(v>0 for _,v,*_ in net[0])
    P = max(0,min(500,min((500*u)//(v*m) for u,v,*_ in net[0])))
    # Split f at P/1000. In the first range 2f<=x.
    regions = [(2*P,1000,16,3,0,23,0)]
    if P:
        H = (32*P)//25
        regions.extend([(0,P,32,8,0,32,0),(P,H,0,8,32*P,32,0),(H,2*P,0,8,32*P,7,25*H)])
    for (l,h,t,d,f,T,F),(p,q,e,g,u,J,W) in product(regions,repeat=2):
        # Units of 1/32 for gains. Use the separate per-reading estimates,
        # either joint estimate, or a half-and-half combination.
        for high,side in product(range(3),range(5)):
            a,b,y,v,r,w = [(2*t,2*e,2*f,2*u,2*d,2*g),
                            (t+T,e,f+F,u,d+11,g),(t,e+J,f,u+W,d,g+11),
                            (2*T,0,2*F,0,22,0),(0,2*J,0,2*W,0,22)][side]
            if all(positive(32000000*C,(32*U+16*r*B)*1000+y*A,(32*V+16*w*B)*1000+v*A,
                            32*S+a*A,32*S+b*A,32*R,l,h,p,q)
                   for _,_,C,U,V,S,R,A,B in net[high]):
                break
        else:
            return False
    return True


def proof(mode,linear,inner=False):
    n = 5
    W = matrix(n)
    m = 100000*5*9*2**30
    def transform(row):
        return [sum(a*b for a,b in zip(v,row)) for v in W]
    def coefficients(samples):
        cols = list(zip(*(transform(row) for row in samples)))
        return [v for line in cols for v in transform(line)]
    queue = [(0,9*m//16,0,m//LIMIT[mode])]
    while queue:
        l,r,u,v = queue.pop()
        assert (r-l)%n==(v-u)%n==0
        net = []
        for high in range(3):
            data = [[tuple(values(m,l+(r-l)*i//n,u+(v-u)*j//n,mode,linear,high,inner))
                     for j in range(n+1)] for i in range(n+1)]
            grid = list(zip(*(coefficients([[p[k] for p in row] for row in data])
                              for k in range(len(data[0][0])))))
            net.append(grid)
        yield 1
        if accepts(net,m):
            continue
        assert r-l>m//32768,(mode,linear,l/m,u/m)
        a,b = (l+r)//2,(u+v)//2
        assert 2*a==l+r and 2*b==u+v
        queue.extend((i,j,s,t) for i,j in [(l,a),(a,r)] for s,t in [(u,b),(b,v)])


if __name__=="__main__":
    for m in range(17,288):
        for U in (2*m+1,2*m+2):
            old = (34601*U-(122500 if m<32 else 110000)+99999)//100000
            assert 100000*old>=ORD*U-(123400 if m==21 else 122500)
    for mode in range(4):
        for linear in (False,True):
            print(mode,linear,sum(proof(mode,linear)))

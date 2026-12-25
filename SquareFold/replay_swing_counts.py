"""Independent S83 count verification using Bernstein bounds and level counts."""
from itertools import product, combinations_with_replacement
from functools import lru_cache


def surplus(k):
    # Parametrize the rectangular box by integer endpoints.
    # One axis is the inverse minority count. The other axes are normalized doubles.
    unit = 2**20
    cells = [(0,unit,0,unit//2,0,3*unit//4)]
    checked = 0
    while cells:
        box = cells.pop()
        checked += 1
        lo,hi = box[::2],box[1::2]
        mid = [(a+b)//2 for a,b in zip(lo,hi)]
        assert all(a<c<b for a,b,c in zip(lo,hi,mid))
        grid = list(product(*zip(lo,mid,hi)))
        vals = []
        # Here Z represents 1 scaled by the common multiplier.
        for z,i,j in grid:
            Z = 5*z
            M = 85*unit
            N = 102*unit+(15+k)*z
            X,Y = 85*i,85*j
            A,B = M-X,N-Y
            high = 3*M+4*Z
            w = 3*M*N-2*X*N-2*Y*M+2*X*Y
            def q(a,b,x,y):
                gap = x+y-b
                deficit = a*high-2*a*(3*b+y)+4*b*b-(b-y)**2-x*x
                return [a-b,b-x,gap,gap**2-deficit,(3*b+y)*Z-deficit]
            vals.append([2*Y-N,2*w+24*Z**2-(A+B)*high]+q(A,B,X,Y)+q(B,A,Y,X))
        # Tensor product of the one-dimensional transformation at 0,1/2,1.
        for stride in (1,3,9):
            new = []
            for i,m in enumerate(vals):
                if i//stride%3==1:
                    new.append([4*c-a-b for a,c,b in zip(vals[i-stride],m,vals[i+stride])])
                else:
                    new.append([2*v for v in m])
            vals = new
        v = list(map(min,zip(*vals)))
        if v[0]>0 or v[1]>0:
            continue
        if any(v[j]>0 and v[j+1]>=0 and (v[j+4]>0 or v[j+2]>=0 and v[j+3]>0)
               for j in (2,7)):
            continue
        cells.extend(product(*[[(a,c),(c,b)] for a,c,b in zip(lo,mid,hi)]))
        # Flatten only the eight children.
        cells[-8:] = [sum(row,()) for row in cells[-8:]]
    return checked


def enhancement(u,v):
    result = 0
    for offset in range(1-v,u):
        raw = abs(offset)
        extra = min(u-max(offset,0),v+min(offset,0))
        # Count every possible number of aligned pairs of doubles.
        gains = [3*extra+max(0,2*h-raw-extra)-h for h in range(raw+1)]
        result += max(0,min(gains))
    return result


@lru_cache(None)
def shapes(n,c,s,y,r,g):
    # n units with c doubles. Other color size s with y doubles.
    allowed = 0
    for l in range(1,n+1):
        t = min(l,s)
        d,e = min(t,max(0,c-(n-l))),min(t,y)
        w = 3*t+d+e+max(0,d+e-t)
        if w<2*g:
            allowed = l
    # Store counts at levels 1..5 rather than the run lengths.
    out = []
    for a in combinations_with_replacement(range(r+1),4):
        row = (r,)+a[::-1]
        if any(row[j] and j+1>allowed for j in range(5)):
            continue
        if sum(row)<=n<=sum(row)+row[-1]*max(0,allowed-5):
            out.append(row)
    return out


def small():
    f = [0]+[enhancement(i,1)-3 for i in range(1,6)]
    h = [0]+[enhancement(i,i)-2*f[i]-3 for i in range(1,6)]
    for i,j in product(range(1,6),repeat=2):
        assert enhancement(i,j)>=3+f[i]+f[j]+h[min(i,j)]
        assert f[i]>=f[i-1] and h[i]>=h[i-1]
    total = checked = 0
    for m in range(17,397):
        for n in (m,m+1):
            g = 1+(69*(m+n+1)-1)//200
            for A in range((m+1)//2,m+1):
                for B in range((n+1)//2,n+1):
                    total += 1
                    a,b = max(A,B),min(A,B)
                    x,y = (m-A,n-B) if a==A else (n-B,m-A)
                    w = A*B+A*n+B*m+(m-A)*(n-B)
                    required = 2*((a+b)*(2*g-1)-w)
                    if required<96:
                        continue
                    if a>b:
                        lost = 4*b*b-(b-y)**2
                        extra = 3*b+y+min(x,b)**2
                        possible = (2*a*(3*b+y)+extra-lost+2*a-1)//(2*a)
                        if possible//2>=g:
                            continue
                    r = 4
                    while 6*r*r<=required:
                        checked += 1
                        for u in shapes(a,x,b,y,r,g):
                            for v in shapes(b,y,a,x,r,g):
                                if v[-1]<=2:
                                    retained = b-sum(max(0,z-2) for z in v)
                                    t = min(retained,(a+2*retained+3)//4)
                                    if 3*t+max(0,x+t-a)+max(0,y+t-b)>=2*g:
                                        continue
                                value = 3*r*r
                                for i in range(1,6):
                                    value += 2*u[i-1]*v[i-1]*(f[i]-f[i-1])
                                    value += max(0,u[i-1]+v[i-1]-r)**2*(h[i]-h[i-1])
                                assert value>required,(a,b,x,y,r,u,v,required,value)
                        r += 1
    print(total,"inventories",checked,"remaining run cases")


if __name__=="__main__":
    print("Bernstein boxes", [surplus(i) for i in range(5)],flush=True)
    small()

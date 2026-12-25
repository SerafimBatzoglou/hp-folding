"""S90 independent replay in unit counts and by central power interpolation."""


def small():
    inventories = flags = 0
    for m in range(17,256):
        n = 11-((-123*m)//100)
        if m==18:
            assert n==34
            continue
        need = (3*m+6)//4
        for i in range((m+1)//2,m+1):
            for j in range((n+1)//2,n+1):
                inventories += 1
                a,b,N,L = (i,j,m,n) if i>=j else (j,i,n,m)
                x,y = N-a,L-b
                price = 3*a*b+x*b+y*a+x*y-a-b
                directed = 2*a*(3*b+y)-4*b*b-2*a
                gap = 2*(a+b)*(need-1)-price
                missing = 4*a*(need-1)-directed
                if missing+4*L<0 or gap+2*min(N+2*y,L+2*x)<0:
                    continue
                # Keep the largest adjacency bound consistent with S88 and S89.
                for p in range(L,-1,-1):
                    if missing+4*p<0:
                        break
                    hi = min(p+2*x,N+2*y)
                    def bonus(v):
                        return (v-x)*(v-3) if v>max(x,3) else 0
                    if bonus(p//2)+bonus((p+1)//2)>gap+2*hi:
                        continue
                    for f in range(min(a-b,b)+1):
                        for g in range(min(a-b,b)+1):
                            if sum(v*max(v-3,0) for v in [f,g])>2*(gap+2*hi):
                                continue
                            flags += 1
                            def gains(t):
                                return max(0,min(x,b)-t-b+y),max(0,b-y-t),t
                            at_least = sum(r*s for r,s in zip(gains(f),gains(g)))
                            assert directed+at_least-4*hi-2*x>4*a*(need-1)
                    break
    return inventories,flags


def values(scale,k,z,mode):
    N = scale+int(mode==1)*z
    L = scale+int(mode==2)*z
    b = (L+k)//2
    assert 2*b==L+k
    if mode<=2:
        h,w = 3*scale//40,47*scale//1000
        goal = (173*(N+L+z)-1050*z)//500
    else:
        N = (27*scale//22 if mode==4 else 123*scale//100)+11*z
        h,w = 15*scale//100,0
        goal = 3*scale//4+z//2
    def at(a,f,g):
        x = N-a
        hhs = L+2*x
        symmetric = N*L+2*a*b-(a+b)*(2*goal+z)-2*z*hhs+f*f+g*g-3*f*z
        base = 2*a*(3*b+L-b-2*goal)-4*b*b-(4*hhs+2*x+2*a)*z
        tags = h*(2*(x-k-f)-h)-g*g
        light = w*(2*(k-f)-w)-g*g if w else 0
        return symmetric,base+tags+light+f*f-g*g

    def determinant(f,g):
        t,v = at(0,f,g)
        r,s = at(1,f,g)
        return t*s-v*r
    c = determinant(0,0)
    for endpoint in (0,1):
        hi = determinant(1,endpoint)
        lo = determinant(-1,-endpoint)
        q = hi+lo-2*c
        yield q
        yield 8*q*c-(hi-lo)**2


def power(t):
    a,b,c,d,e = t
    # 24 times the coefficients about the interval center, in units of half-width.
    return [24*c,2*a-16*b+16*d-2*e,-a+16*b-30*c+16*d-e,
            -2*a+4*b-4*d+2*e,a-4*b+6*c-4*d+e]


def proof(mode):
    scale = 11000*2**30
    queue = [(scale//4,scale//(512 if mode==3 else 1024),scale//4,scale//(512 if mode==3 else 1024))]
    for k,z,u,v in queue:
        assert v%500==0 and u%2==0 and u>0 and v>0
        grid = [tuple(values(scale,k+i*u,z+j*v,mode)) for i in range(-2,3) for j in range(-2,3)]
        def positive(vals):
            rows = [power(vals[i:i+5]) for i in range(0,25,5)]
            coeff = [c for col in zip(*rows) for c in power(col)]
            return coeff[0]>sum(abs(c) for c in coeff[1:])
        if all(positive(t) for t in zip(*grid)):
            continue
        assert u%4==0 and v%1000==0
        queue.extend((k+i*(u//2),z+j*(v//2),u//2,v//2)
                     for i in (-1,1) for j in (-1,1))
    return len(queue)


if __name__=="__main__":
    print("power boxes",[proof(i) for i in range(5)])
    print("unit inventories and flags",small())

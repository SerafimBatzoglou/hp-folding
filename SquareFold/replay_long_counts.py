"""Second S86 proof. Threshold tests in unit counts, interpolation in b/m and 1/m."""


def small():
    ncases = 0
    for m in range(17,128):
        for n in [m,m+1,11-((-127*m)//100)]:
            wide = n>m+1
            u = m+n+1
            limit = (3*m+2)//4 if wide else (12*u-64)//35
            if not wide and m>=90:
                limit = max(limit,(73*u-1)//218)
            for a in range((m+1)//2,m+1):
                for b in range((n+1)//2,n+1):
                    ncases += 1
                    loss = min(2*(m-a)+n,2*(n-b)+m)
                    if m*n+2*a*b>(1+2*limit)*(a+b)+2*loss:
                        continue
                    for A,B,y in [(a,b,n-b),(b,a,m-a)]:
                        if A<B:
                            continue
                        basic = 2*A*(B+y-limit)-(B+y)**2+2*y*y-2*(B+y)
                        if wide and basic>0:
                            break
                        singles = 2*(A-B)*(B-y)+(B-y)**2
                        if 3*basic+singles>4*A:
                            break
                    else:
                        raise AssertionError((m,n,a,b,limit))
    return ncases


def proof(mode):
    s = 1<<24
    scale = 100*128*s

    def values(t,w):
        b,z = t*100,w*100
        x = scale+int(mode==1)*z
        y = scale+int(mode==2)*z
        threshold = 2*(12*(x+y+z)-63*z)
        if mode==3:
            x = 127*128*s+11*z
            threshold = 35*(3*scale//2+z)

        def at(a):
            # Difference of the bound from the comparison, using the two double counts.
            p,q = x-a,y-b
            single = b-q
            v = 35*(3*a*b+p*b+q*a+p*q-z*(a+b+2*y+4*p))-(a+b)*threshold
            base = 2*a*y-y*y+2*q*q-2*y*z
            w = 35*(3*base+2*(a-b)*single+single*single-4*a*z)-3*a*threshold
            return v,w

        f,g = at(b)
        h,k = at(b+1)
        return f,k-g,f*k-g*h

    def second(u,v):
        c = values(u,v)
        return [tuple((r+l-2*m)//2 for r,l,m in zip(values(u+i,v+j),values(u-i,v-j),c))
                for i,j in [(1,0),(0,1)]]

    # Pure second partials of cubics are affine. Bound them once over the rectangle.
    corners = [(64*s,0),(64*s,s),(129*s,0),(129*s,s)]
    errors = [tuple(max(0,*a) for a in zip(*(second(u,v)[j] for u,v in corners))) for j in (0,1)]
    work = [(64*s,129*s,0,s)]
    seen = 0
    while work:
        l,r,u,v = work.pop()
        seen += 1
        columns = zip(*(values(b,z) for b in (l,r) for z in (u,v)))
        if all(4*min(t)>a*(r-l)**2+b*(v-u)**2 for t,a,b in zip(columns,*errors)):
            continue
        mid = (l+r)//2
        z = (u+v)//2
        assert l<mid<r and u<z<v
        work.extend((i,j,k,h) for i,j in ((l,mid),(mid,r)) for k,h in ((u,z),(z,v)))
    return seen


if __name__=="__main__":
    print("finite",small())
    print("interpolation boxes",[proof(i) for i in range(4)])

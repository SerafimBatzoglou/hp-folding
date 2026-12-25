"""Independent arithmetic for S88. Minimize over directed counts, then use interpolation."""


def check():
    total = 0
    for m in [*range(17,128),*range(181,219)]:
        for n in (m,m+1):
            U = m+n+1
            target = (34297*U+99999-(172000 if m<=23 else 130000))//100000
            if m>=60:
                target = max(target,(53*U+157)//158)
            if m>=181:
                target = (17*U+49)//50
            for a in range((m+1)//2,m+1):
                for b in range((n+1)//2,n+1):
                    total += 1
                    A,B,X,Y = (a,b,m,n) if a>=b else (b,a,n,m)
                    x = X-A
                    base = 3*A*B+x*B+(Y-B)*A+x*(Y-B)-A-B-4*x
                    plain = 2*A*Y-Y*Y+2*(Y-B)**2
                    thirds = 3*plain+(2*B-Y)*(2*A-Y)-4*A
                    # If even the largest incidence count cannot obstruct, stop.
                    if (plain-2*Y)//(2*A)>=target or (thirds-6*Y)//(6*A)>=target:
                        continue
                    if base-2*Y>2*(A+B)*(target-1):
                        continue

                    def loss(t):
                        return 2*t-max(t-x,0)*max(t-3,0)

                    # loss has nonincreasing differences. Its maximum for
                    # one side occurs at or before max(x,3)+2.
                    R = max(x,3)+2
                    for p in range(Y,-1,-1):
                        if plain-2*p>2*A*(target-1) or thirds-6*p>6*A*(target-1):
                            break
                        if p>2*R:
                            z = loss(p//2)+loss(p-p//2)
                        else:
                            z = max(loss(v)+loss(p-v) for v in range(p+1))
                        assert base-z>2*(A+B)*(target-1),(m,n,a,b,p,target)
    return total


def proof(mode):
    s = 1<<24
    scale = 600*128*s

    def values(t,w):
        b,z = t*600,w*600
        x = scale+int(mode==1)*z
        y = scale+int(mode==2)*z
        slope = scale//12
        goal = 2*(34297*(x+y+z)-130000*z)

        def at(a):
            p,q = x-a,y-b
            f = 100000*(3*a*b+p*b+q*a+p*q-(a+b+8*p+12*z)*z)-(a+b)*goal
            u = 2*a*y-y*y+2*q*q
            third = 3*u+2*(a-b)*(b-q)+(b-q)**2-(4*a+27*p+36*z)*z
            g = 100000*(3*third+2*slope*(2*p-slope))-9*a*goal
            return f,g

        f,g = at(b)
        h,k = at(b+1)
        return f,k-g,k-g+9*(h-f),f*k-g*h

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
    print("interpolation boxes",[proof(i) for i in range(3)])
    print("unit-count inventories",check())

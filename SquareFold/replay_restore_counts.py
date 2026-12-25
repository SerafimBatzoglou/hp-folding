"""S87 arithmetic replay in unit counts with interpolation errors bounded independently."""


def small():
    count = 0
    for m in [*range(17,128),*range(284,311)]:
        for n in ([m,m+1,11-((-253*m)//200)] if m<128 else [m,m+1]):
            wide = n>m+1
            if wide:
                threshold = (3*m+2)//4
            elif m>=284:
                threshold = (17*(m+n+1)-1)//50
            else:
                threshold = (34297*(m+n+1)-185001)//100000
            for a in range((m+1)//2,m+1):
                for b in range((n+1)//2,n+1):
                    count += 1
                    edges = min(n+2*(m-a),m+2*(n-b))
                    if m*n+2*a*b>(a+b)*(2*threshold+1)+2*edges:
                        continue
                    A,B,X,Y = (a,b,m,n) if a>=b else (b,a,n,m)
                    u = A*2*(Y-threshold)-Y*Y+2*(Y-B)**2
                    if u>2*Y:
                        continue
                    third = 3*u+2*(A-B)*(2*B-Y)+(2*B-Y)**2-4*A
                    if third>6*Y:
                        continue
                    assert 3*third+2*min(X-A,B)**2>18*edges+9*(X-A)
    return count


def proof(mode):
    s = 1<<24
    scale = 600*128*s

    def values(t,w):
        b,z = t*600,w*600
        x = scale+int(mode==1)*z
        y = scale+int(mode==2)*z
        if mode==3:
            x = 253*scale//200+11*z
            slope = 3*scale//20
            goal = 50000*(3*scale+2*z)
        else:
            slope = scale//12
            goal = 2*(34297*(x+y+z)-185000*z)

        def at(a):
            p,q = x-a,y-b
            f = 100000*(3*a*b+p*b+q*a+p*q-(a+b+2*y+4*p)*z)-(a+b)*goal
            u = 2*a*y-y*y+2*q*q
            third = 3*u+2*(a-b)*(b-q)+(b-q)**2-(4*a+6*y+15*p)*z
            g = 100000*(3*third+2*slope*(2*p-slope))-9*a*goal
            return f,g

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

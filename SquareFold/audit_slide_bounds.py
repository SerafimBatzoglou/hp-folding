"""S80. Forward prefix replay with the solver's move generator, and exact algebra."""

from fractions import Fraction as F
from weighted import possibilities


def table(start):
    # Index k=(x<<10)+y by sentinel-coded prefixes. Append a bit at the low end.
    # Zero means impossible. Keep a score including the first rung.
    size = 1<<20
    dp = [bytearray(size) for _ in range(4)]
    dp[start][:] = b"\1"*size
    stop, clear = bytearray(size), bytearray(size)
    for x in range(1,1024):
        for y in range(1,1024):
            k = (x<<10)+y
            i, j = (x>>1)*1024+y, x*1024+(y>>1)
            stop[k] = max(stop[i] if x>1 else 0, stop[j] if y>1 else 0,
                          dp[0][k],dp[1][k],dp[2][k],dp[3][k])
            clear[k] = max(clear[i] if x>1 else 0, clear[j] if y>1 else 0,dp[3][k])
            if x>=512 or y>=512:
                continue
            for mask,cell in enumerate(dp):
                val = cell[k]
                if not val:
                    continue
                for d in (2,4):
                    for e in (2,4):
                        for a,b,f,gain,code in possibilities((d,4),(e,4),0,0,mask):
                            if (a==2 and x>=256) or (b==2 and y>=256):
                                continue
                            u,v = 2*x+(d==2),2*y+(e==2)
                            nxt = (u<<(9+a))+(v<<(b-1))
                            z = val+gain
                            if dp[f][nxt]<z:
                                dp[f][nxt] = z
                            if a+b==3:
                                # Also append a second short gap on the double side.
                                nxt += 1024 if a==2 else 1
                                bit = 1 if a==2 else 2
                                if dp[bit][nxt]<z:
                                    dp[bit][nxt] = z
    return stop,clear


def verify():
    s0,c0 = table(0)
    s3,c3 = table(3)
    count = ties = directed = sharp = 0
    for k in range(1024,1<<20):
        x,y = divmod(k,1024)
        if not y:
            continue
        p,q = x.bit_length()-1,y.bit_length()-1
        a,b = bin(x).count("1")-1,bin(y).count("1")-1
        d = sum(int(i>0)+int(i+1<p) for i in range(p) if x & (1<<i))
        value = s0[k]+c3[k]
        if c0[k]:
            value = max(value,c0[k]+s3[k])
        extra = 9*(value-2)-2*p*q
        same = a*b+(p-a)*(q-b)
        assert 14*extra>=9*same
        count += 1
        ties += same>0 and 14*extra==9*same
        # S81 also covers one and two gaps on the partner arm.
        assert 4*extra >= 3*d*q+6*max(d-12,0)*(q-3)+(2*p-18*a)*(q-b)
        if q>=3:
            directed += 1
            bound = 3*d*q+(2*p-18*a)*(q-b)
            assert 4*extra>=bound
            sharp += d>0 and 4*extra==bound
    print("local pairs, agreement ties, directed cases, directed ties",count,ties,directed,sharp)


def polynomial():
    # Constant, linear, quadratic and cubic coefficients in shifted w.
    for c,u,r,x in [(F(271,7616),F(1,2),500,F(53,16)),
                    (F(2,75),F(7,15),4000,F(133,40))]:
        def value(w):
            budget = F(9,32)+F(27,r)-2*(w-F(27,8))**2
            return c*w**3-F(4,3)*(1+u*w)*budget-4*w*(w+1)/r
        a = value(x)
        b = (8*(value(x+1)-value(x-1))-value(x+2)+value(x-2))/12
        g = (value(x+1)+value(x-1)-2*a)/2
        h = c+F(8,3)*u
        for t in range(4):
            assert value(x+t)==a+t*(b+t*(g+t*h))
        assert a>F(3,1000) and abs(b)<F(21,1000) and g>6 and 0<h<2
        assert max(x-F(74,25),F(379,100)-x)<F(1,2)
        print(r,"shifted cubic",a,b,g,h)


if __name__=="__main__":
    polynomial()
    verify()

"""Assemble both SHORT_SHIFT cubics over their enclosing joint-clearance intervals."""
from fractions import Fraction as Q
import sys
from compact_four import model
from compact_paired import prepare, make
from compact_short_supports import inputs, supports, m, s
from short_shift import parent


def pay(band,add,pure,i,o,common,a,b,P,R,c,C):
    h,x,g,r,v = common
    n,u,j,I,d,S = a
    m0,w,k,J,e,T = b
    lo,hi = band
    t,alpha,rho = ((Q(1,8),Q(1,10),Q(7,50)) if lo<Q(41,200)
                   else (Q(1,5),Q(3,20),Q(1,4)))
    def inner(p,n):
        return 2*t*p-t**2*h+(t-Q(271,4000))*n
    y = max(Q(13,100),lo-Q(7,50))
    K = y*(2*(g-m0-C)+m0+v-r+T)-y**2*h-(Q(271,1000)*(m0+v)+min(hi,Q(1,2))*(r-T))/4
    pure.extend([(Q(1,2),m0,C,inner(P,n)),(Q(1,2),m0,c,inner(R,m0)),
                 (Q(3,8),P-j,C,2*alpha*P-alpha**2*h),(Q(3,8),P-j,n,K)])
    add(o+88,Q(5,4),n-I,h-g-v-3*(r-S))
    cost = (3-rho**2)*h+(2*rho-Q(9,2))*x-(n+m0)/2
    offset = 600 if i else 692
    add(offset,1,I-u-d,cost)
    add(offset+1,1,d,cost)

    def combine(coeff,values):
        return sum((r*t for r,t in zip(coeff,values,strict=True)),0*h)
    z = [s.base.Form({k:Q(1)}) for k in range(780)]
    src = s.jc.groups(lambda k:z[i+k],band)
    supports, pairs = s.jc.tables()[band]
    qty = (R-k,w+k-J,J-w,R-k,k,w+k-J,J-k,J-w,m0-J)
    for ix,(coeff,group,amount) in enumerate(zip(supports,src,qty,strict=True)):
        idx = int(ix>=3)
        weights = pairs[idx][1]
        a0 = h-g-v-(2-idx)*(r-S)+c
        b0 = h-x-(3-idx)*(m0+v-w)-J
        line = combine(weights,(h,a0,r,x+v,b0))
        for key,value in group.items():
            add(key,value,amount,line)
        bound = combine(coeff,(*common,*a,c))
        for lab,mult in [(o+122+idx,1),(0,-1),(1,1),(o+42,1),
                         (o+29,3-idx),(4,3-idx),(o+61,idx-3)]:
            add(lab,mult*weights[-1],amount,bound)


def data(band,scale0,cols):
    polys = model(band,middle=m,shift=sys.modules[__name__])
    a = prepare(band,scale0,cols,polys,inputs()[band],m.ss.MORE,m.CUT,m.CAP)
    a.update(module="Sides",graph="Short",script="compact_short",serial=True,bits=144,
             description="SHORT_SHIFT")
    return a


if __name__ == "__main__":
    scale0,cs = supports()
    dep = ""
    for label,band,cols in zip("AB",inputs(),cs,strict=True):
        a = data(band,scale0,cols)
        print(label,a["denom"],a["scale"],a["fee"])
        make(label,"Short"+label+dep,a)
        dep = f"\npublic import HP3D.CompactSides{label}Rest"

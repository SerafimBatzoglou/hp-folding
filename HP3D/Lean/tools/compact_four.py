"""Integer tables for the first FOUR_PRICES band and all three SHARED_STARTS bands."""
import re
from fractions import Fraction as Q
from compact_paired import prepare, make, basis, Linear
from compact_four_supports import DIR, inputs, supports, fp, ss
import paired_cubic as p


def model(band, *, middle=None, xmin=Q(49,1000), shift=None):
    shared = middle is not None or band in ss.BANDS
    cut,cap = (middle.CUT,middle.CAP) if middle else (ss.CUT,fp.CAP)
    center = Q(3,25) if middle else Q(8,25)
    units = basis(20 if shared else 18)
    funcs = ss if shared else fp
    prices = list(map(Linear,zip(*((middle or funcs).forms(u,band,cut,cap) for u in units))))
    if shift is not None:
        band = shift.parent(band)
        center = max(center,band[0]-Q(9,100))
    h,x,g,r,v,*fs = map(Linear,zip(*(funcs.feature(u,cut) for u in units)))
    left, right = fs[:6], fs[6:12]
    mu, B, t = g+v,h-g-v,g+v-r
    lo,hi = band
    alpha,beta = lo+cut,1-hi-cap
    theta = Q(29,40) if not shared or lo<Q(27,100) else Q(27,50) if lo<Q(2,5) else Q(19,50)
    A = 3*(29380*h-2926*g-4338*r-4464*(x+v))/(4*5876)+h/100000
    tan = Q(19,50)*t-Q(361,5000)*h
    pure = [(1,Q(7,2)*h+g-A,h,h),(-7,x,mu,h)]
    mixed = {}
    main = {0:h,1:x,2:g,3:r,4:v}
    items = (DIR/"CompactPairedRows.lean").read_text().split("def runs")[0]
    rows = re.findall(r"⟨(\d+),(\d+),(\d+),(false|true),\.(\w+)⟩",items)
    assert len(rows) == 58
    if shared:
        main.update({31:units[18],317:units[19]})
    if shift is not None:
        # The first correction already references the opposite scan.
        main.update({315:right[0],347:right[1],328:right[3]})
    for i,o,base,mirror,a,b in ((0,286,4,11,left,right),(286,0,11,4,right,left)):
        n,u,j,I,d,S = a
        m,w,k,J,e,T = b
        main.update({i+27:S+t,i+29:n,i+61:u,i+52:j,i+42:I,i+71:d})
        P = j+d+units[base+5]
        R = k+e+units[mirror+5]
        s, ell = n-I, P-j
        H0 = 3*s+Q(5,4)*(I-u)
        F0 = Q(7,2)*n+u
        rate = n+r-S+u
        pure.extend([
            (Q(9,4),P,t+T,h),(-1,mu,P+u,h),
            (1,B-r+S,m,F0),(-(1-alpha),n+s/2,m,m),(-Q(1,4),n,n+m/2,m),
            (-hi,J,s,Q(3,2)*m+(hi+cap)*(n+m/2)),
            (1,tan,n,n),(Q(1,2),tan,n,m),(1,w,h-x,units[2]),(-1,w,mu,n-u),
            (Q(1,2),m,mu,ell),(-center**2/8,ell,ell,h)])
        def add(l,c,a,b):
            if l in main:
                pure.append((c,a,b,main[l]))
            else:
                mixed.setdefault(l,[]).append((c,a,b))
        add(o+64,Q(9,4),P,B)
        add(o+31,1,h,Q(9,4)*n+Q(5,4)*s)
        add(o+31,Q(1,2),m,j)
        for c,u0,v0 in ((Q(1,2),n+s,m),(Q(1,2),s,m-J),(Q(1,2),I,J)):
            pure.append((c,u0,v0,mu))
            add(i+31,-c,u0,v0)
        for c,u0,v0 in ((Q(1,4),ell,k),(1,J,H0)):
            pure.append((c,u0,v0,g-n))
            add(i+31,-c,u0,v0)
        for l in (39,40):
            add(o+l,1,B,F0)
            add(o+l,-(1-alpha),n+s/2,m)
            add(o+l,-Q(1,4),n,n+m/2)
        add(o+62,1,ell,h)
        add(o+63,1,ell,B)
        add(i+56,Q(1,4),ell,R-k)
        add(o+57,center/4,ell,ell)
        for l,y,z in [(65,j-d,h),(75,j-d,mu),(76,j-d,rate),(80,d,h),(77,d,h),
                      (78,d,mu),(79,d,rate),(82,d,rate),(83,ell-d,h),(85,ell-d,rate)]:
            add(o+l,Q(5,4),y,z)
        add(i+36,Q(5,4),B-r+S,k)
        add(i+44,Q(5,4),h,R-k-e)
        slots = {124:R-k,125:k,126:w+k-J,127:J-k,128:J-w,129:m-J,178:J-k,179:w+k-J,51:R-k}
        if middle:
            c,C = main[i+31],main[o+31]
            U,V = 1-alpha,1-xmin-cut
            M = r-T
            L0 = max(Q(0),1-2*hi-2*cap)*max(0,1-3*hi)
            L1 = max(Q(0),1-hi-2*cap)*max(0,1-2*hi)
            tangent = theta+Q(3,50)
            last = tangent*(2*(h-g-r)+r+u-2*v)-tangent**2*h-r/8-Q(17,400)*v
            pure.extend([
                (Q(3,4),n,M,L1*(k+2*(J-k))+2*L0*(w+k-J)),
                (L0/2,J-w,I,v+m+C+M),(L0/2,J-w,s,g+v+M),
                (L1/2,m-J,I,v+m+C+M),(L1/2,m-J,s,M+C),
                (Q(1,2),c,last,w+k-J)])
            if shift is not None:
                shift.pay(band,add,pure,i,o,(h,x,g,r,v),a,b,P,R,c,C)
                continue
            for cnt,y0,y1 in ((2,R-k,x+v),(1,k,P+v)):
                amount = Q(3,4)*U
                pure.append((amount,y0,y1,(cnt+1)*v+cnt*(2*m-w+x+v-t-T)))
                for lab in (39,40):
                    add(o+lab,-amount*(cnt+1),y0,y1)
                add(o+63,-amount*cnt,y0,y1)
        for wt,lab,mask,top,tag in rows:
            θ = theta+(Q(3,50) if top=='true' else 0)
            D = h-g-(1 if top=="true" else 2)*r
            slope = θ*(2*D+r+u-2*v+(0*h if top=='true' else S))-θ**2*h-r/8-Q(17,400)*v
            if middle:
                cnt = 1 if top=="true" else 2
                slope = U*(h-x-(cnt+1)*(m+v-w)-J)+V*(B-cnt*(r-S)+c-U*h)
            scale = Q(int(wt),8)*dict(single=1,mass=alpha,blank=beta)[tag]
            other = slots[int(mask)]
            if int(lab)==67:
                pure.append((scale,other,slope,n-u))
            else:
                add(i+int(lab),scale,other,slope)
    return prices,pure,mixed,main


def data(band,scale0,cols):
    more = ss.MORE if band in ss.BANDS else ()
    a = prepare(band,scale0,cols,model(band),inputs()[band],more,ss.CUT,fp.CAP)
    a.update(module="Rates",graph="Four",script="compact_four",
             description="SHARED_STARTS" if more else "FOUR_PRICES")
    return a


if __name__ == "__main__":
    scale0,cs = supports()
    dep = "FourD"
    for label,band,cols in zip("ABCD",inputs(),cs,strict=True):
        a = data(band,scale0,cols)
        print(label,a["denom"],a["scale"],a["fee"])
        make(label,dep,a)
        dep = f"Rates{label}Main"

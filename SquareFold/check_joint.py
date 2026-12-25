"""S104. Direct run profiles, exact simplex certificates and interval bounds."""
from fractions import Fraction
from check_open_products import types, cross, certify
from check_open_counts import JOINT, verify, wide
from matched_edges import JOINT_RATES, ORDINARY
from target_counts import JOINT as samples, threshold


def products():
    weights = {65:(9,11),124:(3,7),159:(2,3),206:(9,11),726:(2,3),776:(2,3),879:(2,3)}
    T = types()
    for g,j,b,F in JOINT:
        p,q = weights[F]

        def charge(v):
            return g*v[14]+j*(v[15]+v[32])+b*(v[16]+v[33])

        assert all(charge(v)>=0 for v in T)
        H = [v for v in T if charge(v)]

        def item(v,w):
            f = cross(v,w)+cross(w,v)
            r = cross(v[17:],w[17:])+cross(w[17:],v[17:])
            return Fraction(F*(p*f+q*r),2*(p+q)*charge(v)*charge(w))

        result = certify([[item(v,w) for v in H] for w in H])
        print("product",F,len(H),result,flush=True)


def integer():
    for m in range(24,256):
        for t in range((3*m+3)//4,(3*m+6)//4+1):
            d = 4*t-3*m
            assert threshold(m,t)<=(1206*m+999)//1000+5+d+int(d>=5)
            assert threshold(m,t)<=(1207*m+999)//1000+5+d
    assert samples[:2]==((256,1207,(5,6,7,8,9,10,11)),
                         (256,1206,(5,6,7,8,9,11,12)))
    maximum = (0,0)
    last = {}
    for m in range(25,100000):
        U = 2*m+2
        v = max(19, (9*U-1)//26,(34622*U-105332+99999)//100000,
                *(t*m//100000 for start,t in ORDINARY if m>=start),
                *((t*m-1000*c)//100000+1 for start,t,c in JOINT_RATES if m>=start))
        maximum = max(maximum,(34804*U-100000*v,m))
        for r in (348000,348010,348020,348030):
            if r*U>1000000*v:
                last[r] = m
    assert maximum[0]<=195336
    assert JOINT_RATES[-1]==(30720,69608,100)
    assert 69608*10*100000-1000000 >= 348030*200002
    print("maximum loss in hundred-thousandths",maximum,"last failures",last,flush=True)


if __name__=="__main__":
    products()
    integer()
    for m,r,c in JOINT_RATES:
        print("ordinary",m,r,c,verify(r,c,m,joint=True),flush=True)
    for m,r,offsets in samples:
        counts = []
        for d,o in enumerate(offsets):
            assert (r-1125)*m>8000 and (5*r-6000)*m+5000*o>32000
            counts.append(wide(r,o,m,residue=d,joint=True))
        print("surplus",m,r,counts,sum(counts),flush=True)

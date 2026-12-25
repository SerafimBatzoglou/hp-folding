"""S127. Check the selected-word step and physical scores at every capacity."""
from random import Random
from audit_concentration import check_walk, C
from concentration import LIFT, improve, select
from solve import best
import matched_edges
import swing


def audit(table=LIFT,ratio=(13,38),seed=127,
          drawings=(79,82,85,88,117,120,123,126,129,132,155,158,164),full=(79,88)):
    rng = Random(seed)
    a,b = ratio
    for U,want in sorted(table.items()):
        m,n = (U-1)//2,U//2
        assert b*(want-1)<a*U<=b*want
        for extra in ([0,3,29] if m<n else [0]):
            for style in range(3):
                # Both ends are H. At style zero, random short spacings.
                # At style one, one long run per parity with very unequal
                # spacing. At style two, repeated runs and very long gaps.
                middle = [0]*(m-1-(n>m))+[1]*(n+extra-(m==n))
                if style==0:
                    rng.shuffle(middle)
                elif style==2:
                    middle.sort(key=lambda p:rng.randrange(9)+p/2)
                w = "H"
                for p in middle+[int(m==n)]:
                    gap = (len(w)-p)%2
                    if style==0:
                        gap += 2*rng.randrange(2)
                    elif style==1:
                        gap += 2*(p==0)
                    else:
                        gap += 2*rng.choice((0,0,1,2,12))
                    w += "P"*gap+"H"
                if style==2:
                    w = w[::-1]
                assert sorted(w[p::2].count("H") for p in (0,1))==[m,n+extra]
                masked = select(w,n)
                assert sorted(masked[p::2].count("H") for p in (0,1))==[m,n]
                v = improve(w,[(i,0) for i in range(len(w))])
                assert check_walk(w,v)>=want
                C["solver steps"] += 1
                if not extra and not style:
                    q = matched_edges.candidate(masked,request=(n,want))
                    assert check_walk(w,q)>=want
                    C["direct requests"] += 1
                    if U in drawings:
                        weight,plan = swing.search(masked)
                        assert check_walk(w,swing.fold(masked,plan))>=weight//2
                        C["run drawings"] += 1
                    if U in full:
                        assert check_walk(w,best(w))>=want
                        C["full solver"] += 1
        print(U,dict(C),flush=True)


if __name__=="__main__":
    audit()

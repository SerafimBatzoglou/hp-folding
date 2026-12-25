"""S141. Inspect the drawings and exercise the degree-58 branch explicitly."""
from random import Random
from audit_lift import audit
from audit_concentration import check_walk,C
from concentration import ENDS_TARGETS,improve,select
from matched_edges import candidate
from solve import best
from sparse import ceiling


if __name__=="__main__":
    assert all(200*20<69*d<=200*21 for d in (58,59,60))
    audit(ENDS_TARGETS,(69,200),141,(59,60),(59,60))
    rng=Random(141)
    for M in (29,30,41):
        for r in range(6):
            colors=[0]*29+[1]*M
            rng.shuffle(colors)
            w="PP"
            for c in colors:
                w+="P"*((len(w)-c)%2+2*rng.randrange(1+r))+"H"
            for left,right in ((1,1),(1,0),(0,1)):
                s="P"*left+w[2:].lstrip("P")+"P"*right
                assert sorted(s[i::2].count("H") for i in (0,1))==[29,M]
                assert 58<=ceiling(s)<=59
                walk=improve(s,[(i,0) for i in range(len(s))])
                assert check_walk(s,walk)>=21
                C["end tests"]+=1
                C["degree 58"]+=int(ceiling(s)==58)
    for M in (31,32,52):
        for r in range(6):
            colors=[0]*26+[1]*M
            rng.shuffle(colors)
            w="H"
            for c in colors+[0]:
                w+="P"*((len(w)-c)%2+2*rng.randrange(1+r))+"H"
            assert ceiling(w)==58
            masked=select(w,31)
            assert [masked[i::2].count("H") for i in (0,1)]==[28,31]
            assert check_walk(w,improve(w,[(i,0) for i in range(len(w))]))>=21
            assert check_walk(w,candidate(masked,request=(31,21)))>=21
            padded="P"+w+"P"
            assert ceiling(padded)==56
            assert check_walk(padded,improve(padded,[(i,0) for i in range(len(padded))]))>=21
            C["28 with surplus"]+=3
            if not r:
                assert check_walk(w,best(w))>=21
                C["full solver"]+=1
    print(dict(C))

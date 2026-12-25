"""S103. Check target-specific sample sizes with S99 and S100."""
from collections import Counter
from check_inner_counts import table, test
from check_open_counts import wide
from target_counts import EXTRA, LARGE, SMALL, threshold


def finite():
    C = Counter()
    T = []
    for q in range(15):
        tab,count = table(q,both=True)
        C["profiles"] += count
        T.append(tab)
    for m in range(24,256):
        for target in range((3*m+3)//4, (3*m+6)//4+1):
            n = threshold(m,target)
            d = 4*target-3*m
            assert m<n<=(1227*m+999)//1000+7
            assert n<=(1208*m+999)//1000+5+d+int(d>=4)
            assert n<=(1212*m+999)//1000+4+d
            C["scores"] += 1
            test(m,n,target-1,T,C,penalty=10)
    assert C["scores"]==len(SMALL)==406
    print("three eighths",C,flush=True)
    C.clear()
    for m,n,target in EXTRA:
        assert 104*target>=35*(2*m+2)
        test(m,n,target-1,T,C,penalty=10)
    print("extra",C,flush=True)


def large():
    for m,r,offsets in LARGE:
        sizes = []
        for d,o in enumerate(offsets):
            # The a<=b case, allowing the worst rounding term, all z<=1/m.
            assert o>=0 and (r-1125)*m>8000
            assert (5*r-6000)*m+5000*o>32000
            sizes.append(wide(r,o,m,residue=d))
        print(m,r,sizes,sum(sizes),flush=True)


if __name__=="__main__":
    large()
    finite()

"""S103. Independent interval bisection, then edge-profile enumeration."""
from fractions import Fraction
from math import ceil
from replay_open_counts import replay
import replay_inner_counts as ledger
from target_counts import EXTRA, LARGE, SMALL, threshold


def main():
    for m,r,offsets in LARGE:
        counts = [replay(m,r,off=o,residue=d) for d,o in enumerate(offsets)]
        print(m,r,counts,sum(counts),flush=True)
    ceilings = {(256,1208):[5,6,7,8,10,11,12],(256,1212):[4,5,6,7,8,9,10]}
    for (size,r),limits in ceilings.items():
        assert any(start==size and rate==r and list(o)==limits for start,rate,o in LARGE)
    for q in range(15):
        ledger.collect(q,both=True)
    ledger.capacity.cache_clear()
    rows = iter(SMALL)
    for m in range(24,256):
        goals = {ceil(Fraction(3*(2*m+e),8)) for e in range(3)}
        for t in sorted(goals):
            n = next(rows)
            assert n==threshold(m,t)
            for (_,r),limits in ceilings.items():
                assert n<=ceil(Fraction(r*m,1000))+limits[4*t-3*m]
            ledger.size(m,n,t,penalty=10)
            ledger.count["scores"] += 1
    assert next(rows,None) is None
    print("three eighths",ledger.count,flush=True)
    ledger.count.clear()
    for m,n,t in EXTRA:
        assert t==ceil(Fraction(35*(2*m+2),104))
        ledger.size(m,n,t,penalty=10)
    print("extra",ledger.count)


if __name__=="__main__":
    main()

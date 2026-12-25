"""Physical checks and direct optimal matching comparisons for the two extra rules."""
from itertools import product
from collections import Counter
from fold import split
from special import assign, compact, sheet, cube_side
from walk_checks import audit,words

if not __debug__:
    raise RuntimeError('Use assertions')


def brute(seq):
    # Direct matching search on the path with arbitrary skipped edges.
    if len(seq)<2:
        return 0
    keep = brute(seq[1:])
    if set(seq[:2])=={0,2}:
        keep=max(keep,1+brute(seq[2:]))
    return keep


def main():
    stats=Counter()
    for size in range(10):
        for seq in product(range(3),repeat=size):
            routes=assign(seq)
            assert len(routes)-size==seq.count(2)-brute(seq)
            claimed=[i+shift for i,(m,shift) in enumerate(routes) if m>=2]
            assert all(0<=i<len(routes) and not routes[i][0] for i in claimed)
            assert len(set(claimed))==len(claimed)
            stats['gap_words']+=1
    for s in words():
        lead,runs,tail=split(s)
        h=s.count('H')
        g=sum(bool(x) for x in runs)
        d=len(assign(runs))-len(runs)
        for w in (2,3,5,None):
            val=audit(s,sheet(s,w))
            stats['sheets']+=1
            if h and w:
                assert val+h-1-g >= (9*w-5)*((h+d)//(2*w))-5*w-9*d
        val=audit(s,compact(s))
        if h:
            lower = g
            for seq in filter(bool,s.split('P')):
                n=len(seq)
                w=cube_side(n)
                a,b=divmod(n,2*w*w)
                layers=2*a+2*(b>=2)+b%2
                lower+=6*n-6*w*layers-3*w*w
            assert val+h-1-g>=lower
        stats['compact']+=1
    for m in (1000,8000,27000):
        s='H'*m
        t='HP'*m
        print('H count',m,'solid',audit(s,compact(s)),'alternating',audit(t,sheet(t)))
    print(dict(stats))


if __name__=='__main__':
    main()

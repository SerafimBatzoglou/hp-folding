"""Draw both endpoint deletions. Audit the weighted bounds by index pairs."""

from collections import Counter
from random import Random

from check_joined import recount
from priced import candidate, fold, maximum, units
from sparse import ceiling


def audit(h, p, c, core=False):
    n = h[-1]+1
    hs = set(h)
    assert n%2==0 and n>=4 and h[0]==0
    assert all(i+1 not in hs and (i%2 != p or i+2 not in hs) for i in h)
    w = "".join("H" if j in hs else "P" for j in range(n))
    m = sum(i%2 == p for i in h)
    s = sum(label=="S" for label,_ in units(h,p))
    scores = []
    for omit_x in (False,True):
        keep = h[1:] if omit_x == (p==0) else h[:-1]
        assert keep[0]+n-keep[-1] >= 3
        c["seam of length three"] += keep[0]+n-keep[-1] == 3
        letters = "".join(label for label,_ in units(keep,p))
        a = letters.count("X")
        b = len(letters)-a
        l = letters.count("L")
        val, _ = maximum(letters)
        assert a == m-omit_x
        if a>b>0:
            e = ((a-b)*b+a-1)//a
            assert 2*a*val >= 2*a*(4*b-l) - 4*b*b + l*l + 3*e
        pairs = recount(w,fold(w,keep,p,join=True))
        assert (0,n-1) in pairs
        inner = set(keep)
        assert sum(i in inner and j in inner for i,j in pairs) >= val//2
        scores.append(len(pairs))
        c["closed walks"] += 1
    c["omitting X wins"] += scores[1] > scores[0]
    c["omitting Y wins"] += scores[1] < scores[0]
    if core:
        assert len(h)==2*m and m%4==1 and m>=17
        assert max(scores) >= 3*(m//4)+2
        c["critical residue"] += 1
        c["high s"] += 4*s>=m
    if not core or c["critical residue"] % 10==0:
        result = len(recount(w,candidate(w)))
        assert result >= max(scores)
        upper = min(ceiling(w), m*(len(h)-m))
        assert 8*result >= 3*upper, (w,p,result,upper)
        c["solver walks"] += 1


def main():
    c = Counter()
    for n in range(4,23,2):
        def visit(h):
            use = h+[n-1]
            for p in (0,1):
                if all(i%2!=p or i+2 not in use for i in use):
                    audit(use,p,c)
            for i in range(h[-1]+2,n-2):
                visit(h+[i])
        visit([0])
    print(c,flush=True)
    rng = Random(4938856)
    for j in range(400):
        m = 169 if j<8 else 4*rng.randint(4,33)+1
        s = 74 if j<8 else rng.choice([rng.randint(0,m//2), m//2, m//4+1])
        middle = list("X"*(m-1)+"S"*s+"L"*(m-1-2*s))
        rng.shuffle(middle)
        u = "X"+"".join(middle)+"L"
        h = [0]
        for x,y in zip(u,u[1:]):
            d = 3 if (x=="X")!=(y=="X") else 4
            h.append(h[-1]+d+2*rng.choice([0,0,1,3]))
            if y=="S":
                h.append(h[-1]+2)
        audit(h,0,c,True)
        audit([h[-1]-i for i in reversed(h)],1,c,True)
    assert c["omitting X wins"] and c["omitting Y wins"]
    print(c)
    for m in range(17,5001,4):
        for s in range(m//4+1,m//2+1):
            # The Y endpoint may have been part of a pair.
            for t in (s,s-1):
                p, q = t+1, s-1
                lhs = 3*(p*(m-p)*(m-1) + q*(m-1-q)*m)
                assert lhs > (m+1)*m*(m-1)
                c["sum tests"] += 1
    print(c)


if __name__ == "__main__":
    main()

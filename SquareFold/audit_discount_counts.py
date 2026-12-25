"""Check the S71 matching estimates against exact adjusted intervals and explicit shifts."""

from collections import Counter
from itertools import product
from random import Random

from audit_discount import evaluate
from check_joined import recount
from discount import fold, search
from priced import units
from ranks import statistics
from recover import pattern, rows, runs
from surplus import credit, plan


def letters(word, x):
    h = [i for i,c in enumerate(word) if c=="H"]
    u = units(h,x)
    return "".join(c for c,item in u), [item[0] for c,item in u]


def flags(w, positions, n, sign):
    # Charge the middle center in each oriented triple.
    def site(i):
        return w[i%len(w)]
    return {i for i,t in enumerate(w) if t=="X" and site(i-sign)==site(i+sign)=="X"
            and (positions[i]-positions[(i-sign)%len(w)])*sign%n==2}


def check(word, x, c, literal=False):
    w, index = letters(word,x)
    a, s, l = map(w.count,"XSL")
    b = s+l
    ring = word+"P"*(4+len(word)%2)
    flags1,flags2 = [flags(w,index,len(ring),z) for z in (1,-1)]
    d = len(flags1)+len(flags2)
    k,m = search(word,x)
    assert k==evaluate(ring,m,x)
    from priced import maximum
    h = maximum(w)[0]
    assert k >= h-d//2
    c["matching bounds"] += 1
    c["positive discount"] += k<h
    if not a>b>0:
        return
    base = 2*a*(4*b-l)-4*b*b+l*l
    _,rank,_ = statistics(w)
    extra = credit(w)
    bound = base+2*extra+s+rank-b*d
    assert 2*a*k>=bound, (word,x,w,d,bound,k)
    c["incidence bounds"] += 1
    if not literal:
        return
    v,u = rows(w)
    fs = flags1,flags2
    if max(t for i,t in runs(pattern(w,v)))>max(t for i,t in runs(pattern(w,u))):
        v,u = u,v
        fs = fs[::-1]
    charges = value = events = 0
    counts = [Counter(),Counter()]
    for j in range(a):
        r = u[j:]+u[:j]
        pairs, recovery = plan(w,v,r)
        value += sum(3+("S" in (w[i],w[t])) for i,t in pairs)
        ep = len(recovery)
        events += ep
        c["shifts"] += 1
        for side, row, other in ((0,v,r),(1,r,v)):
            active = {p[side] for p in pairs if w[p[side]]=="X"}
            charges += len(active & fs[side])
            plain, test = pattern(w,row), pattern(w,other)
            allowed = {row[i][0] for i in range(a) if not plain[i] and test[i]}
            for i,t in runs(plain):
                if test[i]:
                    allowed.update(z for h in range(i,i+t) for z in row[h%a][:-1])
            assert len(active-allowed)<=ep*side
            counts[side].update(active&allowed)
    assert max(max(counts[i].values(),default=0) for i in (0,1)) <= b
    assert events==extra
    assert charges<=b*d+extra
    assert 2*a*k>=value-charges>=bound
    c["literal"] += 1


def build(w,rng):
    # Vary two- and four-step gaps inside X runs.
    h = []
    last = None
    for tag in w:
        if h:
            same = (tag=="X")==(last=="X")
            gap = (rng.choice((2,2,4)) if tag=="X" else 4) if same else 3
            h.append(h[-1]+gap)
        else:
            h.append(int(tag!="X"))
        if tag=="S":
            h.append(h[-1]+2)
        last = tag
    return "".join("H" if i in h else "P" for i in range(h[-1]+1))


def consequences(c):
    from audit_side import legal
    for m in range(19,31):
        for special in ([(4,2,4)],[(2,2)],[(2,4),(4,2)]):
            # Start with short gaps on both parities. The last X and Y
            # runs can grow arbitrarily. Try every free-end residue class.
            groups = special+[(4,)*(m-1-sum(len(t)+1 for t in special))]
            sites = []
            for k,q in enumerate(groups):
                sites.append(0 if not sites else sites[-1]+3)
                for g in q:
                    sites.append(sites[-1]+g)
                sites.append(sites[-1]+3)
                if k==len(groups)-1:
                    for _ in range(m-len(groups)):
                        sites.append(sites[-1]+2)
            w = "".join("H" if i in sites else "P" for i in range(sites[-1]+1))
            assert len(sites)==2*m and w[::2].count("H")==w[1::2].count("H")==m
            assert not any(legal(sites,p,len(w)+4) for p in (0,1))
            tokens, index = letters(w,0)
            assert sum(len(flags(tokens,index,len(w)+4,t)) for t in (-1,1))==2
            for opposite in (False,True):
                word = w if opposite else w+"P"
                join = opposite and m%4 in (0,1)
                k,plan0 = search(word,0,join,(0,1) if join else ())
                v = fold(word,k,plan0,join)
                assert 8*len(recount(word,v))>=8*(k//2+join)>=3*(2*m+opposite)
                c["balanced folds"] += 1

    for m in range(19,2000):
        for ex,ey in ((0,0),(1,0),(2,0),(0,1),(0,2),(1,1)):
            for x,y in ((m,m),(m,m+1),(m+1,m),(m+2,m)):
                g = (3*min(2*x+ex,2*y+ey)+7)//8
                z = min(x,y)
                first = (3*z+4)//2
                strict = (3*z+3+(z%2==0))//2+1
                score = ((strict if x<y else first)-1)//2
                if ex==ey==1:
                    if x<=y:
                        t = m-1
                        reduced = (3*t+3+(t%2==0))//2+1
                        score = max(score,(reduced-1)//2+1)
                    else:
                        score = max(score,(first-1)//2+1)
                if x>y:
                    score = max(score, first//2 if x==y+1 else (3*m+6)//4)
                if x==y and m%4==3:
                    score = max(score,(3*(m-1)+6)//4)
                if score<g:
                    ends = ex if x<y else ey
                    assert x!=y and x<=y+1 and ex*ey==0
                    assert (m%4==1 and ends) or (m%4==2 and ends==2)
                c["endpoint tests"] += 1


def main():
    rng = Random(7101)
    c = Counter()
    for n in range(4,10):
        for v in map("".join,product("XSL", repeat=n)):
            if v[0]!="X" or v.count("X")<=n//2 or v.count("X")==n:
                continue
            check(build(v,rng),0,c,True)
    print(c,flush=True)
    for _ in range(180):
        labels = list("X"*rng.randrange(5,25)+"S"*rng.randrange(2,9)+"L"*rng.randrange(1,14))
        rng.shuffle(labels)
        word = build(labels,rng)
        for p in (0,1):
            check(word,p,c,True)
            k,plan = search(word,p)
            assert len(recount(word,fold(word,k,plan)))>=k//2
            c["walks"] += 1
    consequences(c)
    print(c)


if __name__=="__main__":
    main()

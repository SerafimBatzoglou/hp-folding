"""S87 adversarial checks of the assignments, cyclic cuts, bounds and actual paths."""
from itertools import product
from random import Random
from audit_unit_switch import physical, stats
from restore_centers import slots, split, alignment, ends, candidate, search, fold
from strip import score


def grouping(seq):
    g = []
    for t in reversed(seq):
        if g and len(g[-1])==1 and abs(g[-1][0]-t)==2:
            g[-1] = (t,)+g[-1]
        else:
            g.append((t,))
    return g[::-1]


def replay(x,y,d):
    """Repeated cyclic deletion of consecutive X,Y tokens."""
    X = set(grouping(x[::d]))
    tokens = sorted(X|set(grouping(y[::d])),key=lambda g:d*g[-1])
    plain = tokens[:]
    while len(plain)>2*len(X)-len(tokens):
        j = next(i for i,g in enumerate(plain) if g not in X and plain[i-1] in X)
        del plain[j]
        del plain[j-1]
    j = tokens.index(plain[0])
    out = []
    stack = []
    rank = 0
    for g in tokens[j:]+tokens[:j]:
        if g in plain:
            assert not stack
            rank = 0
            out.append((g,(),0))
        elif g in X:
            stack.append(g)
        else:
            rank += 1
            out.append((stack.pop(0),g,rank))
    assert not stack
    real = slots(x,y,d)
    k = next(i for i,(r,s,t,_) in enumerate(real) if (r,s,t)==out[0])
    real = real[k:]+real[:k]
    for i,(r,s,t,blocked) in enumerate(real):
        assert out[i]==(r,s,t)
        u,v,_ = out[(i+1)%len(out)]
        assert blocked==bool(s and not v and len(u)==2 and d*(u[-1]-s[-1])==1)
    return real


def inspect(w,n,p,part,draw):
    value,plan = ends(part,n)
    seq = [i for x,y in plan for i in x]+[i for x,y in reversed(plan) for i in reversed(y)]
    if seq:
        assert len(set(seq))==len(seq)
        assert sum(a>b for a,b in zip(seq,seq[1:]+seq[:1]))==1
    prev = None
    for x,y,paid in part[:len(plan)]:
        left = x[0]%2==p
        assert x[0]%2!=y[0]%2
        a,b = (x,y) if left else (y,x)
        assert len(a)==1 or a[1]-a[0]==(2 if left else -2)
        assert len(b)==1 or b[1]-b[0]==(-2 if left else 2)
        normal = {(1,1):4,(1,2):6,(2,1):5,(2,2):8}[len(a),len(b)]
        assert paid<=normal
        if prev:
            d,e = (x[0]-prev[0][-1])%n,(prev[1][-1]-y[0])%n
            if not left:
                d,e = e,d
            if d%2:
                assert e>=3
                if len(b)==1 and e==3:
                    assert len(a)==1 and paid<=2+(d==1)
            else:
                assert d>=(4 if len(a)==1 else 2)
                assert e>=(4 if len(b)==1 else 2)
        prev = (x,y)
    if plan and draw:
        fold(w,value,plan)
        physical(w,plan,True)
    return value


def test(w,detail=True):
    sites = [[i for i,c in enumerate(w) if c=="H" and i%2==p] for p in (0,1)]
    n = len(w)+4+len(w)%2
    x,y = sorted(sites,key=lambda t:-len(grouping(t)))
    if not x or not y:
        return
    a,b = len(grouping(x)),len(grouping(y))
    v,plan = search(x,y,n)
    if plan:
        fold(w,v,plan)
        physical(w,plan,True)
    stats["instances"] += 1
    if a==b:
        stats["equal"] += 1
        return
    A,B = replay(x,y,1),replay(x,y,-1)
    blocked = [sum(s[3] for s in row) for row in [A,B]]
    q = [min(len(x)-a-bad,b)+bad for bad in blocked]
    lost = bonus = 0
    p = x[0]%2
    for tie in (0,1):
        seen = set()
        for shift in range(a):
            seq = alignment(A,B,shift,tie)
            basics = [(l,r,c) for l,r,c in seq if c>3]
            stats["inserted"] += len(seq)-len(basics)
            stats["shifts"] += 1
            for l,r,c in basics:
                key = (l[-1],r[-1])
                assert key not in seen
                seen.add(key)
                g,h = (l,r) if l[0]%2==p else (r,l)
                assert c==2+2*len(h)+(len(g)-1)*len(h)
                if len(g)==2:
                    bonus += len(h)
                    stats["restored"] += 1
            bonus += sum(c for _,_,c in seq if c<=3)
            for part in split(seq,n):
                if not part:
                    continue
                net = inspect(w,n,p,part,detail and tie==0 and
                              (shift==0 or any(t[2]<=3 for t in part)))
                assert net<=v
                lost += sum(c for _,_,c in part)-net
    u = sum(abs(i-j)==1 for i in x for j in y)
    assert lost<=2*(6*u+3*(len(x)-a))
    assert 3*bonus>=4*q[0]*q[1]


def main():
    rng = Random(871)
    for n in range(1,12):
        for w in product("HP",repeat=n):
            test("".join(w))
    for n in range(1,10):
        for k in (0,1,2,3):
            for pattern in ("HHHHHHHPHPH","HHHHHPHPHP","HHHPHPHPHHHH","HHHPPHHHPPHHH"):
                test("P"*k+(pattern+"P"*k)*n)
    for i in range(420):
        w = "".join(rng.choices(("HP","HHHP","HHHHHHHP")[i%3],k=rng.randint(10,90)))
        test(w)
    for i in range(80):
        test("".join("H"+"P"*rng.choice([0,0,0,1,1,2,12,53]) for t in range(22)))
    for m in (17,18,22,89,90,127,128,129,283,284,310,311):
        for n in (m,m+1,(253*m+199)//200+11,2*m):
            colors = [1]*m+[0]*n
            rng.shuffle(colors)
            letters = []
            for t in colors:
                if len(letters)%2!=t:
                    letters.append("P")
                letters.append("H")
            w = "".join(letters)
            value = score(w,candidate(w))
            if n>m+1:
                assert 4*value>=3*(m+1)
            else:
                assert 100000*value>=34297*(m+n+1)-185000
                if m>=284:
                    assert 50*value>=17*(m+n+1)
            stats["large examples"] += 1
    print(dict(stats))


if __name__=="__main__":
    main()

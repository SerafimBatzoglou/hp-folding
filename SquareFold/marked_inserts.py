"""S106. Insert isolated H runs in the S94 cuts and keep compatible marked credits."""
from bilateral import price, draw
from hook_pairs import options
from inserts import rows
from ledger import mark, transitions
from matched_edges import label, bonus, terminal
from swing import schedule
from unit_switch import costs

SIZES = {(29,30),(29,31),(32,33),(35,36),(38,39)}


def plans(word,p):
    n = len(word)+4+len(word)%2
    X,Y,gaps = rows(word,p)
    if not X or not Y:
        return
    sites = {i for i,c in enumerate(word) if c=="H"}
    tags = {g:label(g,sites,sites,1 if g[0]%2==p else -1) for g in X+Y}
    ring = sorted(X+Y)
    b = len(Y)
    for cut in range(len(ring)):
        order = ring[cut:]+ring[:cut]
        xx = [g for g in order[:b] if g[0]%2==p]
        yy = [g for g in reversed(order[b:]) if g[0]%2!=p]
        pairs = []

        def insert(g,t):
            h = min(len(gaps[g]),len(gaps[t]))
            pairs.extend(((i,),(j,)) for i,j in zip(gaps[g][:h],gaps[t][:h]))
            return 2*h+int(h>0)

        def xy(i):
            return order[i-1][0]%2==p and order[i][0]%2!=p

        w = insert(order[-1],order[0]) if xy(0) else 0
        cap = 0
        for i,(g,t) in enumerate(zip(xx,yy,strict=True)):
            last = i+1==len(xx)
            plain = bool(pairs) and pairs[-1][0][0]%2==p
            if last and (t[0]-g[0])%n<=2*(len(g)+len(t)-2):
                # Terminal first sites only. A switch pays the ordinary three.
                w += terminal(tags[g],tags[t]) if plain else 3
                pairs.append((g[:1],t[:1]))
                break
            if not pairs:
                cap = int((g[0]-t[0])%n>=5 and g[0]-1 in sites and t[0]+1 in sites)
            w += price(g,t)+(bonus(tags[g],tags[t]) if plain else 0)
            pairs.append((g,t))
            if not last or not xy(b):
                w += insert(g,t)
        if pairs:
            yield w//2-costs(pairs,n)+cap,w,pairs


def realize(word,w,plan):
    ring = word+'P'*(4+len(word)%2)
    n = len(ring)

    def choices(f,d,e,r,s,i,j):
        if d%2 or r or f==4:
            yield from options(f,d,e,r,side=True)
        else:
            a,b = mark(ring,i,i+s*d,s),mark(ring,j,j-s*e,-s)
            for out,extra,kind in transitions(a,b,f):
                yield out,"ledger/"+str(kind),1+extra

    _,steps = schedule(plan,n,positioned=choices,required=w-1)
    return draw(word,steps)


def candidate(word):
    lower,w,plan = max((v for p in (0,1) for v in plans(word,p)),
                       key=lambda r:r[0],default=(0,0,[]))
    if not plan:
        return [(i,0) for i in range(len(word))]
    return realize(word,w,plan)

"""Audit the extra-row state, the pending mate and full contact witnesses."""

from collections import Counter
from itertools import product
from random import Random

from bridge import plan, draw, step, select, estimate
from check_joined import recount, adjacent
from sparse import ceiling


def geometry(c):
    # A move may use only known free sites. Output promises are checked by
    # ray and half-plane containment in addition to new-site occupancy.
    for state,change in product("HVW",(False,True)):
        height = "HVW".index(state)
        start = [(0,0),(1,0) if state=="H" else (0,1)]
        lo = (5 if state=="W" else 3) if change else 2
        for d,e in product(range(lo,94,2),repeat=2):
            if state=="W" and not change and d<4:
                continue
            x,y,end = step(state,change,d,e)
            pending = state=="W" and not change
            assert len(x)==d and len(y)==e+2*pending+2*(end!="W")
            assert len(set(start+x+y)) == 2+len(x)+len(y)
            for j,arm in enumerate((x,y)):
                assert all(adjacent(a,b) for a,b in zip([start[j^change]]+arm,arm))
            assert all(j>height or (j>=0 and i>int(state=="H")) for i,j in x+y)
            other = (start[1] if state=="V" else y[1]) if end=="W" else y[-3]
            assert other!=y[-1] and adjacent(x[-1],other) and adjacent(x[-1],y[-1])
            a,b = x[-1]
            if end=="H":
                assert b>=height and y[-1]==(a+1,b)
                assert all(j<b or (j==b and i<=a+1) for i,j in start+x+y)
            else:
                assert y[-1]==(a,b+1)
                direction = -1 if state=="H" and not change else 1
                top = b+1+(end=="W")
                assert top>=height
                assert b>height or (direction==1 and a>=int(state=="H"))
                assert all(j<=top and (j<b or (i-a)*direction<=0) for i,j in start+x+y)
            c["moves"] += 1


def witness(w,seq,c):
    v,claims,trace = draw(w,seq)
    actual = recount(w,v)
    assert len(set((min(i,j),max(i,j)) for i,j in claims)) == 2*len(seq)
    assert all(tuple(sorted(t)) in actual for t in claims)
    c["walks"] += 1
    c["edges"] += len(claims)
    c["enter W"] += trace.count("VW")
    c["carry W"] += sum(a==b=="W" for a,b in zip(trace,trace[1:]))
    c["end W"] += trace.endswith("W")
    c["W to H"] += trace.count("WH")
    c["W to V"] += trace.count("WV")
    return trace


def assemble(start,advances,c):
    # Build the two arms independently as distances from opposite free ends.
    left = start
    pos = [0,0]
    pos[left] = 2
    parts = [(left,0,0)]
    for switch,d,e in advances:
        left ^= switch
        pos[not left] += d
        pos[left] += e
        parts.append((left,pos[not left],pos[left]))
        pos[left] += 2
    n = sum(pos)+6
    seq = [(l,x if l else n-1-x,n-1-y if l else y) for l,x,y in parts]
    h = {a for l,x,y in seq for a in (x,y,y-2 if l else y+2)}
    assert len(h)==3*len(seq) and n%2==0
    w = "".join("H" if j in h else "P" for j in range(n))
    if advances[0][1] >= 5:
        assert len(select(w,int(not start)))==2*len(seq), (w,seq,advances)
    return witness(w,seq,c)


def arithmetic():
    # Check the integer comparison independently using only the lower bounds.
    tests = 0
    for m in range(17,10001):
        for a,b in ((m,(m+1)//2),) if m%2 else (
                (m-1,m//2),(m,m//2),(m+1,m//2),(m+2,m//2),(m,m//2+1)):
            f = estimate(a,b)
            limit = 2*m+1 if a<=m==2*b else 2*m+2
            assert 16*f>=3*limit, (m,a,b,f,limit)
            tests += 1
    print(tests,"integer comparisons")


def main():
    c=Counter()
    geometry(c)
    arithmetic()
    print(c,flush=True)
    for n in range(16):
        for w in map("".join,product("HP",repeat=n)):
            for p in range(2):
                seq = plan(w,p)
                if seq:
                    witness(w,seq,c)
    print(c,flush=True)
    for start,ds,e0,e1,e2,r in product((False,True), (3,5,9), (2,4,12),
                                        (2,4,14),(2,6,10),range(10)):
        initial = [(True,ds,5),(False,2,e0)] + [(False,4,e1)]*r
        for tail in ([],[(True,5,5)],[(True,7,15)],[(False,6,e2)],[(False,14,e2)]):
            t = assemble(start,initial+tail,c)
            assert t.startswith("HV"+"W"*(r+1))
    print(c,flush=True)
    rng=Random(71603387)
    for turn in range(550):
        m = 2*rng.randint(10,36)
        x = m+rng.randint(0,6)
        if turn%3==0:
            x = m-rng.randint(0,5)
        z = list("X"*x+"S"*(m//2))
        rng.shuffle(z)
        h = [0]
        parity = int(z[0]=="S")
        short = False
        for i,t in enumerate(z):
            if i:
                if z[i-1]!=t:
                    d = 5
                    short = False
                elif t=="S":
                    d = rng.choice((2,2,4,8))
                else:
                    d = rng.choice((4,6,8) if short else (2,2,4,6))
                    if d==2 or d>=6:
                        short = d==2
                h.append(h[-1]+d)
            if t=="S":
                h.append(h[-1]+2)
        sites = set(h)
        w = "".join("H" if j in sites else "P" for j in range(h[-1]+1))
        seq = plan(w,parity)
        assert seq and 16*len(seq)>=3*ceiling(w)
        witness(w,seq,c)
    print(c)


if __name__=="__main__":
    main()

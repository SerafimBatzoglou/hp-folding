"""S83 audit. Independent optima, unit circles, contact claims, endpoint checks."""
from collections import Counter
from itertools import groupby,product
from random import Random

from bilateral import draw
from check_swing_counts import gain
from swing import schedule,search

stats = Counter()


def verify(word,joined,plan,*,required=None):
    n = len(word) if joined else len(word)+4+len(word)%2
    if not plan:
        return
    value,moves = schedule(plan,n,required=required)
    walk = draw(word,moves,joined=joined)
    assert len(set(walk))==len(word)==len(walk)
    def dist(i,j):
        x,y = walk[i]
        a,b = walk[j]
        return abs(x-a)+abs(y-b)
    assert all(dist(i,i+1)==1 for i in range(len(word)-1))
    claims = set()

    def add(i,j):
        edge = tuple(sorted((i,j)))
        assert word[i]==word[j]=="H" and abs(i-j)>1 and dist(i,j)==1
        assert edge not in claims
        claims.add(edge)

    last = None
    for s,x,y,z,kind,out in moves:
        if last:
            i,j = last if s==1 else last[::-1]
            if (x-i)%2:
                stats["switches"] += 1
            if kind=="square":
                add(i,x)
                add(j,y)
            if kind in ("right","share"):
                add(x,j)
            if kind=="left":
                add(i,y)
        add(j if kind=="side" else x,y)
        if y!=z:
            add(x,z)
        stats[kind] += 1
        last = (x,z) if s==1 else (z,x)
    assert len(claims)==value
    if joined:
        add(0,len(word)-1)
    stats["walks"] += 1
    stats["claimed"] += len(claims)


def exact(w,joined):
    # Enumerate every first match and every nested continuation, using original indices.
    n = len(w) if joined else len(w)+4+len(w)%2
    sites = [i for i,c in enumerate(w) if c=="H"]
    def go(start,end,lastx,lasty,fx,fy):
        opt = 0
        for i in range(start,end-2):
            if i%n not in sites:
                continue
            for j in range(i+3,end+1,2):
                if j%n not in sites:
                    continue
                for a in (0,1):
                    if a and (i+2)%n not in sites:
                        continue
                    if not a and i-lastx==2 and fx:
                        continue
                    for b in (0,1):
                        if b and (j-2)%n not in sites:
                            continue
                        if not b and lasty-j==2 and fy:
                            continue
                        if j-i-2*(a+b)<3:
                            continue
                        x,y = i+2*a,j-2*b
                        rest = go(x+2,y-2,x,y,not a or i-lastx==2 and fx,
                                  not b or lasty-j==2 and fy)
                        opt = max(opt,rest+3+a+b+a*b)
        return opt
    return max([0]+[go(i,i+n-3,-10,3*n,False,False) for i in sites])


def literal(rng):
    for k in range(600):
        count = rng.randint(1,31)
        # Generate two directions independently with simultaneous switches.
        turns = [rng.randrange(4)==0 for _ in range(count)]
        def arm():
            stream = []
            used = False
            pos = -3
            for j,turn in enumerate(turns):
                gap = 3 if j==0 else rng.choice((3,3,5,9)) if turn else rng.choice((2,2,4,4,8))
                if gap>2:
                    used = False
                pos += gap
                if used or rng.randrange(2):
                    stream.append((pos,pos+2))
                    pos += 2
                else:
                    stream.append((pos,))
                    used = True
            return stream
        x,y = arm(),arm()
        n = x[-1][-1]+y[-1][-1]+4
        assert n%2==0
        plan = [(a,tuple(n-1-i for i in b)) for a,b in zip(x,y)]
        hs = {p for item in plan for g in item for p in g}
        w = ''.join("H" if i in hs or rng.random()<.2 else "P" for i in range(n))
        verify(w,False,plan)
    # Explicitly exercise the unpadded closure and the parity-surplus regime.
    for j in range(180):
        s = ''.join(rng.choices('HHP',k=2*rng.randrange(3,40)))
        for joined in (True,False):
            w = "H"+s+"H"
            _,plan = search(w,joined)
            verify(w,joined,plan)
    for j in range(60):
        m = rng.randrange(17,42)
        sites = [0]*m+[1]*((6*m+4)//5+3)
        rng.shuffle(sites)
        h = []
        for c in sites:
            if not h:
                h.append(c)
            elif c:
                h.append(h[-1]+(rng.choice((2,4)) if h[-1]%2 else rng.choice((3,5))))
            else:
                h.append(h[-1]+(rng.choice((2,6)) if not h[-1]%2 else rng.choice((3,7))))
        bits = ["P"]*(h[-1]+1)
        for i in h:
            bits[i] = "H"
        if j%2:
            # A majority H may be adjacent to a minority site if we keep
            # the designated majority sites isolated.
            for i in h:
                if i%2==0 and i>=1 and bits[i-1]=='P' and rng.randrange(4)==0:
                    bits[i-1]='H'
        w = ''.join(bits)
        weight,plan = search(w)
        assert 8*(weight//2)>=3*(2*m+2)
        verify(w,False,plan)
        stats['surplus'] += 1


def optimum(word):
    n = len(word)
    prev = old = [0]*n
    for size in range(2,n+1):
        row = []
        for i,c in enumerate(word):
            z = word[(i+size-1)%n]
            val = max(prev[i],prev[(i+1)%n])
            if c//2!=z//2:
                val = max(val,old[(i+1)%n]+3+c%2+z%2+c%2*(z%2))
            row.append(val)
        prev,old = row,prev
    return max(prev)


def circle(word):
    counts = Counter(word)
    a,b = counts[0]+counts[1],counts[2]+counts[3]
    if not b or not a:
        return
    x,y = counts[1],counts[3]
    h = optimum(word)
    color = [c//2 for c in word]
    start = next(j for j in range(len(word)) if color[j]==0 and color[j-1]==1)
    groups = [len(list(g)) for _,g in groupby(color[start:]+color[:start])]
    A,B = groups[::2],groups[1::2]
    w = 3*a*b+x*b+y*a+x*y
    t = sum(gain(min(u,B[j-1]),min(v,z)) for u,v in zip(A,B) for j,z in enumerate(A))
    assert 2*(a+b)*h>=2*w+max(t,6*len(A)**2)
    if a!=b:
        if a<b:
            a,b,x,y = b,a,y,x
        e = min(b,x)
        q = 2*a*(3*b+y)-4*b*b+(b-y)**2+e*e
        assert 2*a*h>=q+max(3*b+y,max(0,e-b+y)**2)
    stats['circles'] += 1


def main():
    rng = Random(8371)
    for n in range(2,11):
        for bits in product("HP",repeat=n):
            w = "".join(bits)
            for joined in (False,True) if n>=6 and n%2==0 and bits[0]==bits[-1]=='H' else (False,):
                weight,plan = search(w,joined)
                assert weight==exact(w,joined),(w,joined,weight,plan)
                verify(w,joined,plan)
                stats['exact'] += 1
    literal(rng)
    for n in range(2,9):
        for w in product(range(4),repeat=n):
            circle(w)
    for _ in range(1500):
        circle([rng.randrange(4) for j in range(rng.randint(9,60))])
    print(dict(stats))


if __name__=="__main__":
    main()

"""S84. Repack matched H sites into pairs of arbitrary even length."""
from bilateral import draw
from discount import compressed
from strip import score
from swing import schedule


def legal(a,b,f):
    # a,b = 0 singleton, 2 short double, 4 long double.
    # f = incoming gaps of length two on the left (1) and right (2).
    if not a or not b:
        return a+b==2
    return not ((a==4 and f==2) or (b==4 and f==1))


def search(word,joined=False):
    """Maximize total matched size K. Guaranteed score is ceil(3K/2)."""
    ring,index = compressed(word,joined)
    n = len(ring)
    if n<6 or "H" not in ring:
        return 0,[]
    # v[width][4*i+f] optimizes the interval starting at i.
    # tail[width][4*i+t] forces both ends to be H, after any
    # number of inward shifts of two on each side named in t.
    # Tail scores include a sentinel 1 for feasibility.
    v = [[0]*(4*n) for _ in range(5)]
    tail = [[0]*(4*n) for _ in range(9)]
    trace,skip = [None]*4,[None]*4
    for w in range(4,n-1):
        row,prev = v[w%5],v[(w-1)%5]
        op = bytearray(4*n)
        trace.append(op)
        path = bytearray(4*n)
        skip.append(path)
        short = tail[(w-2)%9]
        line = tail[w%9]
        for i in range(n):
            j = (i+w-1)%n
            k = 4*i
            for f in range(4):
                left,right = prev[4*((i+1)%n)+(f&2)],prev[k+(f&1)]
                row[k+f] = max(left,right)
                op[k+f] = int(right>left)
            if w%2:
                continue
            ok = ring[i]==ring[j]=="H"
            for t in range(4):
                value = 1+v[(w-4)%5][4*((i+2)%n)+3] if ok else 0
                if t&1 and short[4*((i+2)%n)+t]>value:
                    path[k+t] = 1
                    value = short[4*((i+2)%n)+t]
                if t&2 and short[k+t]>value:
                    path[k+t] = 2
                    value = short[k+t]
                line[k+t] = value
            if not ok:
                continue
            for a,b in ((2,0),(0,2),(2,2),(2,4),(4,2),(4,4)):
                if w<4+a+b:
                    continue
                t = int(a==4)+2*int(b==4)
                base = tail[(w-a-b)%9][4*((i+a)%n)+t]
                if not base:
                    continue
                value = base+int(bool(a and b))
                for f in range(4):
                    if legal(a,b,f) and value>row[k+f]:
                        row[k+f] = value
                        op[k+f] = 2+3*(a//2)+b//2
    w = n-2
    i = max(range(n),key=lambda p:row[4*p])
    weight = row[4*i]
    f,plan = 0,[]
    while w>=4:
        action = trace[w][4*i+f]
        if action<2:
            f &= 1 if action else 2
            i = (i+1-action)%n
            w -= 1
            continue
        a,b = (2*h for h in divmod(action-2,3))
        x,y = index[i],index[(i+w-1)%n]
        t = int(a==4)+2*int(b==4)
        i,w = (i+a)%n,w-a-b
        while shift:=skip[w][4*i+t]:
            if shift==1:
                i = (i+2)%n
            w -= 2
        xx = (x,index[i]) if a else (x,)
        yy = (y,index[(i+w-1)%n]) if b else (y,)
        plan.append((xx,yy))
        i,w,f = (i+2)%n,w-4,3
    assert weight==sum(min(len(x),len(y)) for x,y in plan)
    return weight,plan


def fold(word,plan,joined=False):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word) if joined else len(word)+4+len(word)%2
    required = 3*sum(min(len(x),len(y)) for x,y in plan)
    value,steps = schedule(plan,n,required=required)
    walk = draw(word,steps,joined=joined)
    assert score(word,walk)>=value+joined
    return walk


def improve(word,current):
    k,plan = search(word)
    joined = False
    if len(word)>=6 and len(word)%2==0 and word[0]==word[-1]=="H":
        r,p = search(word,True)
        if p and (3*r+1)//2+1>(3*k+1)//2:
            k,plan,joined = r,p,True
    if not plan or (3*k+1)//2+joined<=score(word,current):
        return current
    return fold(word,plan,joined)

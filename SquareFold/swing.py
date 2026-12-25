"""S83. Optimize a nested sequence with two-step units on both arms."""
from bilateral import draw, mask, price
from discount import compressed
from hook_pairs import options
from strip import score


def search(word, joined=False):
    """Return maximum half-weight and pairs of units in inward order."""
    ring,index = compressed(word,joined)
    n = len(ring)
    if n<6 or 'H' not in ring:
        return 0,[]
    # A bit records that the two-step cluster just before this
    # boundary has used its singleton. A skipped position clears it.
    rows = [[[0]*4 for _ in range(n)] for _ in range(9)]
    trace = [None]*4
    for width in range(4,n):
        choose = bytearray(4*n)
        trace.append(choose)
        curr = rows[width%9]
        prev = rows[(width-1)%9]
        for i in range(n):
            j = (i+width-1)%n
            v = curr[i]
            for f in range(4):
                l,r = prev[(i+1)%n][f&2],prev[i][f&1]
                v[f] = max(l,r)
                choose[4*i+f] = int(r>l)
            if width%2 or ring[i]!='H' or ring[j]!='H':
                continue
            for flags in range(4):
                a,b = flags&1,flags>>1
                cost = 4+2*(a+b)
                if width<cost or (a and ring[(i+2)%n]!='H') or (b and ring[j-2]!='H'):
                    continue
                inner = rows[(width-cost)%9][(i+2+2*a)%n]
                charge = (3,4,6)[a+b]
                for f in range(4):
                    if f & ~flags:
                        continue
                    val = charge+inner[f | (3-flags)]
                    if val>v[f]:
                        v[f] = val
                        choose[4*i+f] = 2+flags

    size = n-1
    i = max(range(n),key=lambda t:curr[t][0])
    weight = curr[i][0]
    plan,f = [],0
    while size>=4:
        op = trace[size][4*i+f]
        if op<2:
            f &= 1 if op else 2
            i = (i+1-op)%n
            size -= 1
        else:
            flags = op-2
            j = (i+size-1)%n
            a,b = flags&1,flags>>1
            xx = (index[i],index[(i+2)%n]) if a else (index[i],)
            yy = (index[j],index[j-2]) if b else (index[j],)
            plan.append((xx,yy))
            f |= 3-flags
            i = (i+2+2*a)%n
            size -= 4+2*(a+b)
    assert weight==sum(price(x,y) for x,y in plan)
    return weight,plan


def schedule(pairs,n,*,required=None,choices=options,positioned=None,joint=None):
    """Keep two pending sites per arm. The low arm may change at any move."""
    table = {}
    old = previous = None
    before = {}
    for xx,yy in pairs:
        tab = {}

        def offer(key,value,trace):
            if key not in tab or tab[key][0]<value:
                tab[key] = value,trace

        color = xx[0]%2
        if old is None:
            for s,a,b in ((1,xx,yy),(-1,yy,xx)):
                for j in range(len(b)):
                    r = s*(b[0]-b[j])%n
                    for out,kind,gain in options("O",3,3,r):
                        move = s,a[0],b[0],b[j],kind,out
                        left = a[0],a[1:]
                        right = b[j],b[j+1:]
                        if s<0:
                            left,right = right,left
                        offer((mask(out,s),left,right),gain,(None,move))
        else:
            for (f,(i,x),(j,y)),(v,t) in table.items():
                if color!=old:
                    if i%2 != old:
                        continue  # Nothing consumed in the preceding block.
                    x,y = (),()
                offer((f,(i,x+xx),(j,y+yy)),v,t)
        for size in range(4,0,-1):
            for (f,(i,x),(j,y)),(v,t) in list(tab.items()):
                if min(len(x),len(y))!=size:
                    continue
                change = i%2 != color
                for s,p,a,q,b in ((1,i,x,j,y),(-1,j,y,i,x)):
                    entry = mask(f,-s if change else s)
                    if entry==5:
                        continue
                    for ia,u in enumerate(a):
                        d = s*(u-p)%n
                        for ib,w in enumerate(b):
                            e = s*(q-w)%n
                            for iz in range(ib,len(b)):
                                z = b[iz]
                                r = s*(w-z)%n
                                ways = (choices(entry,d,e,r,side=True) if positioned is None
                                        else positioned(entry,d,e,r,s,p,q))
                                for out,kind,gain in ways:
                                    move = s,u,w,z,kind,out
                                    left = u,a[ia+1:]
                                    right = z,b[iz+1:]
                                    if s<0:
                                        left,right = right,left
                                    offer((mask(out,s),left,right),v+gain,(t,move))
        if joint is not None:
            if previous is not None:
                for key,value,trace in joint(before,previous,(xx,yy)):
                    offer(key,value,trace)
            before,previous = table,(xx,yy)
        table = {k:v for k,v in tab.items() if max(len(k[1][1]),len(k[2][1]))<=2}
        old = color
    value,trace = max(table.values(),key=lambda r:r[0])
    steps = []
    while trace:
        trace,move = trace
        steps.append(move)
    if required is None:
        required = sum(price(*p) for p in pairs)-1
    assert 2*value>=required
    return value,steps[::-1]


def fold(word,plan,joined=False):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word) if joined else len(word)+4+len(word)%2
    value,steps = schedule(plan,n)
    walk = draw(word,steps,joined=joined)
    assert score(word,walk)>=value+joined
    return walk


def improve(word,current):
    weight,plan = search(word)
    joined = False
    if len(word)>=6 and len(word)%2==0 and word[0]==word[-1]=='H':
        w,p = search(word,True)
        if p and w//2+1>weight//2:
            weight,plan,joined = w,p,True
    if not plan or weight//2+joined<=score(word,current):
        return current
    return fold(word,plan,joined)

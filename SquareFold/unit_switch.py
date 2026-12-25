"""S85. Match separated centers against partners, allowing directed unit switches."""
from bilateral import cuts, draw, groups, price
from discount import compressed
from hook_pairs import unit_options
from strip import score
from swing import schedule


def search(word,p):
    """Return best net number of partner sites for X parity p."""
    ring,index = compressed(word,False)
    n = len(ring)
    if not n or "H" not in ring:
        return 0,[]
    dp = [[0]*n for _ in range(7)]
    trace = [None]*2
    for w in range(2,n+1):
        row,prev = dp[w%7],dp[(w-1)%7]
        choose = bytearray(n)
        trace.append(choose)
        for i in range(n):
            j = (i+w-1)%n
            a,b = prev[(i+1)%n],prev[i]
            row[i] = max(a,b)
            choose[i] = int(b>a)
            if w%2 or ring[i]!="H" or ring[j]!="H":
                continue
            left = int(i%2==p)
            for extra in (0,1):
                if extra and (w<4 or ring[(j-2 if left else i+2)%n]!="H"):
                    continue
                size = w-2*extra
                value = 1+extra-int(w==n)-int(size==2)
                if size>=6:
                    first = (i+(3 if left else 1+2*extra))%n
                    value += dp[(size-4)%7][first]
                if value>row[i]:
                    row[i] = value
                    choose[i] = 2+extra
    w = n
    i = max(range(n),key=lambda t:row[t])
    result,plan = row[i],[]
    while w>=2:
        op = trace[w][i]
        if op<2:
            w -= 1
            i = (i+1-op)%n
            continue
        j = (i+w-1)%n
        if i%2==p:
            plan.append(((index[i],),(index[j],index[j-2]) if op==3 else (index[j],)))
            i = (i+3)%n
        else:
            plan.append(((index[i],index[(i+2)%n]) if op==3 else (index[i],),(index[j],)))
            i = (i+(3 if op==3 else 1))%n
        w -= 4+2*(op-2)
    return result,plan


def costs(pairs,n):
    if not pairs:
        return 0
    (a,b),(c,d) = pairs[0],pairs[-1]
    return int((a[0]-b[0])%n==1)+int((d[-1]-c[-1])%n==1)


def symmetric(word,x,y):
    """S82 cuts with tight charges for the two caps and S83 rounding."""
    n = len(word)+4+len(word)%2
    best,plan = 0,[]
    for pairs in cuts(groups(x),groups(y[::-1])):
        a,b = pairs[-1]
        if (b[0]-a[0])%n < 1+2*(len(a)+len(b)-2):
            pairs.pop()
        val = sum(price(*t) for t in pairs)//2-costs(pairs,n)
        if val>best:
            best,plan = val,pairs
    return best,plan


def realize(word,plan,unit):
    if not plan:
        return [(i,0) for i in range(len(word))]
    n = len(word)+4+len(word)%2
    if unit:
        count = sum(len(a)+len(b)-1 for a,b in plan)
        value,steps = schedule(plan,n,required=2*count,choices=unit_options)
    else:
        value,steps = schedule(plan,n)
    walk = draw(word,steps)
    assert score(word,walk)>=value-costs(plan,n)
    return walk


def lists(word):
    h = [[i for i,c in enumerate(word) if c=="H" and i%2==p] for p in (0,1)]
    lim = min(map(len,h))+1
    return tuple(t[:lim] for t in h)


def candidate(word):
    x,y = lists(word)
    if not x or not y:
        return [(j,0) for j in range(len(word))]
    m = min(len(x),len(y))
    surplus = (283*m+215)//216+10
    wide = m>=17 and max(word[::2].count('H'),word[1::2].count('H'))>=surplus
    if wide:
        x,y = (sorted(i for i,c in enumerate(word) if c=="H" and i%2==p)[:surplus]
               for p in (0,1))
    val,plan = symmetric(word,x,y)
    other,t = symmetric(word,y,x)
    if other>val:
        val,plan = other,t
    unit = False
    for p in (0,1):
        k,t = search(word,p)
        if k>val:
            val,plan,unit = k,t,True
    walk = realize(word,plan,unit)
    assert score(word,walk)>=val
    if wide:
        assert 4*val>=3*(m+1)
    elif m>=17:
        u = len(x)+len(y)+1
        assert 1000*val>=341*u-1700
        if m>=99:
            assert 3*val>u
    return walk

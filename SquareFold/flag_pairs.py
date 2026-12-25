"""S90. Restore paired centers or match the marks at switched run ends."""
from bilateral import groups, cuts, price
from coupled_marks import fold as marked_fold
from restore_centers import slots, split
from switch_ends import ends, fold, plans as fixed_plans, thin
from coupled_marks import plans as symmetric_plans
from strip import score
from unit_switch import costs


def row(x,y,d):
    base = slots(x,y,d)
    out = []
    for i,(X,g,r,_) in enumerate(base):
        a,b,_,_ = base[(i+1)%len(base)]
        flag = bool(r and not b and a[-1]-g[-1]==d)
        out.append((X,g,r,flag))
    return out


def alignment(A,B,shift,tie):
    a = len(A)
    rows = A,B[shift:]+B[:shift]
    sender = []
    for t,u in zip(*rows):
        i,j = t[2],u[2]
        sender.append(None if i==j==0 else tie if i==j else int(i>j))
    pairs = []
    for i,s in enumerate(sender):
        if s is None:
            continue
        v,u = rows[s],rows[1-s]
        x,y = v[i][0],u[i][1]
        near = v[i-1][3] and sender[i-1]==1-s
        if near or len(y)==1:
            x = x[-1:]
        cost = 3+len(x) if len(y)==2 else 3-int(near)
        pairs.append((x,y,cost) if not s else (y,x,cost))
        j = (i+1)%a
        if v[i][3] and not u[j][2]:
            r,t = v[i][1][-1:],u[j][0][-1:]
            extra = 1+int(u[i][3])
            pairs.append((r,t,extra) if not s else (t,r,extra))
    return pairs


def directed(x,y,A,B,n):
    if not A:
        X,Y = groups(x),groups(y[::-1])
        assert len(X)==len(Y)
        for shift in range(len(X)):
            plan = []
            for g,h in zip(X,Y[shift:]+Y[:shift]):
                plan.append((g,h,3+len(g)) if len(h)==2 else (g[-1:],h,3))
            for part in split(plan,n):
                yield ends(part,n)
    else:
        for shift in range(len(A)):
            for tie in (0,1):
                for part in split(alignment(A,B,shift,tie),n):
                    yield ends(part,n)


def flags(A):
    """Representatives of all marked X and Y units in a symmetric reading."""
    X,Y = set(),set()
    for i,(_,g,_,flag) in enumerate(A):
        if flag:
            X.add(A[(i+1)%len(A)][0][0])
            Y.add(g[-1])
    return X,Y


def symmetric(x,y,A,n):
    # Feed X in increasing order, Y in decreasing order.
    if not A:
        return
    X,Y = flags(A)
    for pairs in cuts(groups(x),groups(y[::-1])):
        u,v = pairs[-1]
        if (v[0]-u[0])%n<=2*(len(u)+len(v)-2):
            pairs.pop()
        if pairs:
            extra = sum(g[0] in X and h[0] in Y for g,h in pairs[1:])
            w = sum(price(*pair) for pair in pairs)+extra
            yield w//2-costs(pairs,n),w,pairs


def threshold(m):
    return ((123*m+99)//100 if m<512 else (27*m+21)//22)+11


def candidate(word):
    sites = [[i for i,c in enumerate(word) if c=="H" and i%2==p] for p in (0,1)]
    m,M = sorted(map(len,sites))
    if not m:
        return [(i,0) for i in range(len(word))]
    wide = m>=17 and M>=threshold(m)
    count = threshold(m) if wide else m+int(M>m)
    x,y = sorted((h[:count] for h in sites),key=lambda g:(-len(groups(g)),len(g)))
    n = len(word)+4+len(word)%2
    a,b = len(groups(x)),len(groups(y))
    A,B = (row(x,y,1),row(x,y,-1)) if a>b else ([],[])
    v,w,plan = max(directed(x,y,A,B,n),key=lambda t:t[0])
    walk = fold(word,w,plan)
    if wide and m<256:
        val,h,pairs = max(fixed_plans(thin(x),y,n),key=lambda t:t[0])
        if val>v:
            walk,v = fold(word,h,pairs),val
    for backwards,data in ((False,A),(True,B)):
        if backwards:
            x,y = ([len(word)-1-i for i in reversed(g)] for g in (x,y))
            data = [(tuple(len(word)-1-i for i in X),tuple(len(word)-1-i for i in Y),r,f)
                    for X,Y,r,f in data]
        trials = [symmetric(x,y,data,n),symmetric_plans(x,y,n)]
        if wide:
            trials.append(symmetric_plans(y,x,n))
        for seq in trials:
            val,h,pairs = max(seq,key=lambda t:t[0],default=(0,0,[]))
            if val>v:
                q = marked_fold(word[::-1] if backwards else word,h,pairs)
                walk,v = (q[::-1] if backwards else q),val
    assert score(word,walk)>=v
    if wide and m!=18:
        assert 4*v>=3*(m+1)
    elif not wide and m>=512:
        assert 500*v>=173*(m+count+1)-1050
    return walk

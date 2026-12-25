"""S91–S100. Symmetric unit cuts with a credit for marked gaps on both arms."""
from bilateral import groups, cuts, price
from coupled_marks import fold
from unit_switch import costs, search, realize
from strip import score
from flag_pairs import row, directed, fold as directed_fold
from switch_ends import plans as fixed_plans, thin
from prior_double import plans as upgraded
from three_sponsors import plans as sponsored
from paired_slots import plans as paired


def label(g,C,O,d):
    """C and O are the two selected site sets and d is the reading direction."""
    first = g[0]-d in O
    if len(g)==1:
        return 3 if first else 0
    short = g[0]-2*d in C
    last = g[1]-d in O
    if first and last:
        return 8+short
    if first:
        return 4+short
    if last:
        return 6+short
    return 1+short


def bonus(i,j):
    if i>=8 and j>=8:
        return 2
    # When one of two marks is needed, keep the long entry or the internal mark.
    i,j = [4 if t==8 else 7 if t==9 else t for t in (i,j)]
    if i==3 or j==3:
        return 2*int(min(i,j)>=3)
    if min(i,j)==0:
        return 0
    if i==4 or j==4:
        return 1+int(i in (4,5,7) and j in (4,5,7))
    return int(min(i,j)>=5 and {i,j}!={5,6})


def terminal(i,j):
    """S94. Price for the two first sites alone at a noninitial last match."""
    return 3+int(3 in (i,j) or min(i,j)>=8)


def plans(x,y,n,*,inner=False):
    X,Y = groups(x),groups(y[::-1])
    yield from tagged_plans(X,Y,set(x),set(y),n,inner=inner)


def tagged_plans(X,Y,l,r,n,*,inner):
    """Use the supplied ordered units and membership sets for incoming marks."""
    A = {g:label(g,l,r,1) for g in X}
    B = {g:label(g,r,l,-1) for g in Y}
    for pairs in cuts(X,Y):
        a,b = pairs[-1]
        if (b[0]-a[0])%n<=2*(len(a)+len(b)-2):
            if inner and len(pairs)>1:
                h = sum(price(g,t) for g,t in pairs[:-1])
                h += sum(bonus(A[g],B[t]) for g,t in pairs[1:-1])
                h += terminal(A[a],B[b])
                kept = pairs[:-1]+[(a[:1],b[:1])]
                i,j = (g[0] for g in kept[0])
                cap = int((i-j)%n>=5 and i-1 in r and j+1 in l)
                yield h//2-costs(kept,n)+cap,h,kept
            pairs.pop()
        if pairs:
            w = sum(price(a,b) for a,b in pairs)
            w += sum(bonus(A[a],B[b]) for a,b in pairs[1:])
            # S92. Two selected H's one step inside the outside cap.
            i,j = (g[0] for g in pairs[0])
            cap = int((i-j)%n>=5 and i-1 in r and j+1 in l)
            yield w//2-costs(pairs,n)+cap,w,pairs


# S100. For m at least the first entry, use (rate*m)/100000 - 1,
# or select ceil(rate*m/1000)+offset majority sites for three eighths.
ORDINARY = [(160,69400),(192,69450),(256,69530),(320,69550),(512,69575),
            (768,69580),(1024,69590),(1536,69597),(2048,69600),
            (4096,69604),(8192,69605),(16384,69606)]
SURPLUS = [(256,1212,10),(256,1208,12),(512,1214,8),(512,1212,9),(1024,1208,11)]


# S104. Failed score at most (rate*m - 1000*loss)/100000.
# Loss is in hundredths of a contact.
JOINT_RATES = [(2048,69602,100),(4096,69605,100),(8192,69606,100),
               (12288,69607,100),(24576,69608,125),(30720,69608,100)]


def threshold(m):
    return (1227*m+999)//1000+7


def candidate(word, *, request=None):
    sites = [[i for i,h in enumerate(word) if h=="H" and i%2==p] for p in (0,1)]
    m,M = sorted(map(len,sites))
    if not m:
        return [(i,0) for i in range(len(word))]
    wide = m>=17 and M>=threshold(m)
    count = threshold(m) if wide else m+int(M>m)
    for start,ratio,offset in SURPLUS:
        target = (ratio*m+999)//1000+offset
        if m>=start and M>=target:
            count = min(count,target) if wide else target
            wide = True
    if request is not None:
        count,goal = request
        assert m>=24 and m<=count<=M
        wide = True
    x,y = sorted((h[:count] for h in sites),key=lambda h:(-len(groups(h)),len(h)))
    n = len(word)+4+len(word)%2
    best = 0
    walk = [(i,0) for i in range(len(word))]
    def reflected(h):
        return [len(word)-1-i for i in reversed(h)]

    for backwards in (False,True):
        a,b = (reflected(x),reflected(y)) if backwards else (x,y)
        val,w,pairs = max(plans(a,b,n,inner=True),key=lambda t:t[0],default=(0,0,[]))
        if val>best:
            q = fold(word[::-1] if backwards else word,w,pairs)
            best,walk = val,q[::-1] if backwards else q
    a,b = len(groups(x)),len(groups(y))

    def draw_directed(seq):
        nonlocal best,walk
        val,h,pairs = max(seq,key=lambda t:t[0])
        if val>best:
            best,walk = val,directed_fold(word,h,pairs)

    A,B = (row(x,y,1),row(x,y,-1)) if a>b else ([],[])
    draw_directed(directed(x,y,A,B,n))
    if a>b:
        draw_directed(upgraded(x,y,n))
        if not wide:
            draw_directed(sponsored(x,y,n))
        if not wide or m>=256:
            draw_directed(paired(x,y,n))
            draw_directed(paired(x,y,n,premium=True))
            draw_directed(paired(x,y,n,premium=True,extended=True))
    if m<(320 if wide else 288):
        draw_directed(fixed_plans(thin(x),y,n))
    U = m+m+int(M>m)+1
    def sufficient(v):
        if request is not None:
            return v>=goal
        if m<17:
            return True  # S16 is already in solve.best.
        if wide:
            return 4*v>=3*(m+1)
        if 26*(v+1)<9*U or 100000*v<34622*U-105332:
            return False
        return ((m<39 or 140*v>=47*U) and (m<78 or 50*v>=17*U)
                and (m<156 or 1000*v>=343*U))

    if not sufficient(best):
        val,pairs = search(word,x[0]%2)
        if val>best:
            best,walk = val,realize(word,pairs,True)
    if m>=288 and not wide:
        assert 100000*best>=34622*U-108100
    if not wide and m>=768:
        assert 100000*best>=69300*m-85000
        if m>=1024:
            assert 100000*best>=69312*m-130000
    if not wide and m>=256:
        assert 100000*best>69400*m-100000
    if not wide and m>=512:
        assert 100000*best>69450*m-100000
        assert 100000*best>69480*m-155000
        assert 100000*best>69500*m-180000
        assert 100000*best>=69420*m-205000
        if m>=640:
            assert 100000*best>=69400*m-155000
    if not wide:
        for start,rate in ORDINARY:
            if m>=start:
                assert 100000*(best+1)>rate*m
    if not wide:
        for start,rate,loss in JOINT_RATES:
            if m>=start:
                assert 100000*best>rate*m-1000*loss
    if not wide and m>=17:
        # S99. Both estimates apply to the ordinary comparison against U.
        assert 26*(best+1)>=9*U
        assert 100000*best>=34622*U-105332
    if not wide and m>=25:
        # S111. Both counts and both limits refer to the ordinary selection.
        assert 100000*best>=34813*U-160000
        if m>=512:
            assert 100000*best>69626*m-(90000 if M>m else 125000)
    actual = score(word,walk)
    assert actual>=best and sufficient(actual)
    return walk

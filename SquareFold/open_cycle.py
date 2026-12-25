"""Symmetric cuts on a closed chain. Count the final opening separately."""
from bilateral import cuts, price
from coupled_marks import fold
from strip import score
from unit_switch import costs


def units(sites, n, direction):
    # The two parities need not have a common break in their clusters.
    entries = []
    for i in sorted(sites):
        if (i - 2*direction) % n in sites:
            continue
        cluster = [i]
        while (j := (cluster[-1] + 2*direction) % n) in sites:
            cluster.append(j)
        k = len(cluster) % 2
        if k:
            entries.append((i,))
        entries.extend(tuple(cluster[j:j+2]) for j in range(k, len(cluster), 2))
    assert sum(map(len, entries)) == len(sites)
    return entries


def plans(word):
    n = len(word)
    chosen = [{i for i in range(p,n,2) if word[i]=="H"} for p in (0,1)]
    X,Y = sorted(chosen, key=lambda s:-len(units(s,n,1)))
    for rev in (False,True):
        if rev:
            X,Y = ({n-1-i for i in arm} for arm in (X,Y))
        for pairs in cuts(units(X,n,1),units(Y,n,-1)):
            x,y = pairs[-1]
            if (y[0]-x[0])%n <= 2*(len(x)+len(y)-2):
                pairs.pop()
            if not pairs:
                continue
            w = sum(price(x,y) for x,y in pairs)
            for x,y in pairs[1:]:
                if len(x)==1 and (x[0]-1)%n in Y and any((j+1)%n in X for j in y):
                    w += 2
            yield w//2-costs(pairs,n)+1,rev,w,pairs


def applicable(word):
    return (len(word)%2==0 and len(word)>=56 and word[0]==word[-1]=="H"
            and word[::2].count("H")==word[1::2].count("H")
            and word[::2].count("H") in (28,31,34,37))


def candidate(word):
    n = len(word)
    assert not n%2 and word[0]==word[-1]=="H"
    m = word[::2].count("H")
    assert m==word[1::2].count("H") and m>=4
    if n==2*m:
        return [(i,0) for i in range(m)] + [(i,1) for i in reversed(range(m))]
    val,rev,w,pairs = max(plans(word),key=lambda t:t[0])
    s = -1 if rev else 1
    walk = fold(word[::s],w,pairs,joined=True)[::s]
    assert score(word,walk)>=val
    return walk


def marked_plans(word):
    """S134. Apply S94 in both directions on the original circle."""
    from matched_edges import tagged_plans
    n = len(word)
    sites = [{i for i in range(p,n,2) if word[i]=="H"} for p in (0,1)]
    X,Y = sorted(sites,key=lambda arm:-len(units(arm,n,1)))
    for step in (1,-1):
        if step<0:
            X,Y = ({n-1-i for i in arm} for arm in (X,Y))
        # The S91 labels and S92 outside cap query neighbors up to two
        # steps away. Include periodic images only for these queries.
        l,r = ({i+d for i in arm for d in (-n,0,n)} for arm in (X,Y))
        for v,w,plan in tagged_plans(units(X,n,1),units(Y,n,-1),l,r,n,inner=True):
            yield v+1,step,w,plan


def enhanced(word):
    walk = candidate(word)
    if "P" not in word:
        return walk
    v,step,w,plan = max(marked_plans(word),key=lambda t:t[0])
    if score(word,walk)>=v:
        return walk
    result = fold(word[::step],w,plan,joined=True)[::step]
    assert score(word,result)>=v
    return result

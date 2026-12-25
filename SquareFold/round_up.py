"""Round up a weighted square HP matching by switching or adding a partner."""

from priced import blocks, both, draw, optimize
from strip import score


def varied(w):
    """Maximize half-weight, then the number of orientation changes."""
    n = len(w)
    if n<2:
        return 0,[]
    a = n+1
    # The preceding orientation is freely chosen at the outermost pair.
    # Thus every nonempty list also gets one constant initial bonus.
    dp = [[[0]*(n+1) for _ in w] for _ in range(2)]
    for length in range(2,n+1):
        for i in range(n):
            j = (i+length-1)%n
            u = (i+1)%n
            left = int(w[i]=="X")
            pay = 0
            if left!=(w[j]=="X"):
                pay = a*(3+int("S" in (w[i],w[j])))+dp[left][u][length-2]
            for prev in (0,1):
                dp[prev][i][length] = max(dp[prev][u][length-1],dp[prev][i][length-1],
                                          pay+(prev!=left) if pay else 0)
    value,prev,i = max((dp[b][i][n],b,i) for b in (0,1) for i in range(n))
    pairs = []
    length = n
    while length>1 and dp[prev][i][length]:
        u = (i+1)%n
        row = dp[prev]
        if row[i][length]==row[u][length-1]:
            i,length = u,length-1
        elif row[i][length]==row[i][length-1]:
            length -= 1
        else:
            j = (i+length-1)%n
            pairs.append((i,j))
            prev,i,length = int(w[i]=="X"),u,length-2
    return value//a,pairs


def spare(w,h):
    """Find q centers against q+1 units with half-weight h+3 and two L's."""
    n = len(w)
    for i,v in enumerate(w):
        if v!="X":
            continue
        q,l,s = 0,w.count("L"),w.count("S")
        for k in range(i,i+n):
            z = w[k%n]
            if z!="X":
                s -= z=="S"
                l -= z=="L"
                continue
            q += 1
            need = h-3*q
            singles = q+1-need
            if need<0:
                break
            if 0<=need<=s and 2<=singles<=l:
                left = [j%n for j in range(i,k+1) if w[j%n]=="X"]
                right = []
                for j in range(i+n-1,k,-1):
                    if w[j%n]=="L" and singles:
                        right.append(j%n)
                        singles -= 1
                    elif w[j%n]=="S" and need:
                        right.append(j%n)
                        need -= 1
                assert len(left)==q and len(right)==q+1
                return left,right
    return None


def improved_plan(u,h,original):
    w = "".join(a for a,_ in u)
    if len(original)>1:
        return original
    weight,pairs = varied(w)
    assert weight==h
    plan = blocks(u,pairs)
    if len(plan)>1:
        return plan
    found = spare(w,h)
    if found is None:
        return None
    xx,yy = found
    return [(1,[u[i][1][0] for i in xx],[y for j in yy for y in reversed(u[j][1])])]


def raise_score(word,u,h,plan):
    extra = improved_plan(u,h,plan)
    if not extra:
        return None
    n = len(word)+4+len(word)%2
    value,moves = max((optimize(g,n,triples=True) for g in both(extra)),key=lambda t:t[0])
    assert 2*value>=h+1
    walk,claims = draw(word,moves)
    assert len(claims)==value and score(word,walk)>=value
    return walk

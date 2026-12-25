"""Optimize the S63 guarantee over either parity and both choices of closure."""

from hook_pairs import fold
from sharpen import count
from strip import score


def half_weight(x, y, s):
    """Numerical lower bound when s disjoint Y pairs have been grouped."""
    b, ell = y - s, y - 2*s
    a, q = max(x,b), min(x,b)
    if not q:
        return 0
    f = count(a,q)
    h = max(3*f, 4*f-ell, (3*q+min(q,s)+1)//2)
    if q%2 and s:
        h = max(h, 3*((q+1)//2)+1)
    if x>b:
        w = 2*x*(3*b+s) - 4*b*b + ell*ell + 3*b + s
        h = max(h, (w+2*x-1)//(2*x))
    return h


def guaranteed(x, y):
    if not x or not y:
        return 0
    h = min(half_weight(x, y, s) for s in range(y//2+1))
    limit = 3*((x+1)//2+1)//2
    return max(h//2, min(y, limit, (h+1)//2))


# O/E and o/e are the parity of the last Y cluster. Lowercase
# means that its left neighbor was a pair at distance three on
# both sides, so a final odd count costs one exception.
TAGS = "OEoeABCXTUV"


def append(tag, gap, center):
    if gap < 2:
        return None
    if tag in "OEoe":
        if not center and gap == 2:
            return {"O":"E", "E":"O", "o":"e", "e":"o"}[tag], 0
        pay = int(tag == "o")
        if not center:
            return "O", pay
        # A has a long incoming gap. B and C have a short gap after
        # an odd and an even cluster, respectively.
        return ("A" if gap>=5 else "B" if tag in "Oo" else "C"), pay
    if not center:
        if gap==3 and tag in "UV":
            return "o", int(tag == "U")
        return "O", 0
    if tag in "TUV":
        return None
    if gap==2:
        if tag=="X":
            return None
        return {"A":"T", "B":"U", "C":"V"}[tag], 0
    return "X", 0


def eligible(h,p,n):
    """Check one trace directly, counting odd clusters at tight pairs."""
    if not h or h[0]+n-h[-1]<3 or any(b-a<2 for a,b in zip(h,h[1:])):
        return False
    yy = {i for i in h if i%2!=p}
    if not yy or len(yy)==len(h):
        return False
    odd = set()
    for i in yy:
        if i-2 not in yy:
            j=i
            while j+2 in yy:
                j+=2
            if (j-i)%4==0:
                odd.update((i,j))
    exceptions = 0
    for j,i in enumerate(h):
        if i%2!=p or (h[(j+1)%len(h)]-i)%n != 2:
            continue
        a,b = h[j-1],h[(j+2)%len(h)]
        if a not in yy or b not in yy:
            return False
        if (i-a)%n == (b-i-2)%n == 3:
            exceptions += (a in odd) + (b in odd)
    return exceptions <= 1


def frontier(word, p, joined=False):
    """For each positive X count find the largest positive Y count.

    Each initial state describes the previous selected H just before
    position zero. Require the same state after a full circuit.
    """
    n = len(word)
    if joined and (n < 4 or n%2 or word[0] != "H" or word[-1] != "H"):
        return {}
    ring = word if joined else word + "P"*(4 + n%2)
    out = {}
    for initial in TAGS:
        for age in range(1 if joined else 5, 6):
            dp = {(initial,age,0,0):(0,None)}
            for i, letter in enumerate(ring):
                nxt = {}
                center = i%2 == p
                for (tag, gap, x, used), (y, trace) in dp.items():
                    skip = tag, min(gap+1,5), x, used
                    if skip not in nxt or nxt[skip][0] < y:
                        nxt[skip] = y, trace
                    if letter != "H" or (trace is None and gap < 3):
                        continue
                    dest = append(tag, gap, center)
                    if dest is None or used+dest[1]>1:
                        continue
                    take = dest[0], 1, x+center, used+dest[1]
                    count = y+(not center)
                    if take not in nxt or nxt[take][0] < count:
                        nxt[take] = count, (i,trace)
                dp = nxt
            for (tag,gap,x,used),(y,trace) in dp.items():
                if (tag,gap)!=(initial,age) or not x or not y:
                    continue
                if x not in out or out[x][0]<y:
                    out[x] = y, trace
    return out


def optimize(word):
    """Return (certified contacts, selected indices, center parity, closed)."""
    best = 0
    answer = 0, [], 0, False
    for p in (0,1):
        for joined in (False,True):
            for x,(y,trace) in frontier(word,p,joined).items():
                value = guaranteed(x,y)+joined
                if value <= best:
                    continue
                h = []
                while trace is not None:
                    i, trace = trace
                    h.append(i)
                h.reverse()
                n = len(word)
                assert eligible(h,p,n if joined else n+4+n%2)
                best = value
                answer = value,h,p,joined
    return answer


def improve(word, current):
    value,h,p,joined = optimize(word)
    if value <= score(word,current):
        return current
    walk = fold(word,h,p,joined)
    assert score(word,walk) >= value
    return walk

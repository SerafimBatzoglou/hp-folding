"""Two-copy alignments with recoveries at noncoincident run ends."""

from balance import slots


def runs(mark):
    a = len(mark)
    for i, hit in enumerate(mark):
        if hit and not mark[i-1]:
            t = 1
            while mark[(i+t) % a]:
                t += 1
            yield i, t


def rows(word):
    w = word.replace("L", "Y").replace("S", "Y")
    assert w.count("X") > w.count("Y") > 0
    return slots(w), slots(w, True)


def pattern(word, row):
    return [word[z[-1]] != "X" for z in row]


def recovery(word):
    # The sum over all shifts, counting a coincident end only once.
    u, v = (pattern(word, row) for row in rows(word))
    a, b = len(u), sum(u)
    r, s = list(runs(u)), list(runs(v))
    total = len(r) * len(s)
    for markers, other in ((r, v), (s, u)):
        for i, t in markers:
            total += sum(other[j] and not other[(j+t-1) % a]
                         and not other[(j+t) % a] for j in range(a))
    assert a*total >= b*(a-b)
    return total


def bound(word):
    """Lower bound in whole contacts after the two-direction theorem."""
    a, l = word.count("X"), word.count("L")
    b = len(word) - a
    e = recovery(word)
    pairs = (2*a*b - b*b + e + 2*a - 1) // (2*a)
    half = (2*a*(4*b-l) - 4*b*b + l*l + 3*e + 2*a-1) // (2*a)
    return max(4*pairs - l, half) // 2


def alignment(word, left, right, multiple=False):
    """Produce a list of token pairs on two copies, with the number of extras."""
    a = len(left)
    p, q = pattern(word, left), pattern(word, right)
    # Reserve a whole run and the following common plain slot(s).
    events = {}
    for side, (f,g) in enumerate(((p,q), (q,p))):
        for start, size in runs(f):
            end = (start+size) % a
            if g[start] and not g[end]:
                k = 1
                if multiple:
                    row = (left,right)[side]
                    h = 1
                    while g[(start+h)%a]:
                        h += 1
                    # Column j contains the h-th X of this marked run.
                    j, count = 0, 0
                    while count < h:
                        count += len(row[(start+j)%a])-1
                        j += 1
                    while k<h-j+1 and not (f[(end+k)%a] or g[(end+k)%a]):
                        k += 1
                if end not in events or k >= events[end][-1]:
                    events[end] = (start, size, side, k)
    active = {s:(t,side,k) for s,t,side,k in events.values()}
    assert len(active) == len(events)
    first = next(iter(active), next(j for j in range(a) if not p[j]))
    pairs = []

    def emit(source, partners, switch):
        assert len(source) >= len(partners)
        pairs.extend((y,x) if switch else (x,y) for x,y in zip(source, partners))

    def xs(row, start, size):
        return [x for j in range(start, start+size) for x in row[j % a] if word[x] == "X"]

    def ys(row, start, size):
        return [row[j % a][-1] for j in range(start, start+size)]

    j = first
    while j < first+a:
        i = j % a
        if i in active:
            t, switch, k = active[i]
            f, g = (right, left) if switch else (left, right)
            h = 1
            while word[g[(i+h) % a][-1]] != "X":
                h += 1
            assert h <= t
            emit(xs(f,i,h), ys(g,i,h), switch)
            emit(xs(g,i+h,t-h+k), ys(f,i+h-k,t-h+k), not switch)
            j += t+k
        elif p[i] and q[i]:
            switch = p[i-1]
            f, g = (right,left) if switch else (left,right)
            h = 1
            while p[(i+h) % a] and q[(i+h) % a]:
                h += 1
            emit(xs(f,i,h), ys(g,i,h), switch)
            j += h
        else:
            if p[i] != q[i]:
                pairs.append((left[i][-1],right[i][-1]))
            j += 1
    assert j == first+a
    return pairs, sum(e[-1] for e in events.values())

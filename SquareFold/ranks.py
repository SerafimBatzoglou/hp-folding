"""A count of savings on mixed overlaps, independent of the chosen shift."""

from recover import pattern, recovery, rows, runs


def depths(word, row):
    """Return the positive rank of each partner inside its marked run."""
    a = len(row)
    out = {}
    for i, t in runs(pattern(word, row)):
        for k in range(t):
            out[row[(i+k) % a][-1]] = k+1
    return out


def statistics(word):
    a = word.count("X")
    b = len(word)-a
    assert a > b > 0
    u,v = [depths(word,row) for row in rows(word)]
    assert set(u) == set(v)
    money = 0
    for left, right in ((u,v),(v,u)):
        small = [0]*(b+1)
        for j,d in right.items():
            if word[j] == "L":
                small[d] += 1
        for j in range(1,b+1):
            small[j] += small[j-1]
        money += sum(small[d-1] for i,d in left.items() if word[i]=="S")
    depth = sum(u[i]+v[i]-2 for i in u if word[i]=="S")
    assert money >= depth-word.count("S")**2
    return recovery(word),money,depth


def lower(word):
    """Certified lower bound on twice the value of the nested matching."""
    a,l = word.count("X"),word.count("L")
    b = len(word)-a
    e,m,_ = statistics(word)
    count = (2*a*b-b*b+e+2*a-1)//(2*a)
    weight = (2*a*(4*b-l)-4*b*b+l*l+3*e+m+2*a-1)//(2*a)
    return max(3*count,4*count-l,weight)


def changes(word):
    units = [c for c in word if c != "X"]
    return sum(t=="L" and units[i-1]=="S" for i,t in enumerate(units))


def sufficient(word, p):
    """A count-only test incorporating both neighboring H's and two-step gaps."""
    from priced import retain, units
    h = [i for i,t in enumerate(word) if t=="H"]
    m = min(word[j::2].count("H") for j in (0,1))
    chosen = retain(h,p)
    cost = max(0,m-sum(i%2==p for i in chosen))
    labels = "".join(t for t,_ in units(chosen,p))
    k = min(changes(labels),m)
    return 2*k*k > 3*m*(3*cost+4)

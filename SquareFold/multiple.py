"""Recover more than one pair at a run end in the circular matching bound."""

from recover import rows, runs, pattern


def describe(word, row):
    mark = pattern(word, row)
    n = len(row)
    free = [0]*n
    run = 0
    for j in reversed(range(2*n)):
        run = 0 if mark[j%n] else run+1
        free[j%n] = run
    info = []
    for i,t in runs(mark):
        columns = [j for j in range(t) for _ in row[(i+j)%n][:-1]]
        assert len(columns)==t and all(j<=k for k,j in enumerate(columns))
        info.append((i,t,[k-j+1 for k,j in enumerate(columns)]))
    return info, free


def counts(word):
    """List (old, new) bonus counts for every left shift of the second row."""
    a = word.count("X")
    u,v = [describe(word,row) for row in rows(word)]
    events = [{} for _ in range(a)]
    for side, ((left,p),(right,q)) in enumerate(((u,v),(v,u))):
        for i,t,limit in left:
            for j,b,_ in right:
                for h in range(1,min(b,t)+1):
                    # Align the final h marked slots of the other run
                    # with the first h slots of this one.
                    delta = (j+b-h-i)%a
                    end = (i+t)%a
                    k = min(limit[h-1],p[end],q[(end+delta)%a])
                    if k:
                        shift,z = ((-delta)%a,(end+delta)%a) if side else (delta,end)
                        e = events[shift]
                        e[z] = max(k,e.get(z,0))
    return [(len(e),sum(e.values())) for e in events]


def windows(word):
    """Bounds using only the lengths of the runs and the plain positions."""
    u,v = [describe(word,row) for row in rows(word)]
    if max(t for _,t,_ in u[0])>max(t for _,t,_ in v[0]):
        u,v = v,u
    a = word.count("X")
    b = len(word)-a
    def richest(length):
        hits = [int(t>0) for t in v[1]]
        best = last = sum(hits[:length])
        for j in range(a-1):
            last += hits[(j+length)%a] - hits[j]
            best = max(best,last)
        return best
    return max(t for _,t,_ in v[0]),richest(b),sum(richest(t) for _,t,_ in u[0])

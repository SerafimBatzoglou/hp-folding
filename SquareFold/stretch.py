"""Use surplus X slots in the two compressed rows to vary alignment length."""

from ranks import statistics
from recover import pattern, rows, runs


def pieces(word, row):
    # A piece is a maximal plain run, in decreasing order of length.
    return sorted(((length,start) for start,length in
                   runs([not v for v in pattern(word,row)])), reverse=True)


def enlarged(word, row, extra):
    """Return the total length and marked coordinates after stretching."""
    plain = pieces(word,row)
    changes = {i:x for (_,i),x in zip(plain,extra)}
    marks = []
    n = 0
    for i,s in enumerate(row):
        if word[s[-1]]!="X":
            marks.append(n)
        n += 1+changes.get(i,0)
    return n,marks


def room(p,n,marks):
    """Minimum number of intervening plain slots in p+1 consecutive marks."""
    b = len(marks)
    if p>=b:
        return n
    doubled = marks+[i+n for i in marks]
    return min(doubled[i+p]-marks[i]-p for i in range(b))


def stretch(word,limit=None):
    """Largest lossless common increments on the sorted paired plain runs."""
    u,v = rows(word)
    pu,pv = pieces(word,u),pieces(word,v)
    if limit is None:
        limit = len(u)
    add = [limit]*min(len(pu),len(pv))
    while True:
        a,x = enlarged(word,u,add)
        _,y = enlarged(word,v,add)
        nxt = [min(k,room(p,a,y),room(q,a,x))
               for k,(p,_),(q,_) in zip(add,pu,pv)]
        if nxt==add:
            return add
        add = nxt


def counts(word,add):
    """Loss in pair count for each shift, with possibly excessive increments."""
    u,v = rows(word)
    assert all(k>=0 for k in add) and len(add)<=min(len(pieces(word,r)) for r in (u,v))
    n = len(u)+sum(add)
    out = [0]*n
    for side,(s,t) in enumerate(((u,v),(v,u))):
        _,marks = enlarged(word,t,add)
        prefix = [0]
        marked = set(marks)
        for j in range(2*n):
            prefix.append(prefix[-1]+(j%n in marked))
        shifts = {i:k for (_,i),k in zip(pieces(word,s),add)}
        start = {}
        total = 0
        for i in range(len(s)):
            start[i] = total
            total += 1+shifts.get(i,0)
        for (p,i),k in zip(pieces(word,s),add):
            if not k:
                continue
            for d in range(n):
                j = (start[i]+(-d if side else d))%n
                out[d] += max(0,prefix[j+p+k]-prefix[j]-p)
    return out


def bounds(word,add):
    """Return cardinality and half-contact lower bounds using this extension."""
    word = word.replace("Y","S")  # Treat generic partners as S for the optional weight.
    a,l = word.count("X"),word.count("L")
    b = len(word)-a
    n = a+sum(add)
    loss = sum(counts(word,add))
    _,m,_ = statistics(word)
    f = (2*n*b-b*b-loss+2*n-1)//(2*n)
    w = (2*n*(4*b-l)-4*b*b+l*l+m-4*loss+2*n-1)//(2*n)
    return f,max(w,3*f,4*f-l)

"""S100. Permit a one-step switch to a Y double after a discounted split."""
from check_one_sponsor import letters as old, advance, add


def letters(root,prior):
    ready = prior[2]
    for x,y,w,bits in old(root,prior[:2]):
        switch = ready and x[0]%2
        # The first bit is allowed only at ordinary double X feeds.
        yield x,y,w,bits+(False,)
        if switch and (len(y)==4 or y[1:]==(2,) and w<=5):
            yield x,(1,)+y[1:],w,bits+(False,)
        if bits[0]:
            yield x,y,2+len(y),bits+(True,)
            if switch and len(y)==2:
                yield x,(1,2),4,bits+(True,)


def check():
    states = [(None,0,(False,False,False))]
    keep = {}
    edges = 0
    for row,side,prior in states:
        for a,b,w,bits in letters(row is None,prior):
            new = side^(a[0]%2)
            nxt = advance(row,b,a,w) if new else advance(row,a,b,w)
            edges += 1
            assert max(nxt.values())>=-1
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            key = new,bits
            old = keep.setdefault(key,[])
            if not any(all(cover.get(k,-100)>=v for k,v in prev.items()) for prev in old):
                old.append(nxt)
                states.append((nxt,*key))
    return len(states),edges


if __name__=="__main__":
    print("states and edges",check())

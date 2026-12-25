"""S98. Forward drawing induction with both history bits in physical coordinates."""
from check_paired_slots import letters as base, advance, add


def letters(root,prior):
    for x,y,w,allow in base(root,prior[0]):
        prev = len(y)==4 or y[1:]==(2,)
        yield x,y,w,(allow,prev)
        if root or w!=5:
            continue
        if x[0]%2:
            yield x,(5,2),6,(False,True)
        elif prior[1]:
            yield x,y,6,(False,True)


def check():
    states = [(None,0,(False,False))]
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

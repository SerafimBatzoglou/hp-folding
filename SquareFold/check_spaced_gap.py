"""S114. Forward drawing induction in half contacts."""
from functools import lru_cache
from check_swing import moves as ordinary, add
from check_inserts import feeds
from check_three_gap import advance, moves as earlier
from spaced_gap import special


@lru_cache(None)
def moves(f,x,y,*,short=False):
    # Six on Y marks a fixed third step. Eight denotes any interior
    # odd step with both distances at least three. Its lower bound is six.
    b = tuple(6 if t==8 else t for t in y)
    out = set()
    for g,p,q,gain in ordinary(f,x,b):
        out.add((g,p,y[len(b)-len(q):],gain))
    if y[0]==6:
        for g,p,q,gain in earlier(f,x,b):
            out.add((g,p,y[len(b)-len(q):],gain))
    if y[0]==8:
        for i in range(1,len(x)+1):
            for j in range(1,len(y)+1):
                # The length tests use the smallest realizable split.
                for t in range(j,min(j+1,len(y))+1):
                    for g,_,gain in special(f,sum(x[:i]),sum(b[:j]),sum(b[j:t]),3,short):
                        out.add((g,x[i:],y[t:],2*gain))
    return out


def joint(row,gap):
    # S115. Ordinary routes may process the feeds separately, paying
    # the extra half at the second. A direct drawing consumes everything.
    first = advance(row,(4,),(4,2),False,4,moves)
    nxt = advance(first,(4,),(gap,2),False,5,moves)
    for (f,x,y),v in row.items():
        if f==5 or sum(x)%2 or sum(y)%2:
            continue
        add(nxt,(4,(),()),v+1)
        if f<4:
            add(nxt,(0,(),()),v+1)
    return nxt


def check(joined=False,wide=False):
    states = [(None,False,0,False)]
    bank = {}
    edges = marked = singles = paired = extended = 0
    for row,flipped,owed,ready in states:
        letters = list(feeds(row,flipped))
        if row and not flipped:
            letters += [((6,),b,False,0) for b in ((4,),(4,2),(2,2))]
            letters += [((4,),(6,2),False,1),((6,),(8,2),False,1),
                        ((6,2),(8,2),False,1)]
            if joined:
                letters.append(((4,),(10,),False,0))
            if wide:
                letters.append(((4,),(12,),False,0))
            if ready:
                letters.append(((6,),(8,),False,1))
        for a,b,reverse,extra in letters:
            if (owed and reverse) or (owed==6 and a[0]==2):
                continue
            if b[0]==12:
                nxt = joint(row,4)
                extended += 1
            elif b[0]==10:
                nxt = joint(row,2)
                paired += 1
            else:
                nxt = advance(row,a,b,flipped!=reverse,2+len(a)*len(b)+extra,moves)
            edges += 1
            marked += b[0]==8
            singles += b==(8,)
            assert max(nxt.values())>=(-2 if row is None and reverse else -1)
            cover = dict(nxt)
            for (f,x,y),v in nxt.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            key = (reverse,6 if b[0]==12 else min(8,b[0]) if b[0]>=6 else 0,
                   b[0]==10 or not reverse and len(a)==1 and (b[0]==2 or a[0]==6))
            old = bank.setdefault(key,[])
            if any(all(cover.get(k,-100)>=v for k,v in p.items()) for p in old):
                continue
            old.append(nxt)
            states.append((nxt,*key))
    print("states, transitions, general marks, singles",len(states),edges,marked,singles)
    if joined:
        print("joint transitions",paired)
    if wide:
        print("wide joint transitions",extended)


if __name__=="__main__":
    check()

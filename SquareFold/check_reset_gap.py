"""S117. Forward induction. Charge the two tagged entries four each."""
from check_inserts import feeds
from check_three_gap import advance
from check_spaced_gap import moves as ordinary
from check_swing import add


def moves(f,x,y):
    return ordinary(f,x,y,short=True)


def check():
    queue = [(None,False,False)]
    seen = {}
    n = marked = 0
    for row,flipped,ready in queue:
        def children():
            for a,b,reverse,extra in feeds(row,flipped):
                price = 2+len(a)*len(b)+extra
                s = advance(row,a,b,flipped!=reverse,price,moves)
                yield (reverse,not reverse and (ready or len(b)==1)),s,False
            if ready:
                # Eight denotes a gap with an odd interior H.
                half = advance(row,(4,),(8,2),False,4,moves)
                yield (False,True),advance(half,(4,),(8,),False,4,moves),True

        for key,s,tag in children():
            n += 1
            marked += tag
            assert max(s.values())>=(-2 if row is None and key[0] else -1)
            cover = dict(s)
            for (f,x,y),v in s.items():
                if f<4:
                    for g in range(f):
                        if g|f==f:
                            add(cover,(g,x,y),v)
            old = seen.setdefault(key,[])
            if any(all(cover.get(k,-100)>=v for k,v in p.items()) for p in old):
                continue
            old.append(s)
            queue.append((s,*key))
    print("states, transitions, double-single transitions",len(queue),n,marked)


if __name__=="__main__":
    check()

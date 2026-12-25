"""S126. Concurrent switches, S116 and S117 using the forward move tables."""
from collections import Counter
from check_inserts import feeds
from check_reset_gap import moves
from check_spaced_gap import advance, joint
from check_swing import add


def check():
    queue = [(None,False,False,False,False)]
    seen = {}
    totals = Counter()
    for row,reverse,ready,owed,active in queue:
        def children():
            for a,b,new_reverse,extra in feeds(row,reverse):
                if owed and (new_reverse or a[0]==2):
                    continue
                bonus = int(new_reverse and not reverse and active)
                price = 2+len(a)*len(b)+extra+bonus
                s = advance(row,a,b,reverse!=new_reverse,price,moves)
                reset = not new_reverse and (ready or len(b)==1)
                pending = (row is not None if new_reverse else
                           reverse and active and len(a)==len(b)==1)
                yield (new_reverse,reset,False,pending),s,"junction" if bonus else "ordinary"
            if row and not reverse:
                for gap in (2,4):
                    key = False,False,True,False
                    yield key,joint(row,gap),"two doubles"
                    # An interior H three steps in. Use the S112 route.
                    half = advance(row,(4,),(6,2),False,5,moves)
                    yield key,advance(half,(4,),(gap,2),False,4,moves),"third step"
                if ready:
                    half = advance(row,(4,),(8,2),False,4,moves)
                    yield (False,True,False,False),advance(half,(4,),(8,),False,4,moves),"reset"

        for key,s,tag in children():
            totals[tag] += 1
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
    print(len(queue),"states,",sum(totals.values()),"edges",dict(totals))


if __name__=="__main__":
    check()
